"""Cost script: split full download with a decoder-based client selector (rules.md revision 6.4).

Standard library only, exact integers, deterministic. It evaluates exactly the expressions of the cost theorem in
proof.md (section 0) and lists the native points of the submission. small_case_test() builds the client's
reconstruction circuit with the same builder that the proof describes, checks at small parameters that it computes
x_i on EVERY valid input (every index i < n0 and every database x in {0,1}^n0), that its gate count equals the
closed form G_R(n0, l), and that no single gate can be replaced by a constant, one of its inputs, or the negation of
one of its inputs without changing the output on some valid input (rules section 5, padding kind 3).

Parameters: even n0 >= 2 and an integer l >= 1 with 2^l | n0; G = n0 / 2^l.
    per server j (S_1 = S_2):
      S = n0/2,  R = B = ceil(n0 / (2w)),  U = n0/2,  GA = 0,  GP = 0,  Cq = 0,  Ca = n0/2
    client:
      GQ = 0
      GR = T(l) + G (2^(l+1) - 1) + 3 (G - 1),   T(1) = 0,  T(l) = 2^l + T(ceil(l/2)) + T(floor(l/2))
    errors: perfect correctness, perfect privacy.
"""
import json
import sys

W = 32768


# ----------------------------------------------------------------------------- closed forms (proof.md section 0)
def T(l):
    """Gates of the one-hot decoder of l >= 1 index bits (proof.md section 4.3)."""
    if l < 1:
        raise ValueError("l >= 1")
    if l == 1:
        return 0
    return (1 << l) + T((l + 1) // 2) + T(l // 2)


def GR(n0, l):
    G = n0 >> l
    return T(l) + G * ((1 << (l + 1)) - 1) + 3 * (G - 1)


def check_params(n0, l):
    if n0 < 2 or n0 % 2 or l < 1 or n0 % (1 << l):
        raise ValueError("needs even n0 >= 2 and l >= 1 with 2^l | n0")


def point(n0, l, w=W):
    check_params(n0, l)
    half = n0 // 2
    R = -(-half // w)
    server = dict(S=half, R=R, B=R, U=half, GA=0, GP=0, Cq=0, Ca=half)
    return dict(family="split-download", variant="split-download-decoder-select", params=dict(n0=n0, l=l),
                source_stated=True, n0=n0, servers=[dict(server), dict(server)],
                GQ=0, GR=GR(n0, l), kc="perfect", kp="perfect")


def scored(pt):
    """(W, S, C, L, P) of a native point used as it is (rules section 4.2)."""
    s = pt["servers"]
    return dict(W=max(W * x["R"] + x["GA"] for x in s), S=max(x["S"] for x in s),
                C=max(x["Cq"] + x["Ca"] for x in s), L=pt["GQ"] + pt["GR"],
                P=max(x["S"] + x["GP"] for x in s))


# ----------------------------------------------------------------------------- the client circuit (section 4.3)
# Gate-level builder: any function of at most two input bits costs 1; wires, fan-out and constants are free.
# A wire reference is a literal (node, polarity); polarity 1 means the negation of the node. Negations are never
# built as gates: they are absorbed into the truth table of the consuming two-input gate. Identical gates merge.
class Circuit:
    def __init__(self):
        self.nodes = []          # ("in",) or ("g", table, a, b) with a, b node indices
        self.memo = {}

    def input(self):
        self.nodes.append(("in",))
        return (len(self.nodes) - 1, 0)

    def gate(self, table, x, y):
        """Two-input gate on literals x, y; table bit (2*u + v) is f(u, v) on the literal values u, v."""
        (a, pa), (b, pb) = x, y
        if a == b:
            raise ValueError("gate on two literals of one node is never built here")
        t = 0
        for u in (0, 1):             # fold the literal polarities into the table on the node values
            for v in (0, 1):
                if (table >> (2 * (u ^ pa) + (v ^ pb))) & 1:
                    t |= 1 << (2 * u + v)
        if a > b:                    # canonical argument order
            a, b = b, a
            t = sum(((t >> (2 * v + u)) & 1) << (2 * u + v) for u in (0, 1) for v in (0, 1))
        key = ("g", t, a, b)
        if key not in self.memo:
            self.nodes.append(key)
            self.memo[key] = len(self.nodes) - 1
        return (self.memo[key], 0)

    def AND(self, x, y):
        return self.gate(0b1000, x, y)

    def XOR(self, x, y):
        return self.gate(0b0110, x, y)

    def MUX(self, s, x, y):
        """s ? y : x, as x XOR (s AND (x XOR y)): 3 gates."""
        return self.XOR(x, self.AND(s, self.XOR(x, y)))

    def size(self, outputs):
        seen, stack = set(), [o[0] for o in outputs]
        while stack:
            v = stack.pop()
            if v in seen:
                continue
            seen.add(v)
            nd = self.nodes[v]
            if nd[0] == "g":
                stack += [nd[2], nd[3]]
        return sum(1 for v in seen if self.nodes[v][0] == "g")


def neg(x):
    return (x[0], 1 - x[1])


def decoder(c, bits):
    """One-hot decoder: e[j] = [int(bits) == j], bits LSB first. l = 1 gives the literals (~b0, b0)."""
    l = len(bits)
    if l == 1:
        return [neg(bits[0]), bits[0]]
    a = (l + 1) // 2
    lo, hi = decoder(c, bits[:a]), decoder(c, bits[a:])
    return [c.AND(lo[j & ((1 << a) - 1)], hi[j >> a]) for j in range(1 << l)]


def mux_tree(c, items, t):
    """Tree of len(items) - 1 multiplexers, pairing LSB first (the challenge's build_mux_tree pattern)."""
    items, level = list(items), 0
    while len(items) > 1:
        nxt = [c.MUX(t[level], items[a], items[a + 1]) for a in range(0, len(items) - 1, 2)]
        if len(items) % 2:
            nxt.append(items[-1])
        items, level = nxt, level + 1
    return items[0]


def index_width(n0):
    return max(1, (n0 - 1).bit_length())


def build_reconstruct(n0, l):
    """Reconstruction circuit. Inputs: index i (index_width(n0) wires, LSB first), then the answers a_1 (n0/2
    bits) and a_2 (n0/2 bits). Output: x_i, where x is a_1 followed by a_2."""
    check_params(n0, l)
    c = Circuit()
    i = [c.input() for _ in range(index_width(n0))]
    x = [c.input() for _ in range(n0)]          # a_1 || a_2 = x_0 ... x_{n0-1}
    G = n0 >> l
    e = decoder(c, i[:l])
    ys = []
    for g in range(G):
        acc = None
        for j in range(1 << l):
            term = c.AND(e[j], x[(g << l) + j])
            acc = term if acc is None else c.XOR(acc, term)
        ys.append(acc)
    out = mux_tree(c, ys, i[l:])
    return c, i, x, out


# ----------------------------------------------------------------------------- small-case test (rules section 8.5)
def _eval_all(c, inputs_vals, mask, override=None):
    """Bit-sliced evaluation: inputs_vals maps input node -> integer whose bit k is the value on vector k."""
    val = dict(inputs_vals)
    for v, nd in enumerate(c.nodes):
        if nd[0] != "g":
            continue
        if override is not None and v in override:
            val[v] = override[v](val)
            continue
        t, a, b = nd[1], val[nd[2]], val[nd[3]]
        o = 0
        if t & 1: o |= ~a & ~b
        if t & 2: o |= ~a & b
        if t & 4: o |= a & ~b
        if t & 8: o |= a & b
        val[v] = o & mask
    return val


def _lit(val, x, mask):
    return val[x[0]] ^ (mask if x[1] else 0)


def _vectors(n0):
    """All valid (i, x): vector k = x_int * n0 + i, i < n0, x_int < 2^n0. Returns per-wire bit-sliced inputs."""
    N = n0 << n0
    mask = (1 << N) - 1
    li = index_width(n0)
    rep_blocks = mask // ((1 << n0) - 1)                # bit k*n0 set for every k < 2^n0
    ivals = [rep_blocks * sum(1 << iv for iv in range(n0) if (iv >> p) & 1) for p in range(li)]
    xvals = []
    for t in range(n0):
        half = (1 << t) * n0                              # x_t is constant on runs of 2^t * n0 vectors
        period = 2 * half
        unit = ((1 << half) - 1) << half
        xvals.append(unit * (mask // ((1 << period) - 1)))
    expect = 0
    for t in range(n0):
        expect |= xvals[t] & (rep_blocks << t)            # vectors with i = t and x_t = 1
    # cross-check a sample of vectors against the direct definition
    for k in list(range(min(N, 4096))) + [N - 1, N // 2, N // 3]:
        iv, xv = k % n0, k // n0
        assert all(((ivals[p] >> k) & 1) == ((iv >> p) & 1) for p in range(li))
        assert all(((xvals[t] >> k) & 1) == ((xv >> t) & 1) for t in range(n0))
        assert ((expect >> k) & 1) == ((xv >> iv) & 1)
    return N, mask, ivals, xvals, expect


SMALL_CASES = [(2, 1), (4, 1), (4, 2), (6, 1), (8, 1), (8, 2), (8, 3), (10, 1), (12, 2), (16, 3), (16, 4)]
ODC_CASES = SMALL_CASES


def small_case_test(cases=SMALL_CASES, odc_cases=ODC_CASES):
    checked = 0
    report = []
    for n0, l in cases:
        c, i, x, out = build_reconstruct(n0, l)
        size = c.size([out])
        assert size == GR(n0, l), ("gate count", n0, l, size, GR(n0, l))
        # every gate built feeds the output (no dead gates)
        assert size == sum(1 for nd in c.nodes if nd[0] == "g"), ("dead gate", n0, l)
        N, mask, ivals, xvals, expect = _vectors(n0)
        inp = {w[0]: v for w, v in zip(i, ivals)}
        inp.update({w[0]: v for w, v in zip(x, xvals)})
        val = _eval_all(c, inp, mask)
        assert _lit(val, out, mask) == expect, ("wrong output", n0, l)
        checked += N
        odc_tested = 0
        if (n0, l) in odc_cases:
            gates = [v for v, nd in enumerate(c.nodes) if nd[0] == "g"]
            for g in gates:
                _, t, a, b = c.nodes[g]
                for name, fn in (("0", lambda vv: 0), ("1", lambda vv: mask),
                                 ("a", lambda vv, a=a: vv[a]), ("~a", lambda vv, a=a: ~vv[a] & mask),
                                 ("b", lambda vv, b=b: vv[b]), ("~b", lambda vv, b=b: ~vv[b] & mask)):
                    v2 = _eval_all(c, inp, mask, override={g: fn})
                    assert _lit(v2, out, mask) != expect, ("removable gate", n0, l, g, name)
                    odc_tested += 1
        report.append(dict(n0=n0, l=l, gates=size, vectors=N, odc_replacements_tested=odc_tested))
    return checked, report


# ----------------------------------------------------------------------------- native points (proof.md section 6)
PARAMS = [(10 ** 23, 23)]


def native_points(grid_sizes=None, cap=None, w=W):
    return [point(n0, l, w) for n0, l in PARAMS]


def point_id(p):
    return "split_n0_1e23_l%d" % p["params"]["l"] if p["n0"] == 10 ** 23 else "split_n0_%d_l%d" % (
        p["n0"], p["params"]["l"])


# --- Yukon llm-verifier Docker initial_runs entrypoint (stdin JSON -> stdout JSON) ---
def _yukon_entrypoint():
    raw = sys.stdin.read().strip()
    if not raw:
        for p in native_points():
            print(p["params"], {k: v for k, v in scored(p).items()})
        return
    req = json.loads(raw)
    mode = req.get("mode")
    if mode == "small_case_test":
        checked, report = small_case_test()
        print(json.dumps({"mode": "small_case_test", "passed": True, "checked_vectors": checked,
                          "cases": report}))
    elif mode == "size":
        k = int(req["k"])
        out = []
        for p in native_points():
            s1, s2 = p["servers"][0], p["servers"][1]
            out.append({
                "id": point_id(p),
                "n0": str(p["n0"]),
                "s1": [str(s1[f]) for f in ("S", "R", "B", "U", "GA", "GP", "Cq", "Ca")],
                "s2": [str(s2[f]) for f in ("S", "R", "B", "U", "GA", "GP", "Cq", "Ca")],
                "gq": str(p["GQ"]), "gr": str(p["GR"]),
                "kc": "p" if p["kc"] == "perfect" else str(p["kc"]),
                "kp": "p" if p["kp"] == "perfect" else str(p["kp"]),
            })
        sc = scored(native_points()[0])
        print(json.dumps({"mode": "size", "k": k, "count": len(out), "pts": out, "nominations": [],
                          "headline": {"id": out[0]["id"], "conversion": "pad",
                                       "scores": {a: str(sc[a]) for a in ("W", "S", "C", "L", "P")}}}))
    else:
        raise ValueError(f"unknown mode: {mode}")


if __name__ == "__main__":
    _yukon_entrypoint()
