"""Cost script: two-server cube scheme with the covering code {000, 111} (rules.md revision 6.4).

Standard library only, exact integers, deterministic. It evaluates exactly the expressions of the cost theorem in
proof.md (section 0), lists the native points and the nominated direct sums (none) of the submission, and
small_case_test() machine-checks the circuits that the proof describes at small parameters.

Parameters: integers N1 >= 2, e2 >= 1, e3 >= 1.  N2 = 2^e2, N3 = 2^e3, n0 = N1 N2 N3, K = N1 + N2 + N3,
e1 = bit length of N1 - 1.
    per server j (both identical):
      S = n0,  R = B = ceil(n0 / w),  U = n0,  GP = 0,  Cq = K,  Ca = K,
      GA = 4 n0 + 4 N1 N2 - N1 - N2 - N3
    client:
      GQ = Dec(e1, N1) + Dec(e2, N2) + Dec(e3, N3) + K,    GR = 3 K - 1
      Dec(e, 2^e) = T(e),  T(1) = 0,  T(e) = 2^e + T(ceil(e/2)) + T(floor(e/2));
      Dec(e, N) for N < 2^e: see dec_count (pruned decoder, proof.md section 3.1)
    errors: perfect correctness, perfect privacy.
"""
import json
import sys
from functools import lru_cache

W = 32768


# ----------------------------------------------------------------------------- closed forms (proof.md section 0)
@lru_cache(maxsize=None)
def T(e):
    """Gates of the full one-hot decoder of e >= 1 bits."""
    if e < 1:
        raise ValueError("e >= 1")
    if e == 1:
        return 0
    return (1 << e) + T((e + 1) // 2) + T(e // 2)


def _split(e, N):
    """The split of the pruned decoder of range [0, N) on e = bitlen(N-1) >= 2 bits (proof.md section 3.1).
    Returns a, Nh, r, the set of lines j < N built as gates is described by forced_lo / forced_hi."""
    a = (e + 1) // 2
    mask = (1 << a) - 1
    H = (N - 1) >> a
    r = (N - 1) & mask
    return a, H + 1, H, r, mask


def line_kind(e, N, j):
    """How line j of the pruned decoder of range [0, N) is formed: 'and', 'hi' (= hi line, the low part is forced)
    or 'lo' (= lo line, the high part is forced)."""
    a, Nh, H, r, mask = _split(e, N)
    jl, jh = j & mask, j >> a
    if jh == H and r == 0:
        return "hi"
    if H == 1 and jh == 0 and jl > r:
        return "lo"
    return "and"


@lru_cache(maxsize=None)
def dec_count(e, N):
    """Gates of the pruned decoder of range [0, N), 2 <= N <= 2^e, e = bitlen(N - 1)."""
    if N < 2 or (N - 1).bit_length() != e:
        raise ValueError("needs N >= 2 and e = bitlen(N-1)")
    if N == 1 << e:
        return T(e)
    a, Nh, H, r, mask = _split(e, N)
    forced = (1 if r == 0 else 0) + ((mask - r) if H == 1 else 0)
    return N - forced + T(a) + dec_count(e - a, Nh)


def dims(N1, e2, e3):
    if N1 < 2 or e2 < 1 or e3 < 1:
        raise ValueError("needs N1 >= 2, e2 >= 1, e3 >= 1")
    return N1, 1 << e2, 1 << e3


def GA_formula(N1, e2, e3):
    N1, N2, N3 = dims(N1, e2, e3)
    return 4 * N1 * N2 * N3 + 4 * N1 * N2 - N1 - N2 - N3


def GQ_formula(N1, e2, e3):
    N1, N2, N3 = dims(N1, e2, e3)
    return dec_count((N1 - 1).bit_length(), N1) + T(e2) + T(e3) + N1 + N2 + N3


def GR_formula(N1, e2, e3):
    N1, N2, N3 = dims(N1, e2, e3)
    return 3 * (N1 + N2 + N3) - 1


def point(N1, e2, e3, w=W):
    N1, N2, N3 = dims(N1, e2, e3)
    n0 = N1 * N2 * N3
    K = N1 + N2 + N3
    R = -(-n0 // w)
    server = dict(S=n0, R=R, B=R, U=n0, GA=GA_formula(N1, e2, e3), GP=0, Cq=K, Ca=K)
    return dict(family="cube-covering-code", variant="cube3-cover-000-111", params=dict(N1=N1, e2=e2, e3=e3),
                source_stated=True, n0=n0, servers=[dict(server), dict(server)],
                GQ=GQ_formula(N1, e2, e3), GR=GR_formula(N1, e2, e3), kc="perfect", kp="perfect")


def scored(pt):
    s = pt["servers"]
    return dict(W=max(W * x["R"] + x["GA"] for x in s), S=max(x["S"] for x in s),
                C=max(x["Cq"] + x["Ca"] for x in s), L=pt["GQ"] + pt["GR"],
                P=max(x["S"] + x["GP"] for x in s))


# ----------------------------------------------------------------------------- gate-level builder
# Any function of at most two input bits costs 1; wires, fan-out and constants are free. A wire reference is a
# literal (node, polarity); polarity 1 is the negation of the node. Negations are never built as gates: they are
# absorbed into the truth table of the consuming two-input gate. Identical gates merge.
class Circuit:
    def __init__(self):
        self.nodes = []          # ("in",) or ("g", table, a, b) with node indices a < b; table bit 2u+v = f(u, v)
        self.memo = {}

    def input(self):
        self.nodes.append(("in",))
        return (len(self.nodes) - 1, 0)

    def gate(self, table, x, y):
        (a, pa), (b, pb) = x, y
        if a == b:
            raise ValueError("a gate on two literals of one node is never built here")
        t = 0
        for u in (0, 1):
            for v in (0, 1):
                if (table >> (2 * (u ^ pa) + (v ^ pb))) & 1:
                    t |= 1 << (2 * u + v)
        if a > b:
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

    def reachable_gates(self, outputs):
        seen, stack = set(), [o[0] for o in outputs]
        while stack:
            v = stack.pop()
            if v in seen:
                continue
            seen.add(v)
            nd = self.nodes[v]
            if nd[0] == "g":
                stack += [nd[2], nd[3]]
        return sorted(v for v in seen if self.nodes[v][0] == "g")

    def gates(self):
        return [v for v, nd in enumerate(self.nodes) if nd[0] == "g"]


def neg(x):
    return (x[0], 1 - x[1])


def full_decoder(c, bits):
    """One-hot decoder: line j = [int(bits) == j], bits LSB first. One bit gives the literals (~b0, b0)."""
    k = len(bits)
    if k == 1:
        return [neg(bits[0]), bits[0]]
    a = (k + 1) // 2
    lo, hi = full_decoder(c, bits[:a]), full_decoder(c, bits[a:])
    return [c.AND(lo[j & ((1 << a) - 1)], hi[j >> a]) for j in range(1 << k)]


def decoder(c, bits, N):
    """Pruned decoder of range [0, N): lines 0..N-1, valid on inputs int(bits) < N (proof.md section 3.1)."""
    e = len(bits)
    if N == 1 << e:
        return full_decoder(c, bits)
    a, Nh, H, r, mask = _split(e, N)
    lo = full_decoder(c, bits[:a])
    hi = decoder(c, bits[a:], Nh)
    out = []
    for j in range(N):
        kind = line_kind(e, N, j)
        if kind == "hi":
            out.append(hi[j >> a])
        elif kind == "lo":
            out.append(lo[j & mask])
        else:
            out.append(c.AND(lo[j & mask], hi[j >> a]))
    return out


def xor_chain(c, terms):
    acc = terms[0]
    for t in terms[1:]:
        acc = c.XOR(acc, t)
    return acc


# ----------------------------------------------------------------------------- the three circuits (section 3)
def index_bits(N1, e2, e3):
    return (N1 - 1).bit_length() + e2 + e3


def build_query(N1, e2, e3):
    """Query circuit. Inputs: index i (l = e1 + e2 + e3 wires, LSB first), then coins S1, S2, S3 (N1, N2, N3 wires).
    Outputs: q_1 = (S1, S2, S3) (wiring), q_2 = (S_d[j] xor E_d[j]), client state = the vectors E_1, E_2, E_3.
    Index split (wiring): i3 = bits [0, e3), i2 = bits [e3, e3 + e2), i1 = bits [e3 + e2, l)."""
    N = dims(N1, e2, e3)
    c = Circuit()
    i = [c.input() for _ in range(index_bits(N1, e2, e3))]
    S = [[c.input() for _ in range(Nd)] for Nd in N]
    E = [decoder(c, i[e3 + e2:], N1), full_decoder(c, i[e3:e3 + e2]), full_decoder(c, i[:e3])]
    q1 = [s for Sd in S for s in Sd]
    q2 = [c.XOR(S[d][j], E[d][j]) for d in range(3) for j in range(N[d])]
    return c, i, S, q1, q2, E


def build_answer(N1, e2, e3):
    """Answer circuit of either server. Inputs: the query (T1, T2, T3) (K wires), then the stored bits x[a][b][c]
    (bit (a N2 + b) N3 + c of the structure, i.e. outputs of the read nodes). Outputs: y1 (N1), y2 (N2), y3 (N3)."""
    N1, N2, N3 = dims(N1, e2, e3)
    c = Circuit()
    T1 = [c.input() for _ in range(N1)]
    T2 = [c.input() for _ in range(N2)]
    T3 = [c.input() for _ in range(N3)]
    x = [[[c.input() for _ in range(N3)] for _ in range(N2)] for _ in range(N1)]
    v = [[xor_chain(c, [c.AND(T3[cc], x[a][b][cc]) for cc in range(N3)]) for b in range(N2)] for a in range(N1)]
    M = [[c.AND(T1[a], T2[b]) for b in range(N2)] for a in range(N1)]
    y3 = [xor_chain(c, [c.AND(M[a][b], x[a][b][cc]) for a in range(N1) for b in range(N2)]) for cc in range(N3)]
    y1 = [xor_chain(c, [c.AND(T2[b], v[a][b]) for b in range(N2)]) for a in range(N1)]
    y2 = [xor_chain(c, [c.AND(T1[a], v[a][b]) for a in range(N1)]) for b in range(N2)]
    return c, T1 + T2 + T3, x, y1 + y2 + y3


def build_reconstruct(N1, e2, e3):
    """Reconstruction circuit. Inputs: the state (E_1, E_2, E_3) as wires, except that a direction with N_d = 2
    receives its index bit b and uses the literals E_d = (~b, b); then server 1's answer (y1, y2, y3) and server 2's
    answer. Output: XOR over d and j of E_d[j] and (y^1_d[j] xor y^2_d[j])."""
    N = dims(N1, e2, e3)
    c = Circuit()
    E = []
    for d in range(3):
        if N[d] == 2:
            b = c.input()
            E.append([neg(b), b])
        else:
            E.append([c.input() for _ in range(N[d])])
    A = [[c.input() for _ in range(N[d])] for d in range(3)]
    B = [[c.input() for _ in range(N[d])] for d in range(3)]
    r = [xor_chain(c, [c.AND(E[d][j], c.XOR(A[d][j], B[d][j])) for j in range(N[d])]) for d in range(3)]
    out = c.XOR(c.XOR(r[0], r[1]), r[2])
    return c, E, A, B, out


# ----------------------------------------------------------------------------- bit-sliced simulation
def _eval(c, val, mask, override=None):
    """Evaluate all gates in node order (lane integers). override maps gate node -> replacement function."""
    for v, nd in enumerate(c.nodes):
        if nd[0] != "g":
            continue
        a, b = val[nd[2]], val[nd[3]]
        if override is not None and v in override:
            val[v] = override[v](a, b) & mask
            continue
        t = nd[1]
        o = 0
        if t & 1:
            o |= ~a & ~b
        if t & 2:
            o |= ~a & b
        if t & 4:
            o |= a & ~b
        if t & 8:
            o |= a & b
        val[v] = o & mask
    return val


def _lit(val, x, mask):
    return val[x[0]] ^ (mask if x[1] else 0)


class Protocol:
    """The whole scheme at small parameters, evaluated on one database and on ALL valid executions at once: lane
    i * 2^K + z holds the execution with index i and coin string z (bit k of z = k-th coin wire, S1 S2 S3)."""

    def __init__(self, N1, e2, e3):
        self.p = (N1, e2, e3)
        self.N = dims(N1, e2, e3)
        self.n0 = self.N[0] * self.N[1] * self.N[2]
        self.K = sum(self.N)
        self.Q = build_query(N1, e2, e3)
        self.A = build_answer(N1, e2, e3)
        self.Rc = build_reconstruct(N1, e2, e3)
        Z = 1 << self.K
        self.L = self.n0 * Z
        self.mask = (1 << self.L) - 1
        block = (1 << Z) - 1
        rep = self.mask // block                       # 1 at the start of every block of 2^K lanes
        self.block_at = [block << (i * Z) for i in range(self.n0)]
        self.coin_lanes = []
        for k in range(self.K):
            half = 1 << k
            unit = ((1 << half) - 1) << half
            self.coin_lanes.append(unit * (block // ((1 << (2 * half)) - 1)) * rep)
        self.idx_lanes = [sum(self.block_at[i] for i in range(self.n0) if (i >> p) & 1)
                          for p in range(index_bits(N1, e2, e3))]

    def want(self, db):
        return sum(self.block_at[i] for i in range(self.n0) if db[i])

    def run(self, db, ov=None):
        """Output lanes of the protocol on database db (list of bits). ov = (circuit, {gate: function}) replaces
        one gate in 'Q', 'A1' (server 1's answer circuit), 'A2' (server 2's) or 'R'."""
        N1, N2, N3 = self.N
        mask = self.mask
        cq, iw, S, q1, q2, E = self.Q
        val = {}
        for p, wv in enumerate(iw):
            val[wv[0]] = self.idx_lanes[p]
        k = 0
        for Sd in S:
            for wv in Sd:
                val[wv[0]] = self.coin_lanes[k]
                k += 1
        val = _eval(cq, val, mask, ov[1] if ov and ov[0] == "Q" else None)
        Q1 = [_lit(val, wv, mask) for wv in q1]
        Q2 = [_lit(val, wv, mask) for wv in q2]
        Ev = [[_lit(val, wv, mask) for wv in Ed] for Ed in E]
        ca, tin, x, yout = self.A
        answers = []
        for name, qv in (("A1", Q1), ("A2", Q2)):
            v2 = {}
            for wv, qb in zip(tin, qv):
                v2[wv[0]] = qb
            t = 0
            for a in range(N1):
                for b in range(N2):
                    for cc in range(N3):
                        v2[x[a][b][cc][0]] = mask if db[t] else 0
                        t += 1
            v2 = _eval(ca, v2, mask, ov[1] if ov and ov[0] == name else None)
            answers.append([_lit(v2, wv, mask) for wv in yout])
        cr, Ew, Aw, Bw, out = self.Rc
        v3 = {}
        for d in range(3):
            if self.N[d] == 2:
                v3[Ew[d][1][0]] = Ev[d][1]          # the input wire is the index bit b, E_d = (~b, b)
            else:
                for wv, ev in zip(Ew[d], Ev[d]):
                    v3[wv[0]] = ev
        off = 0
        for d in range(3):
            for j in range(self.N[d]):
                v3[Aw[d][j][0]] = answers[0][off + j]
                v3[Bw[d][j][0]] = answers[1][off + j]
            off += self.N[d]
        v3 = _eval(cr, v3, mask, ov[1] if ov and ov[0] == "R" else None)
        return _lit(v3, out, mask)


def _random_dbs(n0, count, seed):
    h = seed & ((1 << 64) - 1)
    out = []
    for _ in range(count):
        db = []
        for _ in range(n0):
            h = (h * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
            db.append((h >> 40) & 1)
        out.append(db)
    return out


_REPL = (("0", lambda a, b: 0), ("1", lambda a, b: -1), ("a", lambda a, b: a), ("~a", lambda a, b: ~a),
         ("b", lambda a, b: b), ("~b", lambda a, b: ~b))

# (N1, e2, e3). Exhaustive: every database, index and coin string. Sampled: 64 pseudo-random databases, every index
# and every coin string. The pruned decoder's three line kinds and all split shapes occur in these cases.
EXHAUSTIVE_CASES = [(2, 1, 1), (3, 1, 1)]
SAMPLED_CASES = [(5, 1, 1), (6, 1, 1), (7, 1, 1), (3, 2, 1), (2, 2, 2)]
WITNESS_CASES = EXHAUSTIVE_CASES + SAMPLED_CASES
DECODER_RANGES = [(e, N) for e in range(1, 9) for N in range(max(2, (1 << (e - 1)) + 1), (1 << e) + 1)]
COUNT_CASES = WITNESS_CASES + [(2, 1, 2), (4, 1, 1), (4, 2, 2), (9, 1, 1), (13, 2, 1), (2, 3, 3), (3, 3, 2), (17, 2, 3), (25, 3, 3), (44, 2, 4), (100, 3, 4)]


def decoder_test():
    """Every pruned decoder with e <= 8: exact gate count, correct one-hot lines on [0, N), and every gate has, for
    each replacement {0,1,a,~a,b,~b}, an input in [0, N) on which some line changes."""
    checked = 0
    for e, N in DECODER_RANGES:
        c = Circuit()
        bits = [c.input() for _ in range(e)]
        lines = decoder(c, bits, N)
        assert c.reachable_gates(lines) == c.gates() and len(c.gates()) == dec_count(e, N), ("dec count", e, N)
        L = N
        mask = (1 << L) - 1
        val = {}
        for p, wv in enumerate(bits):
            val[wv[0]] = sum(1 << v for v in range(N) if (v >> p) & 1)
        ref = _eval(c, dict(val), mask)
        for j, ln in enumerate(lines):
            assert _lit(ref, ln, mask) == 1 << j, ("dec value", e, N, j)
        base = [_lit(ref, ln, mask) for ln in lines]
        for g in c.gates():
            for name, fn in _REPL:
                got = _eval(c, dict(val), mask, {g: fn})
                assert [_lit(got, ln, mask) for ln in lines] != base, ("dec removable", e, N, g, name)
                checked += 1
    return checked


def small_case_test():
    rep = {"decoder_replacements_witnessed": decoder_test(), "counts": 0, "executions": 0,
           "replacements_witnessed": 0}
    for p in COUNT_CASES:
        cq, iw, S, q1, q2, E = build_query(*p)
        outs = q2 + [x for Ed in E for x in Ed]
        assert cq.reachable_gates(outs) == cq.gates() and len(cq.gates()) == GQ_formula(*p), ("GQ", p)
        ca, tin, x, yout = build_answer(*p)
        assert ca.reachable_gates(yout) == ca.gates() and len(ca.gates()) == GA_formula(*p), ("GA", p)
        cr, Ew, Aw, Bw, out = build_reconstruct(*p)
        assert cr.reachable_gates([out]) == cr.gates() and len(cr.gates()) == GR_formula(*p), ("GR", p)
        rep["counts"] += 1
    for p in WITNESS_CASES:
        pr = Protocol(*p)
        n0 = pr.n0
        if p in EXHAUSTIVE_CASES:
            dbs = [[(t >> s) & 1 for s in range(n0)] for t in range(1 << n0)]
        else:
            dbs = _random_dbs(n0, 64, 1009 * p[0] + 101 * p[1] + p[2])
        # query circuit against its definition on every index and coin string: E_d = e_{i_d}, q_2 = S xor E
        cq, iw, S, q1, q2, E = pr.Q
        val = {wv[0]: pr.idx_lanes[t] for t, wv in enumerate(iw)}
        coins = [wv for Sd in S for wv in Sd]
        for k, wv in enumerate(coins):
            val[wv[0]] = pr.coin_lanes[k]
        val = _eval(cq, val, pr.mask)
        N1, N2, N3 = pr.N
        coord = [lambda i: i // (N2 * N3), lambda i: (i // N3) % N2, lambda i: i % N3]
        k = 0
        for d in range(3):
            for j in range(pr.N[d]):
                want_e = sum(pr.block_at[i] for i in range(n0) if coord[d](i) == j)
                assert _lit(val, E[d][j], pr.mask) == want_e, ("query state", p, d, j)
                assert _lit(val, q2[k], pr.mask) == want_e ^ pr.coin_lanes[k], ("query q2", p, d, j)
                assert _lit(val, q1[k], pr.mask) == pr.coin_lanes[k], ("query q1", p, d, j)
                k += 1
        for db in dbs:
            assert pr.run(db) == pr.want(db), ("protocol", p, db)
            rep["executions"] += pr.L
        # single-gate replacements: each must change the protocol's output on some valid execution
        wdbs = _random_dbs(n0, 64, 7 + 1009 * p[0] + 101 * p[1] + p[2])
        for name, circ in (("Q", pr.Q[0]), ("A1", pr.A[0]), ("A2", pr.A[0]), ("R", pr.Rc[0])):
            for g in circ.gates():
                for rname, fn in _REPL:
                    assert any(pr.run(db, ov=(name, {g: fn})) != pr.want(db) for db in wdbs), \
                        ("removable gate", p, name, g, rname)
                    rep["replacements_witnessed"] += 1
    return rep


# ----------------------------------------------------------------------------- native points (proof.md section 6)
PARAMS = [(44408921, 25, 26)]
NOMINATIONS = {}


def native_points(grid_sizes=None, cap=None, w=W):
    return [point(*p, w=w) for p in PARAMS]


def point_id(p):
    return "cube_%d_%d_%d" % p


def _yukon_entrypoint():
    raw = sys.stdin.read().strip()
    if not raw:
        for p in PARAMS:
            print(point_id(p), scored(point(*p)))
        return
    req = json.loads(raw)
    mode = req.get("mode")
    if mode == "small_case_test":
        rep = small_case_test()
        print(json.dumps({"mode": "small_case_test", "passed": True, **rep}))
    elif mode == "size":
        k = int(req["k"])
        out = []
        for p in PARAMS:
            pt = point(*p)
            s1, s2 = pt["servers"]
            out.append({
                "id": point_id(p),
                "n0": str(pt["n0"]),
                "s1": [str(s1[f]) for f in ("S", "R", "B", "U", "GA", "GP", "Cq", "Ca")],
                "s2": [str(s2[f]) for f in ("S", "R", "B", "U", "GA", "GP", "Cq", "Ca")],
                "gq": str(pt["GQ"]), "gr": str(pt["GR"]), "kc": "p", "kp": "p",
            })
        noms = [{"n": str(10 ** k), "X": point_id(X), "a": str(a), "Y": point_id(Y), "b": str(b)}
                for X, a, Y, b in NOMINATIONS.get(k, [])]
        print(json.dumps({"mode": "size", "k": k, "count": len(out), "pts": out, "nominations": noms}))
    else:
        raise ValueError(f"unknown mode: {mode}")


if __name__ == "__main__":
    _yukon_entrypoint()
