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


# ============================================================================= Part II: four-Russians tables
# Same query and reconstruction circuits and the same answer vectors y1, y2, y3 as Part I; the server instead stores,
# for every chunk of k1 consecutive a's (table U) and of k3 consecutive c's (table V), the XOR of every subset of the
# chunk's slices, and answers with adaptive reads addressed by query bits (proof.md Part II).
def chunks(N, k):
    """Consecutive chunks [s, s + size) of [N]: full chunks of size k, then one shorter chunk if k does not divide N."""
    return [(s, min(k, N - s)) for s in range(0, N, k)]


def fr_check(N1, e2, e3, k1, k3, w=W):
    N1, N2, N3 = dims(N1, e2, e3)
    if k1 < 1 or k3 < 1:
        raise ValueError("k1, k3 >= 1")
    if (N1 * N2) % w or (N2 * N3) % (w << k3):
        raise ValueError("needs w | N1 N2 and w 2^k3 | N2 N3")
    return N1, N2, N3


def pow_sum(N, k):
    """sum over the chunks of [N] of 2^size = floor(N/k) 2^k + [N mod k > 0] 2^(N mod k)."""
    q, rho = divmod(N, k)
    return q * (1 << k) + ((1 << rho) if rho else 0)


def tri_sum(N, k):
    """sum over the chunks of 2^size - size - 1 (preprocessing XORs per entry bit)."""
    q, rho = divmod(N, k)
    return q * ((1 << k) - k - 1) + (((1 << rho) - rho - 1) if rho else 0)


def fr_quantities(N1, e2, e3, k1, k3, w=W):
    N1, N2, N3 = fr_check(N1, e2, e3, k1, k3, w)
    LU, LV = N2 * N3, N1 * N2                      # entry lengths of tables U (index (b, c)) and V (index (a, b))
    mU, mV = -(-N1 // k1), -(-N3 // k3)            # numbers of chunks
    S = pow_sum(N1, k1) * LU + pow_sum(N3, k3) * LV
    R = mU * (LU // w) + mV * (LV // w)
    GA = (mU - 1) * LU + (mV - 1) * LV + N1 * (2 * N2 - 1) + N2 * (2 * N1 - 1) + N3 * (2 * N2 - 1)
    GP = tri_sum(N1, k1) * LU + tri_sum(N3, k3) * LV
    return dict(S=S, R=R, B=R, U=R * w, GA=GA, GP=GP, Cq=N1 + N2 + N3, Ca=N1 + N2 + N3)


def fr_point(N1, e2, e3, k1, k3, w=W):
    srv = fr_quantities(N1, e2, e3, k1, k3, w)
    N1_, N2, N3 = dims(N1, e2, e3)
    return dict(family="cube-covering-code", variant="cube3-four-russians", params=dict(N1=N1, e2=e2, e3=e3, k1=k1, k3=k3),
                source_stated=True, n0=N1_ * N2 * N3, servers=[dict(srv), dict(srv)],
                GQ=GQ_formula(N1, e2, e3), GR=GR_formula(N1, e2, e3), kc="perfect", kp="perfect")


def fr_layout(N1, e2, e3, k1, k3, w):
    """Block layout. Returns the list of (table, chunk start, chunk size, base block). Table U first, chunk r at base
    r 2^k1 LU/w; then table V, chunk q at base |U| + q 2^k3 LV/w. Entry (chunk, pattern p) bit o lies in block
    base + floor(o/w) 2^size + p, at offset o mod w; so a read address is a constant with the pattern bits as its low
    `size` bits (base is a multiple of 2^size)."""
    N1, N2, N3 = fr_check(N1, e2, e3, k1, k3, w)
    LU, LV = N2 * N3, N1 * N2
    out, base = [], 0
    for s, size in chunks(N1, k1):
        out.append(("U", s, size, base))
        base += (LU // w) << size
    for s, size in chunks(N3, k3):
        assert base % (1 << size) == 0
        out.append(("V", s, size, base))
        base += (LV // w) << size
    assert base * w == fr_quantities(N1, e2, e3, k1, k3, w)["S"]
    return out


def fr_structure(x, N1, e2, e3, k1, k3, w):
    """DS (list of bits) by the definition: U_{r,p}[b][c] = XOR_{a in chunk r, bit a-s of p} x[a][b][c] at entry offset
    b N3 + c; V_{q,p}[a][b] = XOR_{c in chunk q, bit c-s of p} x[a][b][c] at entry offset a N2 + b."""
    N1, N2, N3 = dims(N1, e2, e3)
    LU, LV = N2 * N3, N1 * N2
    S = fr_quantities(N1, e2, e3, k1, k3, w)["S"]
    ds = [0] * S
    X = lambda a, b, c: x[(a * N2 + b) * N3 + c]
    for tab, s, size, base in fr_layout(N1, e2, e3, k1, k3, w):
        L = LU if tab == "U" else LV
        for p in range(1 << size):
            for o in range(L):
                if tab == "U":
                    b, c = divmod(o, N3)
                    bit = 0
                    for t in range(size):
                        if (p >> t) & 1:
                            bit ^= X(s + t, b, c)
                else:
                    a, b = divmod(o, N2)
                    bit = 0
                    for t in range(size):
                        if (p >> t) & 1:
                            bit ^= X(a, b, s + t)
                ds[(base + (o // w) * (1 << size) + p) * w + o % w] = bit
    return ds


def build_preprocess_fr(N1, e2, e3, k1, k3, w):
    """Preprocessing circuit: input x (n0 wires); for each chunk, pattern p and offset o, entry bit = constant 0 if
    p = 0, the slice bit if p has one bit, else XOR(entry(p minus its highest bit), slice bit of the highest bit).
    Returns (circuit, x wires, list of DS position -> literal or None for the constant 0)."""
    N1, N2, N3 = dims(N1, e2, e3)
    LU, LV = N2 * N3, N1 * N2
    c = Circuit()
    x = [c.input() for _ in range(N1 * N2 * N3)]
    X = lambda a, b, cc: x[(a * N2 + b) * N3 + cc]
    S = fr_quantities(N1, e2, e3, k1, k3, w)["S"]
    out = [None] * S
    for tab, s, size, base in fr_layout(N1, e2, e3, k1, k3, w):
        L = LU if tab == "U" else LV
        for o in range(L):
            ent = [None] * (1 << size)
            for p in range(1, 1 << size):
                hb = p.bit_length() - 1
                if tab == "U":
                    b, cc = divmod(o, N3)
                    sl = X(s + hb, b, cc)
                else:
                    a, b = divmod(o, N2)
                    sl = X(a, b, s + hb)
                rest = p ^ (1 << hb)
                ent[p] = sl if rest == 0 else c.XOR(ent[rest], sl)
            for p in range(1 << size):
                out[(base + (o // w) * (1 << size) + p) * w + o % w] = ent[p]
    return c, x, out


def build_answer_fr(N1, e2, e3, k1, k3, w):
    """Answer circuit. Inputs: query T1, T2, T3 (K wires). Read nodes: one per (table chunk, block t of the entry),
    address = base + t 2^size + int(pattern), pattern = (T1[s..s+size-1]) for U, (T3[s..s+size-1]) for V, LSB first;
    its w output wires are input nodes of `c`. Gates: u[b][c] = XOR over U chunks of the read bit at offset b N3 + c,
    v[a][b] = XOR over V chunks of the read bit at offset a N2 + b (chains in chunk order), then
    y1[a] = XOR_b T2[b] v[a][b], y2[b] = XOR_a T1[a] v[a][b], y3[c] = XOR_b T2[b] u[b][c]."""
    N1, N2, N3 = fr_check(N1, e2, e3, k1, k3, w)
    LU, LV = N2 * N3, N1 * N2
    c = Circuit()
    T1 = [c.input() for _ in range(N1)]
    T2 = [c.input() for _ in range(N2)]
    T3 = [c.input() for _ in range(N3)]
    reads = []
    bitsU, bitsV = [], []                          # per chunk: list over entry offsets of the read wire
    for tab, s, size, base in fr_layout(N1, e2, e3, k1, k3, w):
        L = LU if tab == "U" else LV
        pat = (T1 if tab == "U" else T3)[s:s + size]
        wires = []
        for t in range(L // w):
            ws = [c.input() for _ in range(w)]
            reads.append(dict(table=tab, start=s, size=size, base=base, t=t, pattern=pat, wires=ws))
            wires += ws
        (bitsU if tab == "U" else bitsV).append(wires)
    u = [[xor_chain(c, [ch[b * N3 + cc] for ch in bitsU]) for cc in range(N3)] for b in range(N2)]
    v = [[xor_chain(c, [ch[a * N2 + b] for ch in bitsV]) for b in range(N2)] for a in range(N1)]
    y1 = [xor_chain(c, [c.AND(T2[b], v[a][b]) for b in range(N2)]) for a in range(N1)]
    y2 = [xor_chain(c, [c.AND(T1[a], v[a][b]) for a in range(N1)]) for b in range(N2)]
    y3 = [xor_chain(c, [c.AND(T2[b], u[b][cc]) for b in range(N2)]) for cc in range(N3)]
    return c, T1 + T2 + T3, reads, y1 + y2 + y3


class ProtocolFR(Protocol):
    """Part I's query and reconstruction circuits with Part II's structure and answer circuit (all executions at once)."""

    def __init__(self, N1, e2, e3, k1, k3, w):
        Protocol.__init__(self, N1, e2, e3)
        self.fr = (k1, k3, w)
        self.AF = build_answer_fr(N1, e2, e3, k1, k3, w)

    def answer(self, ds, Tl, ov_gate=None, ov_read=None):
        """Answer lanes for query lanes Tl. ov_gate: {gate: fn}; ov_read: (read index, constant lane value)."""
        mask = self.mask
        ca, tin, reads, yout = self.AF
        val = {wv[0]: tl for wv, tl in zip(tin, Tl)}
        pos = {wv[0]: k for k, wv in enumerate(tin)}
        w = self.fr[2]
        for ridx, rd in enumerate(reads):
            size = len(rd["pattern"])
            plane = [Tl[pos[p[0]]] ^ (mask if p[1] else 0) for p in rd["pattern"]]
            sel = []
            for p in range(1 << size):          # lanes on which the pattern equals p
                m = mask
                for t in range(size):
                    m &= plane[t] if (p >> t) & 1 else ~plane[t]
                sel.append(m & mask)
            for k, wv in enumerate(rd["wires"]):
                lane = 0
                for p in range(1 << size):
                    if ds[(rd["base"] + rd["t"] * (1 << size) + p) * w + k]:
                        lane |= sel[p]
                if ov_read is not None and ov_read[0] == ridx:
                    lane = ov_read[1]
                val[wv[0]] = lane
        val = _eval(ca, val, mask, ov_gate)
        return [_lit(val, wv, mask) for wv in yout]

    def run_fr(self, db, ov=None):
        """ov = ('Q', {g: fn}) | ('A1'/'A2', {g: fn}) | ('R1'/'R2', (read index, lane)) | ('R', {g: fn})."""
        N1, e2, e3 = self.p
        k1, k3, w = self.fr
        mask = self.mask
        ds = fr_structure(db, N1, e2, e3, k1, k3, w)
        cq, iw, S, q1, q2, E = self.Q
        val = {wv[0]: self.idx_lanes[p] for p, wv in enumerate(iw)}
        k = 0
        for Sd in S:
            for wv in Sd:
                val[wv[0]] = self.coin_lanes[k]
                k += 1
        val = _eval(cq, val, mask, ov[1] if ov and ov[0] == "Q" else None)
        Ev = [[_lit(val, wv, mask) for wv in Ed] for Ed in E]
        answers = []
        for j, qv in ((1, [_lit(val, wv, mask) for wv in q1]), (2, [_lit(val, wv, mask) for wv in q2])):
            answers.append(self.answer(ds, qv, ov[1] if ov and ov[0] == "A%d" % j else None,
                                       ov[1] if ov and ov[0] == "R%d" % j else None))
        cr, Ew, Aw, Bw, out = self.Rc
        v3 = {}
        for d in range(3):
            if self.N[d] == 2:
                v3[Ew[d][1][0]] = Ev[d][1]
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
        return _lit(v3, out, mask), answers, val

    def direct_answer(self, db, Tl):
        """y vectors from the definition F, lane-wise, for query lanes Tl."""
        N1, N2, N3 = self.N
        T1, T2, T3 = Tl[:N1], Tl[N1:N1 + N2], Tl[N1 + N2:]
        X = lambda a, b, c: db[(a * N2 + b) * N3 + c]
        y1 = [0] * N1
        y2 = [0] * N2
        y3 = [0] * N3
        for a in range(N1):
            for b in range(N2):
                for c in range(N3):
                    if X(a, b, c):
                        y1[a] ^= T2[b] & T3[c]
                        y2[b] ^= T1[a] & T3[c]
                        y3[c] ^= T1[a] & T2[b]
        return y1 + y2 + y3


# (N1, e2, e3, k1, k3, w): shorter last chunks on either table or none, a single chunk (mU = 1 or mV = 1), w = 1, 2, 4.
FR_EXHAUSTIVE = [(3, 1, 1, 2, 1, 1), (3, 1, 1, 3, 2, 1)]
FR_SAMPLED = [(5, 1, 2, 2, 2, 2), (4, 2, 1, 3, 1, 4), (6, 1, 2, 4, 3, 1), (2, 1, 1, 1, 1, 1)]
FR_COUNT = FR_EXHAUSTIVE + FR_SAMPLED + [(7, 2, 3, 3, 2, 2), (12, 2, 3, 5, 2, 4), (9, 3, 3, 4, 3, 8)]


def fr_small_case_test():
    rep = {"fr_counts": 0, "fr_executions": 0, "fr_replacements_witnessed": 0, "fr_reads_witnessed": 0,
           "fr_preprocess_checked": 0}
    for p in FR_COUNT:
        N1, e2, e3, k1, k3, w = p
        q = fr_quantities(*p)
        ca, tin, reads, yout = build_answer_fr(*p)
        assert ca.reachable_gates(yout) == ca.gates() and len(ca.gates()) == q["GA"], ("fr GA", p)
        assert len(reads) == q["R"] and len({(r["base"], r["t"]) for r in reads}) == q["R"], ("fr R", p)
        used = set()
        for r in reads:
            for k, wv in enumerate(r["wires"]):
                assert any(nd[0] == "g" and wv[0] in (nd[2], nd[3]) for nd in ca.nodes) or wv in yout, ("unused wire", p)
        cp, xw, outs = build_preprocess_fr(N1, e2, e3, k1, k3, w)
        assert len(outs) == q["S"] and cp.reachable_gates([o for o in outs if o is not None]) == cp.gates()
        assert len(cp.gates()) == q["GP"], ("fr GP", p)
        rep["fr_counts"] += 1
        # preprocessing circuit against the definition, 64 pseudo-random databases bit-sliced
        n0 = len(xw)
        dbs = _random_dbs(n0, 64, 31 + 7 * N1 + k1)
        val = {wv[0]: sum(dbs[l][t] << l for l in range(64)) for t, wv in enumerate(xw)}
        val = _eval(cp, val, (1 << 64) - 1)
        for l, db in enumerate(dbs[:8]):
            ds = fr_structure(db, N1, e2, e3, k1, k3, w)
            for pos, o in enumerate(outs):
                got = 0 if o is None else (_lit(val, o, (1 << 64) - 1) >> l) & 1
                assert got == ds[pos], ("fr preprocess", p, pos)
                rep["fr_preprocess_checked"] += 1
    for p in FR_EXHAUSTIVE + FR_SAMPLED:
        pr = ProtocolFR(*p)
        n0 = pr.n0
        if p in FR_EXHAUSTIVE:
            dbs = [[(t >> s) & 1 for s in range(n0)] for t in range(1 << n0)]
        else:
            dbs = _random_dbs(n0, 64, 1009 * p[0] + 101 * p[1] + p[2] + 17 * p[3] + 5 * p[4])
        for db in dbs:
            out, answers, qval = pr.run_fr(db)
            assert out == pr.want(db), ("fr protocol", p)
            cq, iw, S, q1, q2, E = pr.Q
            for ans, qw in ((answers[0], q1), (answers[1], q2)):
                assert ans == pr.direct_answer(db, [_lit(qval, wv, pr.mask) for wv in qw]), ("fr answer", p)
            rep["fr_executions"] += pr.L
        wdbs = _random_dbs(n0, 64, 77 + 1009 * p[0] + p[3])
        ca = pr.AF[0]
        for name in ("A1", "A2"):
            for g in ca.gates():
                for rname, fn in _REPL:
                    assert any(pr.run_fr(db, ov=(name, {g: fn}))[0] != pr.want(db) for db in wdbs), \
                        ("fr removable gate", p, name, g, rname)
                    rep["fr_replacements_witnessed"] += 1
        for name in ("R1", "R2"):
            for ridx in range(len(pr.AF[2])):
                for const in (0, pr.mask):
                    assert any(pr.run_fr(db, ov=(name, (ridx, const)))[0] != pr.want(db) for db in wdbs), \
                        ("fr removable read", p, name, ridx)
                    rep["fr_reads_witnessed"] += 1
    return rep


# ----------------------------------------------------------------------------- native points (proof.md Part III)
PARAMS = [(44408921, 25, 26)]                       # Part I (plain cube)
FR_PARAMS = [(44408921, 25, 26, 13, 12)]            # Part II (four-Russians tables), w = 32768
NOMINATIONS = {}


def point_id(p):
    return "cube_%d_%d_%d" % p


def fr_point_id(p):
    return "cubefr_%d_%d_%d_k%d_%d" % p


def native_points(grid_sizes=None, cap=None, w=W):
    return [point(*p, w=w) for p in PARAMS] + [fr_point(*p, w=w) for p in FR_PARAMS]


def _ids_and_points():
    return [(point_id(p), point(*p)) for p in PARAMS] + [(fr_point_id(p), fr_point(*p)) for p in FR_PARAMS]


def _yukon_entrypoint():
    raw = sys.stdin.read().strip()
    if not raw:
        for pid, pt in _ids_and_points():
            print(pid, scored(pt))
        return
    req = json.loads(raw)
    mode = req.get("mode")
    if mode == "small_case_test":
        rep = small_case_test()
        rep.update(fr_small_case_test())
        print(json.dumps({"mode": "small_case_test", "passed": True, **rep}))
    elif mode == "size":
        k = int(req["k"])
        out = []
        for pid, pt in _ids_and_points():
            s1, s2 = pt["servers"]
            out.append({
                "id": pid,
                "n0": str(pt["n0"]),
                "s1": [str(s1[f]) for f in ("S", "R", "B", "U", "GA", "GP", "Cq", "Ca")],
                "s2": [str(s2[f]) for f in ("S", "R", "B", "U", "GA", "GP", "Cq", "Ca")],
                "gq": str(pt["GQ"]), "gr": str(pt["GR"]), "kc": "p", "kp": "p",
            })
        noms = [{"n": str(10 ** k), "X": X, "a": str(a), "Y": Y, "b": str(b)}
                for X, a, Y, b in NOMINATIONS.get(k, [])]
        print(json.dumps({"mode": "size", "k": k, "count": len(out), "pts": out, "nominations": noms}))
    else:
        raise ValueError(f"unknown mode: {mode}")


if __name__ == "__main__":
    _yukon_entrypoint()
