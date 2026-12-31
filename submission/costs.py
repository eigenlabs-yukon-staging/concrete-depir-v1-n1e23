"""Cost script: two-server cube scheme with the covering code {000, 111} (rules.md revision 6.4).

Standard library only, exact integers, deterministic. It evaluates exactly the expressions of the cost theorems in
proof.md (Theorem I, Part I section 0; Theorem II, Part II section II.0), lists the native points and the nominated
direct sums (none) of the submission, and small_case_test() machine-checks the circuits that the proof describes at
small parameters.

Theorem I (plain): integers N1 >= 2, e2 >= 1, e3 >= 1.  N2 = 2^e2, N3 = 2^e3, n0 = N1 N2 N3, K = N1 + N2 + N3,
e1 = bit length of N1 - 1.
    per server j (both identical):
      S = n0,  R = B = ceil(n0 / w),  U = n0,  GP = 0,  Cq = K,  Ca = K,
      GA = 4 n0 + 4 N1 N2 - N1 - N2 - N3
    client:
      GQ = Dec(e1, N1) + T(e2) + T(e3) + K,    GR = 3 K - 1
      T(1) = 0,  T(e) = 2^e + T(ceil(e/2)) + T(floor(e/2));  Dec(e, N): dec_count (pruned decoder, Part I 3.1)
Theorem II (two-dimensional subset tables): additionally w | N1, N2, N3 and an axis partition per axis
(axis_chunks); see t2_quantities. Same client and messages as Theorem I.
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


# ============================================================================= Part II: two-dimensional subset tables
# Same query and reconstruction circuits and the same answer vectors y1, y2, y3 as Part I. For each direction d the
# server stores, for every pair (chunk r of the first other axis, chunk q of the second other axis) and every pair of
# patterns, the XOR over the selected sub-rectangle of slices, as an N_d-bit vector; y_d is then an XOR of one read
# entry per chunk pair (proof.md Part II).
OTHER = {0: (1, 2), 1: (0, 2), 2: (0, 1)}          # direction d -> the two other axes (d1, d2), in this order


def chunks(N, k):
    """Consecutive chunks [s, s + size) of [N]: full chunks of size k, then one shorter chunk if k does not divide N."""
    return [(s, min(k, N - s)) for s in range(0, N, k)]


def pow_sum(N, k):
    """Sum over chunks(N, k) of 2^size = floor(N/k) 2^k + [N mod k > 0] 2^(N mod k)."""
    q, rho = divmod(N, k)
    return q * (1 << k) + ((1 << rho) if rho else 0)


def axis_spec(spec):
    """An axis partition is given as an integer k (= (k, 0, k)) or a triple (k_hi, n_hi, k_lo): n_hi chunks of size
    k_hi, then chunks(N - n_hi k_hi, k_lo) shifted by n_hi k_hi."""
    return (spec, 0, spec) if isinstance(spec, int) else tuple(spec)


def axis_chunks(N, spec):
    k_hi, n_hi, k_lo = axis_spec(spec)
    head = [(t * k_hi, k_hi) for t in range(n_hi)]
    return head + [(n_hi * k_hi + s, z) for s, z in chunks(N - n_hi * k_hi, k_lo)]


def axis_counts(N, spec):
    """(m, P, D): number of chunks, sum of 2^size, sum of (2^size - size - 1), in closed form."""
    k_hi, n_hi, k_lo = axis_spec(spec)
    rest = N - n_hi * k_hi
    m = n_hi + -(-rest // k_lo)
    P = n_hi * (1 << k_hi) + pow_sum(rest, k_lo)
    return m, P, P - m - N


def t2_check(N1, e2, e3, ks, w=W):
    """ks = (k_a, k_b, k_c): chunk size of each axis, the same in both tables that chunk that axis."""
    N = dims(N1, e2, e3)
    if len(ks) != 3:
        raise ValueError("three axis partitions")
    for x in range(3):
        k_hi, n_hi, k_lo = axis_spec(ks[x])
        if k_hi < 1 or k_lo < 1 or n_hi < 0 or n_hi * k_hi > N[x]:
            raise ValueError("bad axis partition")
    if any(Nd % w for Nd in N):
        raise ValueError("needs w | N1, w | N2, w | N3")
    return N


def t2_quantities(N1, e2, e3, ks, w=W):
    N = t2_check(N1, e2, e3, ks, w)
    n0 = N[0] * N[1] * N[2]
    m, P, D1 = zip(*[axis_counts(N[x], ks[x]) for x in range(3)])   # D1: sum over chunks of 2^size - size - 1
    S = R = GA = 0
    GP = sum(n0 // N[x] * D1[x] for x in range(3))   # 1-D subset sums along each axis, shared by its two tables
    for d in range(3):
        d1, d2 = OTHER[d]
        S += P[d1] * P[d2] * N[d]
        R += m[d1] * m[d2] * (N[d] // w)
        GA += (m[d1] * m[d2] - 1) * N[d]
        GP += D1[d1] * D1[d2] * N[d]                  # 2-D subset sums of table d
    K = sum(N)
    return dict(S=S, R=R, B=R, U=R * w, GA=GA, GP=GP, Cq=K, Ca=K)


def t2_point(N1, e2, e3, ks, w=W):
    srv = t2_quantities(N1, e2, e3, ks, w)
    N = dims(N1, e2, e3)
    return dict(family="cube-covering-code", variant="cube3-2d-subset-tables",
                params=dict(N1=N1, e2=e2, e3=e3, ks=ks), source_stated=True, n0=N[0] * N[1] * N[2],
                servers=[dict(srv), dict(srv)], GQ=GQ_formula(N1, e2, e3), GR=GR_formula(N1, e2, e3),
                kc="perfect", kp="perfect")


def t2_layout(N1, e2, e3, ks, w):
    """Regions, one per (table d, chunk r of axis d1, chunk q of axis d2), each of 2^(size_r + size_q) N_d / w blocks,
    placed consecutively in the order of non-increasing size_r + size_q (ties: by d, then r, then q). Entry
    (region, pattern P = p1 + 2^size_r p2) has its bit o in block base + floor(o/w) 2^(size_r + size_q) + P, offset
    o mod w. Returns the list of (d, (s1, size1), (s2, size2), base) in placement order."""
    N = t2_check(N1, e2, e3, ks, w)
    regs = []
    for d in range(3):
        d1, d2 = OTHER[d]
        for ci, c1 in enumerate(axis_chunks(N[d1], ks[d1])):
            for cj, c2 in enumerate(axis_chunks(N[d2], ks[d2])):
                regs.append((-(c1[1] + c2[1]), d, ci, cj, c1, c2))
    regs.sort()
    out, base = [], 0
    for negsz, d, ci, cj, c1, c2 in regs:
        sz = -negsz
        assert base % (1 << sz) == 0
        out.append((d, c1, c2, base))
        base += (N[d] // w) << sz
    assert base * w == t2_quantities(N1, e2, e3, ks, w)["S"]
    return out


def _cube_index(N, d, j, d1, i1, d2, i2):
    co = [0, 0, 0]
    co[d], co[d1], co[d2] = j, i1, i2
    return (co[0] * N[1] + co[1]) * N[2] + co[2]


def t2_structure(x, N1, e2, e3, ks, w):
    """DS by the definition: entry (d, chunks (s1, z1), (s2, z2), p1, p2)[j] = XOR over t1 < z1 with bit t1 of p1 and
    t2 < z2 with bit t2 of p2 of the database bit with coordinate d = j, d1 = s1 + t1, d2 = s2 + t2."""
    N = dims(N1, e2, e3)
    S = t2_quantities(N1, e2, e3, ks, w)["S"]
    ds = [0] * S
    for d, (s1, z1), (s2, z2), base in t2_layout(N1, e2, e3, ks, w):
        d1, d2 = OTHER[d]
        for P in range(1 << (z1 + z2)):
            p1, p2 = P & ((1 << z1) - 1), P >> z1
            for j in range(N[d]):
                bit = 0
                for t1 in range(z1):
                    if (p1 >> t1) & 1:
                        for t2 in range(z2):
                            if (p2 >> t2) & 1:
                                bit ^= x[_cube_index(N, d, j, d1, s1 + t1, d2, s2 + t2)]
                ds[(base + (j // w) * (1 << (z1 + z2)) + P) * w + j % w] = bit
    return ds


def build_preprocess_t2(N1, e2, e3, ks, w):
    """Preprocessing circuit. Per region and offset j: entry(p1, p2) is the constant 0 if p1 = 0 or p2 = 0; the
    database bit if both are single bits; XOR(entry(p1, p2 - 2^h2), entry(p1, 2^h2)) if p2 has >= 2 bits (h2 its
    highest bit); otherwise (p2 single, p1 >= 2 bits) XOR(entry(p1 - 2^h1, p2), entry(2^h1, p2))."""
    N = dims(N1, e2, e3)
    c = Circuit()
    x = [c.input() for _ in range(N[0] * N[1] * N[2])]
    S = t2_quantities(N1, e2, e3, ks, w)["S"]
    out = [None] * S
    for d, (s1, z1), (s2, z2), base in t2_layout(N1, e2, e3, ks, w):
        d1, d2 = OTHER[d]
        for j in range(N[d]):
            ent = {}
            single2 = [1 << t for t in range(z2)]
            order = [(p1, p2) for p2 in single2 for p1 in range(1, 1 << z1)] + \
                    [(p1, p2) for p2 in range(1, 1 << z2) if p2 & (p2 - 1) for p1 in range(1, 1 << z1)]
            for p1, p2 in order:
                if p2 & (p2 - 1):
                    h2 = 1 << (p2.bit_length() - 1)
                    ent[(p1, p2)] = c.XOR(ent[(p1, p2 ^ h2)], ent[(p1, h2)])
                elif p1 & (p1 - 1):
                    h1 = 1 << (p1.bit_length() - 1)
                    ent[(p1, p2)] = c.XOR(ent[(p1 ^ h1, p2)], ent[(h1, p2)])
                else:
                    ent[(p1, p2)] = x[_cube_index(N, d, j, d1, s1 + p1.bit_length() - 1, d2, s2 + p2.bit_length() - 1)]
            for P in range(1 << (z1 + z2)):
                p1, p2 = P & ((1 << z1) - 1), P >> z1
                out[(base + (j // w) * (1 << (z1 + z2)) + P) * w + j % w] = ent.get((p1, p2))
    return c, x, out


def build_answer_t2(N1, e2, e3, ks, w):
    """Answer circuit. Inputs: T1, T2, T3. One read node per (region, block t of the entry), address = constant high
    part (base / 2^(z1+z2) + t) with the pattern (T_{d1}[s1..s1+z1-1], T_{d2}[s2..s2+z2-1]) (LSB first) as low bits.
    y_d[j] = XOR chain, over the regions of table d in (r, q) order, of the read bit at entry offset j."""
    N = t2_check(N1, e2, e3, ks, w)
    c = Circuit()
    T = [[c.input() for _ in range(Nd)] for Nd in N]
    reads = []
    bits = {0: {}, 1: {}, 2: {}}
    for d, (s1, z1), (s2, z2), base in t2_layout(N1, e2, e3, ks, w):
        d1, d2 = OTHER[d]
        pat = T[d1][s1:s1 + z1] + T[d2][s2:s2 + z2]
        wires = []
        for t in range(N[d] // w):
            ws = [c.input() for _ in range(w)]
            reads.append(dict(d=d, c1=(s1, z1), c2=(s2, z2), base=base, t=t, pattern=pat, wires=ws))
            wires += ws
        bits[d][(s1, s2)] = wires
    ys = []
    for d in range(3):
        keys = sorted(bits[d])
        ys += [xor_chain(c, [bits[d][k][j] for k in keys]) for j in range(N[d])]
    return c, T[0] + T[1] + T[2], reads, ys


class ProtocolT2(Protocol):
    """Part I's query and reconstruction circuits with Part II's structure and answer circuit (all executions at once)."""

    def __init__(self, N1, e2, e3, ks, w):
        Protocol.__init__(self, N1, e2, e3)
        self.t2 = (ks, w)
        self.AT = build_answer_t2(N1, e2, e3, ks, w)

    def answer(self, ds, Tl, ov_gate=None, ov_read=None):
        mask = self.mask
        ca, tin, reads, yout = self.AT
        w = self.t2[1]
        val = {wv[0]: tl for wv, tl in zip(tin, Tl)}
        pos = {wv[0]: k for k, wv in enumerate(tin)}
        for ridx, rd in enumerate(reads):
            size = len(rd["pattern"])
            plane = [Tl[pos[p[0]]] for p in rd["pattern"]]
            sel = []
            for P in range(1 << size):
                m = mask
                for t in range(size):
                    m &= plane[t] if (P >> t) & 1 else ~plane[t]
                sel.append(m & mask)
            for k, wv in enumerate(rd["wires"]):
                lane = 0
                for P in range(1 << size):
                    if ds[(rd["base"] + rd["t"] * (1 << size) + P) * w + k]:
                        lane |= sel[P]
                if ov_read is not None and ov_read[0] == ridx:
                    lane = ov_read[1]
                val[wv[0]] = lane
        val = _eval(ca, val, mask, ov_gate)
        return [_lit(val, wv, mask) for wv in yout]

    def run_t2(self, db, ov=None):
        """ov = ('Q', {g: fn}) | ('A1'/'A2', {g: fn}) | ('R1'/'R2', (read index, lane)) | ('R', {g: fn})."""
        N1, e2, e3 = self.p
        ks, w = self.t2
        mask = self.mask
        ds = t2_structure(db, N1, e2, e3, ks, w)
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
        y1, y2, y3 = [0] * N1, [0] * N2, [0] * N3
        for a in range(N1):
            for b in range(N2):
                for c in range(N3):
                    if db[(a * N2 + b) * N3 + c]:
                        y1[a] ^= T2[b] & T3[c]
                        y2[b] ^= T1[a] & T3[c]
                        y3[c] ^= T1[a] & T2[b]
        return y1 + y2 + y3


# (N1, e2, e3, ks, w): shorter last chunks or none, single-chunk axes, unequal chunk sizes, w = 1, 2, 4.
T2_EXHAUSTIVE = [(3, 1, 1, (2, 1, 2), 1), (2, 1, 1, (1, 2, 1), 2)]
T2_SAMPLED = [(4, 1, 2, (3, 2, 3), 2), (6, 1, 1, ((3, 1, 2), 2, 1), 1), (4, 2, 2, (3, (2, 1, 1), (3, 1, 2)), 4),
              (5, 2, 1, (5, 4, 2), 1)]
T2_COUNT = T2_EXHAUSTIVE + T2_SAMPLED + [(8, 3, 2, (3, 3, 2), 4), (12, 2, 3, (5, 2, 3), 4), (8, 3, 3, (4, 3, 5), 8), (8, 3, 3, ((3, 2, 2), (4, 1, 3), (5, 1, 2)), 8)]


def t2_small_case_test():
    rep = {"t2_counts": 0, "t2_executions": 0, "t2_replacements_witnessed": 0, "t2_reads_witnessed": 0,
           "t2_preprocess_checked": 0}
    for p in T2_COUNT:
        N1, e2, e3, ks, w = p
        q = t2_quantities(*p)
        ca, tin, reads, yout = build_answer_t2(*p)
        assert ca.reachable_gates(yout) == ca.gates() and len(ca.gates()) == q["GA"], ("t2 GA", p)
        assert len(reads) == q["R"] and len({(r["base"], r["t"]) for r in reads}) == q["R"], ("t2 R", p)
        consumers = set()
        for nd in ca.nodes:
            if nd[0] == "g":
                consumers.update((nd[2], nd[3]))
        outs_n = {o[0] for o in yout}
        for r in reads:
            for wv in r["wires"]:
                assert wv[0] in consumers or wv[0] in outs_n, ("unused read wire", p)
        cp, xw, outs = build_preprocess_t2(N1, e2, e3, ks, w)
        assert len(outs) == q["S"] and cp.reachable_gates([o for o in outs if o is not None]) == cp.gates()
        assert len(cp.gates()) == q["GP"], ("t2 GP", p)
        rep["t2_counts"] += 1
        n0 = len(xw)
        dbs = _random_dbs(n0, 64, 31 + 7 * N1 + e2)
        M64 = (1 << 64) - 1
        val = {wv[0]: sum(dbs[l][t] << l for l in range(64)) for t, wv in enumerate(xw)}
        val = _eval(cp, val, M64)
        for l, db in enumerate(dbs[:4]):
            ds = t2_structure(db, N1, e2, e3, ks, w)
            for pos, o in enumerate(outs):
                got = 0 if o is None else (_lit(val, o, M64) >> l) & 1
                assert got == ds[pos], ("t2 preprocess", p, pos)
                rep["t2_preprocess_checked"] += 1
    for p in T2_EXHAUSTIVE + T2_SAMPLED:
        pr = ProtocolT2(*p)
        n0 = pr.n0
        if p in T2_EXHAUSTIVE:
            dbs = [[(t >> s) & 1 for s in range(n0)] for t in range(1 << n0)]
        else:
            dbs = _random_dbs(n0, 32, 1009 * p[0] + 101 * p[1] + p[2])
        cq, iw, S, q1, q2, E = pr.Q
        for db in dbs:
            out, answers, qval = pr.run_t2(db)
            assert out == pr.want(db), ("t2 protocol", p)
            for ans, qw in ((answers[0], q1), (answers[1], q2)):
                assert ans == pr.direct_answer(db, [_lit(qval, wv, pr.mask) for wv in qw]), ("t2 answer", p)
            rep["t2_executions"] += pr.L
        wdbs = _random_dbs(n0, 64, 77 + 1009 * p[0] + p[2])
        ca = pr.AT[0]
        for name in ("A1", "A2"):
            for g in ca.gates():
                for rname, fn in _REPL:
                    assert any(pr.run_t2(db, ov=(name, {g: fn}))[0] != pr.want(db) for db in wdbs), \
                        ("t2 removable gate", p, name, g, rname)
                    rep["t2_replacements_witnessed"] += 1
        for name in ("R1", "R2"):
            for ridx in range(len(pr.AT[2])):
                for const in (0, pr.mask):
                    assert any(pr.run_t2(db, ov=(name, (ridx, const)))[0] != pr.want(db) for db in wdbs), \
                        ("t2 removable read", p, name, ridx)
                    rep["t2_reads_witnessed"] += 1
    return rep


# ----------------------------------------------------------------------------- native points (proof.md Part III)
PARAMS = [(44408921, 25, 26)]                       # Part I (plain cube)
T2_PARAMS = [(44433408, 25, 26, (7, 7, (7, 9461292, 6)))]   # Part II (two-dimensional subset tables), w = 32768
NOMINATIONS = {}


def point_id(p):
    return "cube_%d_%d_%d" % p


def t2_point_id(p):
    N1, e2, e3, ks = p
    return "cube2d_%d_%d_%d_k%s" % (N1, e2, e3, "_".join(str(k) if isinstance(k, int) else "%dh%dl%d" % tuple(k) for k in ks))


def native_points(grid_sizes=None, cap=None, w=W):
    return [point(*p, w=w) for p in PARAMS] + [t2_point(*p, w=w) for p in T2_PARAMS]


def _ids_and_points():
    return [(point_id(p), point(*p)) for p in PARAMS] + [(t2_point_id(p), t2_point(*p)) for p in T2_PARAMS]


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
        rep.update(t2_small_case_test())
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
