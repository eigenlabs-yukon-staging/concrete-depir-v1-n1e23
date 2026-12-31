"""Cost script: finite differences with 4 KiB records, cheaper client, heterogeneous direct sums (rules.md rev 6.4).

Standard library only, exact integers, deterministic. It evaluates exactly the expressions of the cost theorem in
proof.md (§5) and lists the native points of the submission. G_Q is a procedure-defined count (rules §3, §8): the
gates of the query circuit that build_query constructs. small_case_test() evaluates that same circuit on every input
at small parameters against a direct computation of what proof.md §4.3 says it computes.

Parameters: m (number of variables), D (odd degree, 3 <= D <= m/2), k = w = 32768 copies.
    r = (D - 1) / 2,  V(m, r) = sum_{s <= r} C(m, s)
    n0 = w C(m, D)
    per server (both identical):
      S = w 2^m,  R = B = V(m, r),  U = w V(m, r),  GA = m,  GP = w Z(m, D),  Cq = m,  Ca = w V(m, r)
    client:
      GQ = Q(m, D)                                       (index unranking plus m XORs, §4.3; counted by build_query)
      GR = sum_{s=2..r} C(m, s) + w (3 V(m, r) - 2) + 3 (w - 1)   (pair the two servers' blocks before masking)
    errors: perfect correctness, perfect privacy.
"""
from itertools import combinations
from math import comb

W = 32768

def V(m, r):
    return sum(comb(m, s) for s in range(r + 1)) if r >= 0 else 0


def Z(m, D):
    """Gates of the subset zeta transform from the degree-D layer (§4.1)."""
    return sum(comb(m - p - 1, t - 1) * (2 ** p - V(p, D - t))
               for p in range(m) for t in range(1, min(D, m - p) + 1))


# ----------------------------------------------------------------------------- query circuit, counted exactly
# Gate-level builder (identical to the challenge's reference builder): any function of at most two input bits
# costs 1; wires, fan-out and constants are free; constants are folded and identical gates merged.
ZERO, ONE = -1, -2          # constant nodes


class Circuit:
    def __init__(self):
        self.nodes = []          # ("in",) or ("g", table, a, b) or ("not", a)
        self.memo = {}
        self.inputs = []

    # ----- construction -------------------------------------------------------------------------------
    def input(self):
        self.nodes.append(("in",))
        idx = len(self.nodes) - 1
        self.inputs.append(idx)
        return idx

    def NOT(self, a):
        if a == ZERO:
            return ONE
        if a == ONE:
            return ZERO
        node = self.nodes[a]
        if node[0] == "not":
            return node[1]
        key = ("not", a)
        if key not in self.memo:
            self.nodes.append(key)
            self.memo[key] = len(self.nodes) - 1
        return self.memo[key]

    def gate(self, table, a, b):
        """table: 4-bit integer, bit (2*x + y) is f(x, y)."""
        f = lambda x, y: (table >> (2 * x + y)) & 1
        consts = {ZERO: 0, ONE: 1}
        if a in consts and b in consts:
            return ONE if f(consts[a], consts[b]) else ZERO
        if a in consts or b in consts:                  # reduce to a function of one wire
            if a in consts:
                x = consts[a]; g0, g1 = f(x, 0), f(x, 1); w = b
            else:
                y = consts[b]; g0, g1 = f(0, y), f(1, y); w = a
            if g0 == g1:
                return ONE if g0 else ZERO
            return w if (g0, g1) == (0, 1) else self.NOT(w)
        if a == b:
            g0, g1 = f(0, 0), f(1, 1)
            if g0 == g1:
                return ONE if g0 else ZERO
            return a if (g0, g1) == (0, 1) else self.NOT(a)
        na, nb = self.nodes[a], self.nodes[b]
        if (na[0] == "not" and na[1] == b) or (nb[0] == "not" and nb[1] == a):
            if na[0] == "not" and na[1] == b:
                w, g0, g1 = b, f(1, 0), f(0, 1)        # a = NOT x, b = x
            else:
                w, g0, g1 = a, f(0, 1), f(1, 0)        # a = x, b = NOT x
            if g0 == g1:
                return ONE if g0 else ZERO
            return w if (g0, g1) == (0, 1) else self.NOT(w)
        if a > b:                                       # canonical order: swap arguments
            a, b = b, a
            table = sum(((table >> (2 * y + x)) & 1) << (2 * x + y) for x in (0, 1) for y in (0, 1))
        if table in (0b1100, 0b0011, 0b1010, 0b0101):   # depends on one argument only
            if table == 0b1100: return a                          # f = x
            if table == 0b0011: return self.NOT(a)
            if table == 0b1010: return b
            return self.NOT(b)
        if table == 0:
            return ZERO
        if table == 0b1111:
            return ONE
        key = ("g", table, a, b)
        if key not in self.memo:
            self.nodes.append(key)
            self.memo[key] = len(self.nodes) - 1
        return self.memo[key]

    def AND(self, a, b): return self.gate(0b1000, a, b)
    def OR(self, a, b): return self.gate(0b1110, a, b)
    def XOR(self, a, b): return self.gate(0b0110, a, b)
    def XNOR(self, a, b): return self.gate(0b1001, a, b)

    def MUX(self, s, a, b):
        """s ? b : a, as a XOR (s AND (a XOR b)): 3 gates."""
        return self.XOR(a, self.AND(s, self.XOR(a, b)))

    # ----- measurement ----------------------------------------------------------------------------------
    def size(self, outputs):
        """Gates reachable from the outputs (unused gates are not part of the circuit)."""
        seen, stack = set(), [o for o in outputs if o >= 0]
        while stack:
            v = stack.pop()
            if v in seen:
                continue
            seen.add(v)
            node = self.nodes[v]
            if node[0] == "g":
                stack += [u for u in node[2:] if u >= 0]
            elif node[0] == "not":
                if node[1] >= 0:
                    stack.append(node[1])
        return sum(1 for v in seen if self.nodes[v][0] != "in")

    def evaluate(self, values, outputs):
        val = {ZERO: 0, ONE: 1}
        for idx, v in zip(self.inputs, values):
            val[idx] = v
        for i, node in enumerate(self.nodes):
            if node[0] == "g":
                val[i] = (node[1] >> (2 * val[node[2]] + val[node[3]])) & 1
            elif node[0] == "not":
                val[i] = 1 - val[node[1]]
        return [val[o] for o in outputs]


def bits_of(value, width):
    return [(value >> p) & 1 for p in range(width)]          # least significant first


def from_bits(bits):
    return sum(b << p for p, b in enumerate(bits))


def add_constant(c, x, const, width):
    """x (list of wires, LSB first) + const mod 2^width; returns (sum wires, carry out wire)."""
    carry, out = ZERO, []
    for p in range(width):
        k = (const >> p) & 1
        xp = x[p] if p < len(x) else ZERO
        if k == 0:
            out.append(c.XOR(xp, carry)); carry = c.AND(xp, carry)
        else:
            out.append(c.XNOR(xp, carry)); carry = c.OR(xp, carry)
    return out, carry



IV_CAP = 8
BLOCK_CAP = 4


def _max_masked_on_interval(a, b, clear_mask):
    """Exact maximum of (x & ~clear_mask) over all integers x in [a, b]."""
    if clear_mask == 0:
        return b
    best = b & ~clear_mask
    for k in range(b.bit_length() - 1, -1, -1):
        if (b >> k) & 1:
            cand = (b & ~((1 << (k + 1)) - 1)) | ((1 << k) - 1)
            if cand >= a:
                v = cand & ~clear_mask
                if v > best:
                    best = v
    return best


def _min_masked_on_interval(a, b, clear_mask):
    """Exact minimum of (x & ~clear_mask) over all integers x in [a, b] (a <= b).

    Every x in (a, b] first differs from a at some bit k with a_k = 0, x_k = 1, so x agrees with
    up_k = (a | 2^k) with bits below k cleared on all bits >= k and x & ~clear_mask >= up_k & ~clear_mask."""
    best = a & ~clear_mask
    for k in range(b.bit_length()):
        if not (a >> k) & 1:
            up = (a | (1 << k)) & ~((1 << k) - 1)
            if up <= b:
                v = up & ~clear_mask
                if v < best:
                    best = v
    return best


def _cmp_spec(w, msb_override, mask, K):
    """A carry as a comparison [(x mod 2^w) & ~mask >= K] (the MSB override is bit w-1: mask = 2^(w-1)-1, K = 2^(w-1))."""
    if msb_override:
        return (w, (1 << (w - 1)) - 1, 1 << (w - 1))
    return (w, mask, K)


def _exists_in_interval(lo, hi, conds):
    """Exact: is there an integer x in [lo, hi] with every condition true? A condition is (spec, want) with
    spec = (w, mask, K) meaning [(x mod 2^w) & ~mask >= K] == want. Digit DP from the top bit down, tracking
    tightness against lo and hi and, per condition, whether the masked window value is so far =, > or < K."""
    top = max(hi.bit_length(), max(sp[0] for sp, _ in conds), 1)
    states = {(True, True) + tuple(0 for _ in conds)}
    for k in range(top - 1, -1, -1):
        nxt = set()
        lb, hb = (lo >> k) & 1, (hi >> k) & 1
        for st in states:
            tlo, thi = st[0], st[1]
            for bit in (0, 1):
                if tlo and bit < lb:
                    continue
                if thi and bit > hb:
                    continue
                cs = list(st[2:])
                for idx, ((w, mask, K), _) in enumerate(conds):
                    if k >= w or cs[idx] != 0:
                        continue
                    vb = 0 if (mask >> k) & 1 else bit
                    kb = (K >> k) & 1
                    if vb > kb:
                        cs[idx] = 1
                    elif vb < kb:
                        cs[idx] = 2
                nxt.add((tlo and bit == lb, thi and bit == hb) + tuple(cs))
        states = nxt
    for st in states:
        if all(((cs != 2) if K < (1 << w) else False) == want for cs, ((w, mask, K), want) in zip(st[2:], conds)):
            return True
    return False


def _check_multistep_r4b(p, t, j, const, cap_t):
    """True iff for every s in [const, cap_t) with carry c_{j-1} == 0, shifting y = s - const by +2^j
    preserves every downstream comparison [y_k >= C(p - k, t - k)] = 1 and every y_k mod 2^j until
    bit j is dropped (rem_w <= j or state t = 0 is reached)."""
    low = const & ((1 << j) - 1)
    if low == 0:
        return False
    s_min = (const & ~((1 << j) - 1)) + (1 << j)
    if s_min + (1 << j) < cap_t:
        return False
    lo = s_min - const
    hi = min(cap_t - 1, s_min + low - 1) - const
    if hi >= (1 << j):
        return False
    pp, tt = p - 1, t - 1
    while tt >= 1 and pp >= 0:
        c_next = comb(pp, tt)
        if lo < c_next or hi >= (1 << j):
            return False
        if tt == 1:
            return True
        rc_next = comb(pp, tt - 1)
        rw_next = max(1, (rc_next - 1).bit_length()) if rc_next > 1 else 0
        if rw_next <= j:
            return True
        lo -= c_next
        hi -= c_next
        pp -= 1
        tt -= 1
    return False


def build_unrank(c, s_wires, m, D, _trace_out=None, _branch_counts=None, _step_out=None):
    """Uniform structural circuit for unrank_subset at every (m, D) (no size-capped pruning).

    Maintains physical state flags T ONLY for t in {1..D} (no dead tau_0 gate) together with a sound
    per-true-state interval over-approximation `bus_iv[t*]` (t* in {0..D}) and exact pending Rule-4b
    shift set `pending_shifts[t*]` (with at most one active shift per path: Rule 3 is gated on
    `not pending_shifts.get(t)`, while Rule 4b at `(p, t, j)` is eligible iff every pending shift
    `j1 in pending_shifts[t]` satisfies either `j1 >= rem_w and j < j1` or `j1 == j and carries[j][1] == 1`),
    satisfying the whole-range simulation invariant (I1)-(I3) of proof.md §4.3.
    """
    ZERO_L, ONE_L = (ZERO, 0), (ZERO, 1)

    def _hit(name):
        if _branch_counts is not None:
            _branch_counts[name] = _branch_counts.get(name, 0) + 1

    def merge_iv_c(iv):
        if not iv:
            return []
        iv = sorted(iv)
        out = [list(iv[0])]
        for a, b in iv[1:]:
            if a <= out[-1][1] + 1:
                if b > out[-1][1]:
                    out[-1][1] = b
            else:
                out.append([a, b])
        res = [(a, b) for a, b in out]
        if len(res) > IV_CAP:
            _hit("iv_hull_collapse")
            return [(res[0][0], res[-1][1])]
        return res

    def mod_iv_c(iv, mod):
        out = []
        for a, b in iv:
            if b - a + 1 >= mod:
                return [(0, mod - 1)]
            ra, rb = a % mod, b % mod
            if ra <= rb:
                out.append((ra, rb))
            else:
                out.append((ra, mod - 1))
                out.append((0, rb))
        return merge_iv_c(out)

    def split_blocks_c(iv, width, fn):
        out = []
        step = 1 << width
        for a, b in iv:
            k, ke = a >> width, b >> width
            if ke - k > BLOCK_CAP:
                _hit("block_hull_collapse")
                out.append((k << width, ((ke + 1) << width) - 1))
                continue
            while k <= ke:
                off = k << width
                out.extend(fn(off, max(a - off, 0), min(b - off, step - 1)))
                k += 1
        return merge_iv_c(out)

    def lgate(table, a, b, allow_neg_out=True):
        wa, na = a
        wb, nb = b
        if na:
            table = sum(((table >> (2 * (1 - x) + y)) & 1) << (2 * x + y) for x in (0, 1) for y in (0, 1))
        if nb:
            table = sum(((table >> (2 * x + (1 - y))) & 1) << (2 * x + y) for x in (0, 1) for y in (0, 1))
        if wa == ZERO and wb == ZERO:
            return ONE_L if (table & 1) else ZERO_L
        if wa == ZERO:
            g0, g1 = table & 1, (table >> 1) & 1
            return (ONE_L if g0 else ZERO_L) if g0 == g1 else ((wb, 0) if (g0, g1) == (0, 1) else (wb, 1))
        if wb == ZERO:
            g0, g1 = table & 1, (table >> 2) & 1
            return (ONE_L if g0 else ZERO_L) if g0 == g1 else ((wa, 0) if (g0, g1) == (0, 1) else (wa, 1))
        if wa == wb:
            g0, g1 = table & 1, (table >> 3) & 1
            return (ONE_L if g0 else ZERO_L) if g0 == g1 else ((wa, 0) if (g0, g1) == (0, 1) else (wa, 1))
        if wa > wb:
            wa, wb = wb, wa
            table = sum(((table >> (2 * y + x)) & 1) << (2 * x + y) for x in (0, 1) for y in (0, 1))
        if table == 0:
            return ZERO_L
        if table == 15:
            return ONE_L
        if table == 0b1100:
            return (wa, 0)
        if table == 0b0011:
            return (wa, 1)
        if table == 0b1010:
            return (wb, 0)
        if table == 0b0101:
            return (wb, 1)
        if allow_neg_out and (table & 1):
            return (c.gate(table ^ 15, wa, wb), 1)
        return (c.gate(table, wa, wb), 0)

    T = {D: ONE_L}
    bus_iv = {D: [(0, comb(m, D) - 1)]}
    r4b_msb_only = {}
    pending_shifts = {D: frozenset()}
    r5b_fired = False
    s = [(w, 0) for w in s_wires]
    member_lits = [ZERO_L] * m

    for p in range(m - 1, -1, -1):
        if _step_out is not None:
            _step_out.append((p, None, len(c.nodes)))
        max_cap = max(comb(p + 1, t) for t in T)
        w_s = max(1, (max_cap - 1).bit_length()) if max_cap > 1 else 0
        s = s[:w_s]
        bus_iv = ({t: mod_iv_c(iv, 1 << w_s) for t, iv in bus_iv.items() if t == 0 or t in T}
                  if w_s > 0 else {t: [(0, 0)] for t in bus_iv if t == 0 or t in T})

        if _trace_out is not None:
            _trace_out.append((p, dict(T), list(s), {k: list(v) for k, v in bus_iv.items()},
                               dict(r4b_msb_only), dict(pending_shifts), r5b_fired, w_s))

        incs, inc_unguarded, new_s_terms = {}, {}, []
        carry_fn = {}           # t -> (carry literal, w_t, msb_override, clear mask, threshold K): Rule 5'

        for t, Tt in T.items():
            if _step_out is not None:
                _step_out.append((p, t, len(c.nodes)))
            if Tt == ZERO_L:
                continue
            const = comb(p, t)
            if const == 0:
                _hit("const_zero")
                incs[t] = Tt
                inc_unguarded[t] = False
                continue
            cap_t = comb(p + 1, t)
            if const >= cap_t:
                continue
            w_t = min(len(s), max(1, (cap_t - 1).bit_length()))
            rem_cap = comb(p, t - 1)
            rem_w = max(1, (rem_cap - 1).bit_length()) if rem_cap > 1 else 0
            neg = (1 << (w_t + 1)) - const

            only_msb_ge = (t in r4b_msb_only and r4b_msb_only[t] == (w_t - 1, const))
            if only_msb_ge:
                _hit("rule3_only_msb_ge")
            has_pend_t = bool(pending_shifts.get(t))
            carry, carries, skipped_mask = ZERO_L, [], 0
            msb_override = False
            for j in range(w_t):
                kb = (neg >> j) & 1
                carries.append((carry, kb))
                if only_msb_ge and j >= rem_w:
                    if j == w_t - 1:
                        carry = s[w_t - 1]
                        msb_override = True
                    continue
                if not has_pend_t and kb == 1 and ((const >> j) & 1) == 0 and j >= rem_w:
                    hi_prefix = const & ~((1 << (j + 1)) - 1)
                    if (hi_prefix | (1 << j)) >= cap_t:
                        skipped_mask |= 1 << j
                        _hit("rule3_cap_prefix_skip")
                        continue
                _hit("carry_kb1" if kb else "carry_kb0")
                carry = lgate(0b1110, s[j], carry) if kb else lgate(0b1000, s[j], carry)

            can_omit = True
            mod_wt = 1 << w_t
            for t2, iv_raw in bus_iv.items():
                if t2 == t:
                    continue
                iv2 = mod_iv_c(iv_raw, mod_wt)
                if only_msb_ge:
                    if max((b_v for _, b_v in iv2), default=-1) < (1 << (w_t - 1)):
                        continue
                else:
                    if max((_max_masked_on_interval(a, b_v, skipped_mask) for a, b_v in iv2), default=-1) < const:
                        continue
                if t == 1 and t2 > 0:
                    const2 = comb(p, t2)
                    if const2 == 0 or (const2 <= const and min(len(s), max(1, (comb(p + 1, t2) - 1).bit_length())) >= w_t):
                        _hit("rule5_t1_dom")
                        continue
                can_omit = False
                break
            _hit("rule5_unguarded" if can_omit else "rule5_guarded")
            neg_mod = neg & ((1 << w_t) - 1)
            carry_fn[t] = (carry, w_t, msb_override, skipped_mask, (1 << w_t) - neg_mod if neg_mod else 1 << w_t)
            inc = carry if can_omit else lgate(0b1000, Tt, carry)
            incs[t] = inc
            inc_unguarded[t] = can_omit
            if t == 1:
                _hit("rule1_skip_t1")
            else:
                _hit("rule2_trim_rem_w")
                new_s_terms.append((t, const, cap_t, inc, carries, w_t, rem_w))
        if not incs:
            continue
        collapse = None
        for ta in incs:
            if ta not in carry_fn or carry_fn[ta][0][0] == ZERO:
                continue
            # Rule 6: in true state t*, OR_t inc_t equals carry_{t*} (inc_t = 0 for t != t*: guarded by T_t, or
            # unguarded with carry_t = 0 off state t by Rule 5), equals 1 for a constant-zero state, and is 0
            # for t* without an inc. If carry_a reproduces that on every bus interval of every possible state,
            # the member literal is carry_a itself and the OR gates are not built.
            spec_a = _cmp_spec(*carry_fn[ta][1:])
            ok = True
            for ts, ivs in bus_iv.items():
                if ts in incs and ts in carry_fn:
                    spec_s = _cmp_spec(*carry_fn[ts][1:])
                    bad = [[(spec_s, True), (spec_a, False)], [(spec_s, False), (spec_a, True)]]
                elif ts in incs:
                    bad = [[(spec_a, False)]]
                else:
                    bad = [[(spec_a, True)]]
                if any(_exists_in_interval(a_, b_, cond) for cond in bad for a_, b_ in ivs):
                    ok = False
                    break
            if ok:
                collapse = ta
                break
        if collapse is not None:
            _hit("rule6_member_is_carry")
            member_lits[p] = carry_fn[collapse][0]
            inc_list = []
        else:
            inc_list = list(incs.values())
        if inc_list:
            inc_any = ZERO_L
            for idx_i, inc in enumerate(inc_list):
                inc_any = lgate(0b1110, inc_any, inc, allow_neg_out=(idx_i < len(inc_list) - 1))
            member_lits[p] = inc_any

        r4_fold, r4b_applied = set(), {}
        for t, const, cap_t, inc, carries, w_t, rem_w in new_s_terms:
            pend_cur = pending_shifts.get(t, frozenset())
            for j in range(min(w_t, rem_w)):
                if any(not ((j1 >= rem_w and j < j1) or (j1 == j and carries[j][1] == 1)) for j1 in pend_cur):
                    _hit("rule4b_pend_skip")
                    continue
                if carries[j][0] != ZERO_L and _check_multistep_r4b(p, t, j, const, cap_t):
                    r4_fold.add((t, j))
                    rc1 = comb(p - 1, t - 2)
                    rw1 = max(1, (rc1 - 1).bit_length()) if rc1 > 1 else 0
                    kb_j = carries[j][1]
                    _hit(f"rule4b_{'1step' if (t - 1 == 1 or rw1 <= j) else 'multistep'}_kb{kb_j}")
                    if j == rem_w - 1:
                        s_min = (const & ~((1 << j) - 1)) + (1 << j)
                        r4b_applied[t] = (j, s_min - const)

        def _carry_forced_one(t, _iv=bus_iv):
            """True iff for every state t2 != t that may be the true state, every bus value x in bus_iv[t2]
            gives this step's state-t carry = 1 (carry(x) = bit w_t - 1 of x under the Rule 3 MSB override,
            otherwise [(x mod 2^w_t) & ~skipped_mask >= K])."""
            lit, w_t, msb_ovr, mask, K = carry_fn[t]
            if lit[0] == ZERO:
                return False
            others = [t2 for t2 in _iv if t2 != t]
            if not others:
                return False
            for t2 in others:
                for a, b in mod_iv_c(_iv[t2], 1 << w_t):
                    if msb_ovr:
                        if a < (1 << (w_t - 1)):
                            return False
                    elif _min_masked_on_interval(a, b, mask) < K:
                        return False
            return True

        newT, new_bus_iv, new_msb, new_pend = {}, {}, {}, {}
        if 0 in bus_iv or 1 in incs:
            iv0 = list(bus_iv.get(0, []))
            if 1 in incs and 1 in bus_iv:
                w_1 = max(1, (comb(p + 1, 1) - 1).bit_length()) if comb(p + 1, 1) > 1 else 0
                iv0.extend(split_blocks_c(
                    bus_iv[1], w_1,
                    lambda off, lo, hi, pv=p: [(off + pv, off + pv)] if lo <= pv <= hi else [],
                ))
            if iv0:
                new_bus_iv[0] = merge_iv_c(iv0)
                new_pend[0] = frozenset()

        for t in (set(T) | {t - 1 for t in incs}) - {0}:
            if _step_out is not None:
                _step_out.append((p, t, len(c.nodes)))
            stay = T.get(t, ZERO_L)
            is_final_m0 = (p == 1 and t == 1)
            inc_above = incs.get(t + 1, ZERO_L)
            skip_or_above = False
            if t in incs:
                if t == 1 and 0 not in bus_iv and p <= 4:
                    stay = (incs[1][0], 1 - incs[1][1])
                    r5b_fired = True
                    _hit("rule5b_stay1")
                    if not inc_unguarded.get(1, False):
                        skip_or_above = True
                        _hit("rule5b_skip_or_above")
                elif t in carry_fn and not inc_unguarded.get(t, False) and _carry_forced_one(t):
                    # Rule 5' (dual of Rule 5): every other possibly-true state forces this step's carry to 1,
                    # so T_t AND NOT inc_t = T_t AND NOT carry = NOT carry on every valid execution.
                    _hit("rule5p_stay_neg_carry")
                    if is_final_m0 and r5b_fired:
                        skip_or_above = True
                        _hit("rule5b_final_p1")
                    stay = (carry_fn[t][0][0], 1 - carry_fn[t][0][1])
                else:
                    if is_final_m0 and r5b_fired:
                        skip_or_above = True
                        _hit("rule5b_final_p1")
                    stay = lgate(0b0100, stay, incs[t],
                                 allow_neg_out=not (is_final_m0 and (inc_above == ZERO_L or skip_or_above)))
            newT[t] = stay if skip_or_above else lgate(0b1110, stay, inc_above, allow_neg_out=not is_final_m0)

            if newT[t] != ZERO_L:
                iv_list, pend_t = [], set()
                has_true_stay = (t in bus_iv and comb(p, t) > 0)
                if has_true_stay:
                    const_s, cap_s = comb(p, t), comb(p + 1, t)
                    w_s_t = max(1, (cap_s - 1).bit_length()) if cap_s > 1 else 0
                    iv_list.extend(split_blocks_c(
                        bus_iv[t], w_s_t,
                        lambda off, lo, hi, cs=const_s: [(off + lo, off + min(hi, cs - 1))] if lo <= cs - 1 else [],
                    ))
                has_true_above = ((t + 1) in bus_iv and (t + 1) in incs)
                if has_true_above:
                    const_ab, cap_ab, rem_ab = comb(p, t + 1), comb(p + 1, t + 1), comb(p, t)
                    rem_w_ab = max(1, (rem_ab - 1).bit_length()) if rem_ab > 1 else 0
                    w_ab = max(1, (cap_ab - 1).bit_length()) if cap_ab > 1 else 0
                    shifts_in = {j for tt, j in r4_fold if tt == t + 1 and j < rem_w_ab}
                    shifts_in |= {j for j in pending_shifts.get(t + 1, ()) if j < rem_w_ab}
                    pend_t |= shifts_in
                    hi_cap = ((1 << w_ab) - 1) if pending_shifts.get(t + 1) else (cap_ab - 1)
                    step_r = 1 << rem_w_ab

                    def _shift_blk(off_r, rlo, rhi, cab=const_ab, sr=step_r, sh=shifts_in):
                        ylo, yhi = (rlo - cab) & (sr - 1), (rhi - cab) & (sr - 1)
                        if (rhi - rlo) >= sr or ylo > yhi:
                            return [(off_r, off_r + sr - 1)]
                        res_r = [(off_r + ylo, off_r + yhi)]
                        for sj in sh:
                            res_r.append((off_r + min(sr - 1, ylo + (1 << sj)),
                                          off_r + min(sr - 1, yhi + (1 << sj))))
                        return res_r

                    def _sub_top(off, lo, hi, cab=const_ab, hcap=hi_cap, rw=rem_w_ab, sfn=_shift_blk):
                        slo, shi = max(lo, cab), min(hi, hcap)
                        if slo > shi:
                            return []
                        return [(off + a_r, off + b_r) for a_r, b_r in split_blocks_c([(slo, shi)], rw, sfn)]

                    iv_list.extend(split_blocks_c(bus_iv[t + 1], w_ab, _sub_top))
                new_bus_iv[t] = merge_iv_c(iv_list)
                new_pend[t] = frozenset(pend_t)
                if has_true_above and not has_true_stay and (t + 1) in r4b_applied and not pending_shifts.get(t + 1):
                    new_msb[t] = r4b_applied[t + 1]

        T = {t: v for t, v in newT.items() if v != ZERO_L}
        bus_iv, r4b_msb_only, pending_shifts = new_bus_iv, new_msb, new_pend
        if not T or p == 0:
            continue
        next_cap = max(comb(p, t) for t in T)
        next_w = max(1, (next_cap - 1).bit_length()) if next_cap > 1 else 0
        s = s[:next_w]
        for t, const, cap_t, inc, carries, w_t, rem_w in new_s_terms:
            if _step_out is not None:
                _step_out.append((p, t, len(c.nodes)))
            ns = list(s)
            for j in range(min(next_w, w_t, rem_w)):
                cy, kb = carries[j]
                if (t, j) in r4_fold:
                    if kb == 0:
                        ns[j] = lgate(0b0110, ns[j], inc)
                    continue
                _hit("rule4_normal_kb1" if kb else "rule4_normal_kb0")
                flip = lgate(0b0100 if kb else 0b1000, inc, cy)
                ns[j] = lgate(0b0110, ns[j], flip)
            s = ns
    return [w_id if neg == 0 else c.NOT(w_id) for w_id, neg in member_lits]

def build_query(m, D):
    """The query circuit of proof.md §4.3: inputs the rank s (b = ceil(log2 C(m, D)) wires, least significant first)
    and the mask z (m wires); outputs v = 1_S (m wires) and q2 = z XOR v (m wires).
    Returns (circuit, s wires, z wires, v outputs, q2 outputs)."""
    c = Circuit()
    width = max(1, (comb(m, D) - 1).bit_length())
    s = [c.input() for _ in range(width)]
    z = [c.input() for _ in range(m)]
    v = build_unrank(c, s, m, D)
    q2 = [
        c.XNOR(zj, c.nodes[vj][1]) if (vj >= 0 and c.nodes[vj][0] == "not") else c.XOR(zj, vj)
        for zj, vj in zip(z, v)
    ]
    return c, s, z, v, q2


_Q = {}


def Q(m, D):
    """GQ: the number of gates of build_query(m, D) that feed an output (§4.3)."""
    if (m, D) not in _Q:
        c, _, _, v, q2 = build_query(m, D)
        _Q[(m, D)] = c.size(q2 + v)
    return _Q[(m, D)]


# ----------------------------------------------------------------------------- small-case test (rules §8.5)
def _slice(table, x, y, mask):
    """A two-input gate applied to bit-sliced values: bit j of each integer is the wire's value on input j."""
    out = 0
    if table & 1:
        out |= ~x & ~y
    if table & 2:
        out |= ~x & y
    if table & 4:
        out |= x & ~y
    if table & 8:
        out |= x & y
    return out & mask


def evaluate_sliced(c, columns, outputs):
    """Evaluate the built circuit on many inputs at once; columns[i] is the bit-sliced value of input wire i."""
    count = max(column.bit_length() for column in columns) if columns else 0
    mask = (1 << count) - 1 if count else 0
    val = {ZERO: 0, ONE: -1}
    for wire, column in zip(c.inputs, columns):
        val[wire] = column
    for i, node in enumerate(c.nodes):
        if node[0] == "g":
            val[i] = _slice(node[1], val[node[2]] & mask, val[node[3]] & mask, mask)
        elif node[0] == "not":
            val[i] = ~val[node[1]] & mask
    return [val[o] & mask for o in outputs], mask


def colex_subsets(m, D):
    """All D-subsets of {0..m-1} in colex order, enumerated directly (not by the circuit's greedy rule)."""
    return sorted(combinations(range(m), D), key=lambda S: tuple(reversed(S)))


# Exhaustive small cases (every rank s in [0, C(m, D)) AND every mask z in {0, 1}^m is evaluated):
# covers 100% of construction lines and rule-level branches of build_unrank used across all 39 listed points, including
# multi-step Rule 4b ((14, 7)) and interval/block hull collapses ((15, 3)).
SMALL_CASES = [(6, 3), (7, 3), (8, 3), (9, 3), (10, 3), (10, 5), (11, 3), (11, 5), (14, 7), (15, 3)]

# Supplementary high-degree / launch-scale functional checks (not claimed for §8.5 branch coverage).
REGIME_CASES = [(16, 5), (18, 9), (20, 7), (23, 5), (27, 11), (40, 17), (46, 13), (65, 29), (74, 25)]


def _rep_bits(val, width, times):
    """Tile a `width`-bit integer `val` `times` times by binary doubling."""
    res, cur, cur_w, n = 0, val, width, times
    while n:
        if n & 1:
            res = (res << cur_w) | cur
        n >>= 1
        if n:
            cur = (cur << cur_w) | cur
            cur_w <<= 1
    return res


def check_unrank_invariant(m, D):
    """Mechanically verify the whole-range simulation invariant (I1)-(I3) of proof.md §4.3
    on EVERY valid rank s in [0, C(m, D)) and EVERY step p = m - 1 .. 0 of build_unrank(m, D)."""
    cap = comb(m, D)
    c = Circuit()
    width = max(1, (cap - 1).bit_length())
    s_wires = [c.input() for _ in range(width)]
    snaps = []
    _ = build_unrank(c, s_wires, m, D, _trace_out=snaps)
    mk = (1 << cap) - 1
    val = {ZERO: 0, ONE: mk}
    for bi, w in enumerate(s_wires):
        val[w] = int("".join("1" if (rk >> bi) & 1 else "0" for rk in range(cap - 1, -1, -1)), 2)
    for idx_n, nd in enumerate(c.nodes):
        if nd[0] == "g":
            val[idx_n] = _slice(nd[1], val[nd[2]], val[nd[3]], mk)
        elif nd[0] == "not":
            val[idx_n] = (~val[nd[1]]) & mk

    cur_t = [D] * cap
    cur_r = list(range(cap))
    for p, T_snap, s_snap, iv_snap, msb_snap, pend_snap, r5b_snap, w_s in snaps:
        t_cols = {tf: (val[w] ^ (mk if ng else 0)) for tf, (w, ng) in T_snap.items()}
        s_cols = [(val[w] ^ (mk if ng else 0)) for w, ng in s_snap]
        for rk in range(cap):
            ts, rs = cur_t[rk], cur_r[rk]
            # (I1) State flags: exact one-hot for all t >= 2, and for t = 1 unless Rule 5b fired (m, D in {(6,3),(7,3)})
            for tf, col in t_cols.items():
                got = (col >> rk) & 1
                if tf >= 2 or not r5b_snap:
                    assert got == (1 if ts == tf else 0), ("I1", m, D, rk, p, tf, ts, got)
                else:
                    if ts == 1:
                        assert got == 1, ("I1-r5b-1", m, D, rk, p)
                    elif ts == 0:
                        assert got == 0, ("I1-r5b-0", m, D, rk, p)
                    elif rs < p:
                        assert got == 1, ("I1-r5b-hi", m, D, rk, p, ts, rs)
            # (I3) Physical bus value lies in sound true-state interval set bus_iv[ts]
            s_bus = sum(((s_cols[bi] >> rk) & 1) << bi for bi in range(w_s))
            assert ts in iv_snap and any(a <= s_bus <= bv for a, bv in iv_snap[ts]), (
                "I3", m, D, rk, p, ts, rs, s_bus, iv_snap.get(ts)
            )
            # (I2) Low w_{ts} bits equal exact residual rs or Rule-4b shifted rs + 2^j (with shift j in pend_snap[ts])
            if ts >= 1:
                w_ts = min(w_s, max(1, (comb(p + 1, ts) - 1).bit_length()))
                s_lo = s_bus & ((1 << w_ts) - 1)
                if s_lo != rs:
                    diff = s_lo - rs
                    assert diff > 0 and (diff & (diff - 1)) == 0, ("I2-pow2", m, D, rk, p, ts, rs, s_lo)
                    j_sh = diff.bit_length() - 1
                    assert j_sh in pend_snap.get(ts, ()), ("I2-pend", m, D, rk, p, ts, j_sh, pend_snap.get(ts))
                    assert rs >= comb(p, ts) and rs < diff, ("I2-contract", m, D, rk, p, ts, rs, s_lo)
                if ts in msb_snap and msb_snap[ts] == (w_ts - 1, comb(p, ts)):
                    assert ((s_lo >> (w_ts - 1)) & 1) == (1 if rs >= comb(p, ts) else 0), ("I2-msb", m, D, rk, p, ts)
                c_pt = comb(p, ts)
                if rs >= c_pt:
                    cur_r[rk] = rs - c_pt
                    cur_t[rk] = ts - 1
    return cap * len(snaps)


def branch_coverage_report(cases=SMALL_CASES, target_params=None):
    """Return a deterministic per-branch coverage report over the exhaustive `cases` alone vs `target_params`
    (defaulting to `PARAMS`): for each branch in `build_unrank`, records which exhaustive cases fire it,
    total firings in `cases`, and total firings in `target_params`. Asserts 0 uncovered branches."""
    if target_params is None:
        target_params = PARAMS
    per_branch_exh = {}
    per_branch_cases = {}
    for m, D in cases:
        bc = {}
        c = Circuit()
        sw = [c.input() for _ in range(max(1, (comb(m, D) - 1).bit_length()))]
        build_unrank(c, sw, m, D, _branch_counts=bc)
        for name, cnt in bc.items():
            per_branch_exh[name] = per_branch_exh.get(name, 0) + cnt
            per_branch_cases.setdefault(name, []).append(((m, D), cnt))
    per_branch_par = {}
    for m, D in target_params:
        bc = {}
        c = Circuit()
        sw = [c.input() for _ in range(max(1, (comb(m, D) - 1).bit_length()))]
        build_unrank(c, sw, m, D, _branch_counts=bc)
        for name, cnt in bc.items():
            per_branch_par[name] = per_branch_par.get(name, 0) + cnt
    missing = sorted(set(per_branch_par) - set(per_branch_exh))
    assert not missing, ("uncovered_branches_in_PARAMS", missing)
    rows = []
    for name in sorted(set(per_branch_exh) | set(per_branch_par)):
        rows.append({
            "branch": name,
            "exhaustive_firings": per_branch_exh.get(name, 0),
            "params_firings": per_branch_par.get(name, 0),
            "exhaustive_cases": per_branch_cases.get(name, []),
        })
    return rows


def small_case_test(cases=SMALL_CASES, regime_cases=None, verbose=False):
    """Exhaustively verify every (m, D) in `cases`:
      1. Mechanically checks the simulation invariant (I1)-(I3) of proof.md §4.3 on every rank s < C(m, D)
         and every step p = m - 1 .. 0 (covering (6, 3, 3) within the exhaustive sweep).
      2. Builds the exact counted query circuit `build_query(m, D)` and evaluates it exhaustively on EVERY
         valid input — every rank s < C(m, D) and every mask z in {0, 1}^m — via chunked bit-slicing,
         comparing v and q2 against 1_S and z XOR 1_S for the s-th D-subset S in colex order (enumerated
         directly by sorting and checked against s = sum_t C(c_t, t)).
      3. When `cases` is the default `SMALL_CASES`, verifies `branch_coverage_report()` (0 rule-level
         tags in `PARAMS` missed by the exhaustive cases alone).

    The 10 default `SMALL_CASES` exhaustively cover 100% of the rule-level tags and source lines of
    `build_unrank` used across all listed points (no branch coverage is claimed from `REGIME_CASES`).
    When `cases` is the default `SMALL_CASES` (or `regime_cases` is supplied explicitly), also runs
    supplementary functional checks on `REGIME_CASES` (205 to 239 deduplicated deterministic (s, z)
    inputs per case, 143,832 output-wire checks total).
    Returns the total number of (input, output wire) pairs checked; raises AssertionError on any mismatch."""
    if cases is SMALL_CASES:
        cov_rows = branch_coverage_report(cases, PARAMS)
        if verbose:
            for r in cov_rows:
                first_cases = ", ".join(f"{p}:{n}" for p, n in r["exhaustive_cases"][:4])
                print(f"  {r['branch']:24s} exh={r['exhaustive_firings']:5d} params={r['params_firings']:6d} cases=[{first_cases}]")
    checked = 0
    for m, D in cases:
        check_unrank_invariant(m, D)
        subsets = colex_subsets(m, D)
        for s_value, S in enumerate(subsets):
            assert sum(comb(ct, t) for t, ct in enumerate(S, start=1)) == s_value
        c, s, z, v, q2 = build_query(m, D)
        assert c.size(q2 + v) == Q(m, D)
        block = 1 << m
        ones_blk = (1 << block) - 1
        z_cols = [int("".join("1" if (zv >> p) & 1 else "0" for zv in range(block - 1, -1, -1)), 2) for p in range(m)]
        z_flip = [ones_blk ^ zc for zc in z_cols]
        chunk = max(1, min(len(subsets), (1 << 18) // block))
        for off in range(0, len(subsets), chunk):
            end = min(len(subsets), off + chunk)
            cnt = end - off
            columns = []
            for bi in range(len(s)):
                col = 0
                for sv in range(end - 1, off - 1, -1):
                    col = (col << block) | (ones_blk if ((sv >> bi) & 1) else 0)
                columns.append(col)
            for p in range(m):
                columns.append(_rep_bits(z_cols[p], block, cnt))
            outs, _ = evaluate_sliced(c, columns, v + q2)
            for p in range(m):
                want_v, want_q2 = 0, 0
                for sv in range(end - 1, off - 1, -1):
                    in_s = (p in subsets[sv])
                    want_v = (want_v << block) | (ones_blk if in_s else 0)
                    want_q2 = (want_q2 << block) | (z_flip[p] if in_s else z_cols[p])
                assert outs[p] == want_v, ("v", m, D, p, off)
                assert outs[m + p] == want_q2, ("q2", m, D, p, off)
                checked += 2 * cnt * block

    if regime_cases is None:
        regime_cases = REGIME_CASES if cases is SMALL_CASES else ()
    for m, D in regime_cases:
        cap = comb(m, D)
        c, s_w, z_w, v_w, q2_w = build_query(m, D)
        assert c.size(q2_w + v_w) == Q(m, D)
        s_vals = list(range(min(32, cap))) + list(range(max(0, cap - 32), cap))
        for p_i in range(m - 1, -1, -1):
            for t_i in (1, D):
                if t_i <= p_i + 1 and D - t_i <= m - 1 - p_i:
                    pref = sum(comb(p_i + 1 + idx, t_i + idx + 1) for idx in range(D - t_i))
                    cv = comb(p_i, t_i)
                    for sv in (cv - 1, cv):
                        if 0 <= sv < comb(p_i + 1, t_i):
                            s_vals.append(pref + sv)
        h = 0x9E3779B97F4A7C15 ^ (m << 16) ^ D
        while len(s_vals) < 256:
            h = (h * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
            s_vals.append(h % cap)
        s_vals = sorted(set(s_vals))[:256]
        z_vals = []
        for _ in range(len(s_vals)):
            h = (h * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
            z_vals.append((h ^ (h >> 17)) & ((1 << m) - 1))
        cols = [int("".join("1" if (sv >> bi) & 1 else "0" for sv in reversed(s_vals)), 2) for bi in range(len(s_w))]
        cols += [int("".join("1" if (zv >> p_i) & 1 else "0" for zv in reversed(z_vals)), 2) for p_i in range(m)]
        outs, _ = evaluate_sliced(c, cols, v_w + q2_w)
        for idx_k, (sv, zv) in enumerate(zip(s_vals, z_vals)):
            S = [p_i for p_i in range(m) if (outs[p_i] >> idx_k) & 1]
            assert len(S) == D, ("weight", m, D, sv, S)
            assert sum(comb(ct, t_i) for t_i, ct in enumerate(S, start=1)) == sv, ("rank", m, D, sv, S)
            got_v = sum(1 << p_i for p_i in S)
            got_q2 = sum(((outs[m + p_i] >> idx_k) & 1) << p_i for p_i in range(m))
            assert got_q2 == (zv ^ got_v), ("q2", m, D, sv, zv)
            checked += 2 * m
    return checked

# ----------------------------------------------------------------------------- reconstruction (§4.4) and preprocessing (§4.1)
def GR_formula(m, D, w=W):
    """G_R of proof.md §4.4: predicates, pairwise server XOR, masking, accumulation, copy selection."""
    r = (D - 1) // 2
    v = V(m, r)
    return sum(comb(m, s) for s in range(2, r + 1)) + w * (3 * v - 2) + 3 * (w - 1)


def ball_sets(m, r):
    """The sets E with |E| <= r in the public answer order: by size, then lexicographically."""
    return [E for s in range(r + 1) for E in combinations(range(m), s)]


def build_reconstruct(m, D, w=W):
    """Reconstruction circuit of §4.4 for block width w (a power of two). Inputs, in order: v_0..v_{m-1}
    (client state 1_S), the log2(w) bits of the copy number c (LSB first), server 1's blocks A_E and then
    server 2's blocks B_E (w bits each, E in ball_sets order). Output: bit c of XOR_{E subset of S} (A_E xor B_E)."""
    r = (D - 1) // 2
    c = Circuit()
    v = [c.input() for _ in range(m)]
    cb = [c.input() for _ in range(w.bit_length() - 1)]
    Es = ball_sets(m, r)
    A = [[c.input() for _ in range(w)] for _ in Es]
    B = [[c.input() for _ in range(w)] for _ in Es]
    pi = {}
    for E in Es:                                   # predicates pi_E = [E subset of S]
        if len(E) == 0:
            pi[E] = ONE
        elif len(E) == 1:
            pi[E] = v[E[0]]
        else:
            pi[E] = c.AND(pi[E[:-1]], v[E[-1]])
    Y = None
    for e_idx, E in enumerate(Es):
        X = [c.XOR(a, b) for a, b in zip(A[e_idx], B[e_idx])]     # the two servers' blocks for E
        Mk = X if len(E) == 0 else [c.AND(pi[E], xb) for xb in X]  # masked by pi_E
        Y = Mk if Y is None else [c.XOR(yb, mb) for yb, mb in zip(Y, Mk)]
    items, level = list(Y), 0                       # select bit c: tree of w - 1 multiplexers
    while len(items) > 1:
        nxt = [c.MUX(cb[level], items[a], items[a + 1]) for a in range(0, len(items) - 1, 2)]
        items, level = nxt, level + 1
    return c, v, cb, A, B, Es, items[0]


def build_preprocess(m, D):
    """Per-copy preprocessing circuit of §4.1 (subset zeta transform from the degree-D layer).
    Inputs: a_T for the D-subsets T in colex order. Outputs: f(y) for y = 0 .. 2^m - 1."""
    c = Circuit()
    subsets = colex_subsets(m, D)
    a = [c.input() for _ in subsets]
    F = [ZERO] * (1 << m)
    for wire, T in zip(a, subsets):
        F[sum(1 << p for p in T)] = wire
    for p in range(m):
        for y in range(1 << m):
            if (y >> p) & 1:
                F[y] = c.XOR(F[y], F[y ^ (1 << p)])
    return c, subsets, F


def _det_rng(seed):
    h = [seed & ((1 << 64) - 1)]
    def nxt():
        h[0] = (h[0] * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
        return h[0] >> 11
    return nxt


def preprocess_test(cases=((6, 3), (7, 3), (8, 3), (10, 3), (10, 5), (11, 5), (12, 5))):
    """Checks G_P per copy = Z(m, D) on the built circuit, and its outputs against the definition
    f(y) = XOR_{T subset of y, |T| = D} a_T on 64 deterministic pseudo-random coefficient vectors."""
    checked = 0
    for m, D in cases:
        c, subsets, F = build_preprocess(m, D)
        assert c.size([o for o in F if o >= 0]) == Z(m, D), ("Z", m, D)
        rnd = _det_rng(1000 * m + D)
        cols = [rnd() & ((1 << 64) - 1) for _ in subsets]
        outs, _ = evaluate_sliced(c, cols, [o for o in F if o >= 0])
        it = iter(outs)
        for y in range(1 << m):
            want = 0
            for col, T in zip(cols, subsets):
                if all((y >> p) & 1 for p in T):
                    want ^= col
            got = next(it) if F[y] >= 0 else 0
            assert got == want, ("f", m, D, y)
            checked += 64
    return checked


def _scheme_vectors(m, D, w, z_list, seed):
    """Valid executions of the whole scheme for one pseudo-random database: every rank s, every z in z_list,
    every copy c. Returns (N, input columns in build_reconstruct order, expected output column)."""
    r = (D - 1) // 2
    subsets = colex_subsets(m, D)
    rnd = _det_rng(seed)
    coef = [rnd() & ((1 << w) - 1) for _ in subsets]          # word of the w copies' coefficients a^c_T
    F = [0] * (1 << m)
    for word, T in zip(coef, subsets):
        F[sum(1 << p for p in T)] = word
    for p in range(m):                                         # f_c(y) for all copies at once
        for y in range(1 << m):
            if (y >> p) & 1:
                F[y] ^= F[y ^ (1 << p)]
    Es = ball_sets(m, r)
    emask = [sum(1 << p for p in E) for E in Es]
    lw = w.bit_length() - 1
    nin = m + lw + 2 * len(Es) * w
    bits = [[] for _ in range(nin)]
    expect = []
    for s, S in enumerate(subsets):
        vS = sum(1 << p for p in S)
        for z in z_list:
            A = [F[z ^ em] for em in emask]
            Bv = [F[z ^ vS ^ em] for em in emask]
            for cc in range(w):
                k = 0
                for p in range(m):
                    bits[k].append((vS >> p) & 1); k += 1
                for p in range(lw):
                    bits[k].append((cc >> p) & 1); k += 1
                for word in A + Bv:
                    for b in range(w):
                        bits[k].append((word >> b) & 1); k += 1
                expect.append((coef[s] >> cc) & 1)                # x_i, i = w s + c
    to_col = lambda lst: int("".join("1" if t else "0" for t in reversed(lst)), 2)
    return len(expect), [to_col(b) for b in bits], to_col(expect)


RECON_CASES = [(6, 3, 2, None), (7, 3, 4, None), (8, 3, 4, None), (10, 5, 2, 48)]


def reconstruct_test(cases=RECON_CASES, databases=3):
    """For each (m, D, w): (1) the built reconstruction circuit has exactly GR_formula(m, D, w) gates, all
    feeding the output; (2) on valid executions (pseudo-random databases, every rank, every z -- or a fixed
    deterministic sample of z when given -- and every copy) it outputs x_i; (3) every gate is output-level
    irredundant: for each gate and each replacement in {0, 1, a, ~a, b, ~b} a valid execution is found on which
    the output changes (a witness, so the gate is not padding of kind 3 at these parameters)."""
    checked, witnessed = 0, 0
    for m, D, w, zsample in cases:
        c, v, cb, A, B, Es, out = build_reconstruct(m, D, w)
        gates = [i for i, nd in enumerate(c.nodes) if nd[0] != "in"]
        assert c.size([out]) == GR_formula(m, D, w) == len(gates), ("GR", m, D, w)
        if zsample is None:
            z_list = list(range(1 << m))
        else:
            rnd = _det_rng(77 * m + D)
            z_list = sorted({rnd() & ((1 << m) - 1) for _ in range(zsample)})
        runs = []
        for d in range(databases):
            N, cols, expect = _scheme_vectors(m, D, w, z_list, 7919 * d + 31 * m + D)
            outs, mask = evaluate_sliced(c, cols, [out])
            assert outs[0] == expect, ("recon", m, D, w, d)
            checked += N
            runs.append((cols, expect, mask))
        for g in gates:
            nd = c.nodes[g]
            assert nd[0] == "g", "no standalone NOT gates are built"
            reps = ["0", "1", "a", "~a", "b", "~b"]
            for rep in reps:
                found = False
                for cols, expect, mask in runs:
                    val = {ZERO: 0, ONE: mask}
                    for wire, col in zip(c.inputs, cols):
                        val[wire] = col
                    for i, node in enumerate(c.nodes):
                        if node[0] != "g":
                            continue
                        if i == g:
                            a_, b_ = val[node[2]], val[node[3]]
                            val[i] = {"0": 0, "1": mask, "a": a_, "~a": ~a_ & mask,
                                      "b": b_, "~b": ~b_ & mask}[rep]
                        else:
                            val[i] = _slice(node[1], val[node[2]], val[node[3]], mask)
                    if val[out] != expect:
                        found = True
                        break
                assert found, ("removable gate", m, D, w, g, rep)
                witnessed += 1
    return checked, witnessed


# ----------------------------------------------------------------------------- the cost theorem (§5)
def point(m, D, w=W):
    if D % 2 == 0 or D < 3 or 2 * D > m:
        raise ValueError("needs odd D with 3 <= D <= m/2")
    if (m, D) == (6, 3):
        raise ValueError("(6, 3) is outside Theorem I's range (proof.md section 0)")
    r = (D - 1) // 2
    v = V(m, r)
    server = dict(S=w * 2 ** m, R=v, B=v, U=w * v, GA=m, GP=w * Z(m, D), Cq=m, Ca=w * v)
    GR = GR_formula(m, D, w)
    return dict(family="finite-differences", variant="fd-table-4KiB", params=dict(m=m, D=D, k=w),
                source_stated=True, n0=w * comb(m, D), servers=[dict(server), dict(server)],
                GQ=Q(m, D), GR=GR, kc="perfect", kp="perfect")


# The native points this submission declares: for each grid size n = 10^9..10^24, the instance whose padded or
# copied form has the fewest server work W within S <= 16 n, and the one with the fewest W within the storage cap
# (31 distinct instances).
PARAMS = [(16, 5), (20, 7), (23, 5), (23, 9), (27, 11), (29, 5), (29, 7), (32, 13), (33, 9), (35, 15), (36, 9),
          (36, 15), (40, 17), (41, 11), (41, 17), (43, 13), (45, 19), (46, 13), (51, 15), (52, 23), (53, 17),
          (53, 23), (56, 17), (56, 25), (60, 19), (61, 27), (64, 21), (65, 29), (66, 21), (70, 23), (74, 25),
          # added for the nominated direct sums and regime minima at n = 10^23 (proof.md section 6)
          (58, 29), (62, 27), (63, 23), (65, 25), (66, 27), (67, 21), (71, 23),
          # parts of the composition of Part II
          (68, 21)]

# Nominated direct sums (rules section 5.3), at most 8 per grid size: (X, a, Y, b) with a n_X + b n_Y >= n.
NOMINATIONS = {
    23: [((67, 21), 4, (71, 23), 1),     # fewest W (and C, L, W*L, W*C, C*L) within the storage cap
         ((65, 29), 1, (62, 27), 2),     # fewest W within S <= 16 n
         ((65, 25), 4, (63, 23), 5),     # fewest W within S <= 64 n
         ((66, 27), 1, (65, 25), 1)],    # fewest W*P
}


# ----------------------------------------------------------------------------- Part II: compositions (§8)
# Exact closed forms of the challenge's reference circuits (rules.md section 5, checker 6.3-fix9): D = divmod by a
# constant, E = subtract a constant and compare, M = multiplexer tree. They agree with checkers/reference_circuits.py.
def ref_width(n):
    return max(1, (n - 1).bit_length())


def ref_D(n, m):
    l = ref_width(n)
    k = (m & -m).bit_length() - 1
    mo = m >> k
    lp = l - k
    d = (mo - 1).bit_length()
    if mo == 1 or lp < d:
        return 0
    s = lp - d + 1
    wd = ((1 << d) - 1 - mo).bit_length()
    sig = 1 if 3 * mo <= (1 << (d + 1)) else 0
    return (2 * d - 1 + max(0, wd - 1)) + (s - 1) * (3 * d - 1) - max(0, s - 2) * sig


def ref_E(n, m):
    l = ref_width(n)
    if m % (1 << l) == 0:
        return 0
    k0 = (m & -m).bit_length() - 1
    if 0 < m < (1 << l):
        return 2 * (l - k0) - 1
    return max(1, 2 * (l - k0) - 2)


def ref_M(k, b):
    return 3 * (k - 1) * b


def sel_cost(p, k):
    """Gates to recover the bit of copy q among k copies of point p (rules section 5, Sel)."""
    if k == 1:
        return p["GR"]
    s1, s2 = p["servers"]
    return min(p["GR"] + ref_M(k, s1["Ca"]) + ref_M(k, s2["Ca"]), k * p["GR"] + ref_M(k, 1))


def comp_sel(p, k):
    """Theorem II's per-part selection: one reconstruction of the copy picked by multiplexing each server's k
    sub-answers with the reference M(k, C_a) (strategy (i) of rules section 5 Sel); no multiplexer when k = 1."""
    if k == 1:
        return p["GR"]
    s1, s2 = p["servers"]
    return p["GR"] + ref_M(k, s1["Ca"]) + ref_M(k, s2["Ca"])


def align(s, w=W):
    return -(-s // w) * w


# The challenge's reference divider, copied verbatim from checkers/reference_circuits.py (checker 6.3-fix9), so that
# the composed query can be built in one circuit with the reference D/E gates (rules section 5).
def divmod_constant(c, x, m):
    """Range-aware carry-delta restoring long division of x (wires, LSB first) by constant m >= 1.

    Output-level single-gate ODC-irredundant under {0, 1, a, ~a, b, ~b} (and zero absorbable NOTs)
    BY CONSTRUCTION over the full 2^len(x) domain for every len(x) >= 1 and m >= 1:
      - Strips trailing 2^k factor of m (wire-only).
      - For odd m_odd >= 3 with d = (m_odd - 1).bit_length(), each active step j uses the carry chain
        for xv + (2^w - m_odd) to produce ge = [xv >= m_odd] = q[j] and updates the remainder via
        the algebraic cancellation MUX(ge, xv[p], xv[p] ^ neg[p] ^ c_{p-1}) = xv[p] ^ (ge & (neg[p] ^ c_{p-1})),
        simplifying to xv[p] ^ ge at p = 0, at p >= (xmax - m_odd).bit_length() on the first active step,
        and at p = d - 1 on non-final steps (j > 0) whenever 3 * m_odd <= 2^(d + 1).
    Returns (quotient wires, remainder wires), quotient of len(x) bits, remainder of bit_length(m - 1) bits.
    Exact closed form D(n, m) for l = index_width(n), k = v_2(m), m_odd = m >> k, lh = l - k,
    d = (m_odd - 1).bit_length():
      0 if (m_odd == 1 or lh < d) else
      (2*d - 1 + max(0, ((1 << d) - 1 - m_odd).bit_length() - 1))
      + (lh - d) * (3*d - 1) - max(0, lh - d - 1) * int(3 * m_odd <= (1 << (d + 1))).
    """
    l = len(x)
    k = (m & -m).bit_length() - 1
    m_odd = m >> k
    if m_odd == 1:                                            # power of two: wiring only
        return x[k:] + [ZERO] * k, x[:k]
    if l <= k:
        return [ZERO] * l, x + [ZERO] * (k - l)
    x_hi = x[k:]
    lh = len(x_hi)
    d = (m_odd - 1).bit_length()
    small_m = (3 * m_odd <= (1 << (d + 1)))
    r, rmax = [], 0                                           # partial remainder wires and upper bound
    q_hi = [ZERO] * lh
    for j in range(lh - 1, -1, -1):
        xv = [x_hi[j]] + r                                    # 2R + x_j
        xmax = 2 * rmax + 1
        if xmax < m_odd:                                      # cannot reach m_odd yet: q_j = 0
            r, rmax = xv, xmax
            continue
        w_diff = (xmax - m_odd).bit_length()
        w_xv = len(xv)
        neg_w = (1 << w_xv) - m_odd                           # carry out of bit w_xv - 1 is [xv >= m_odd]
        carry = ZERO
        carries = [ZERO] * w_xv
        for p in range(w_xv):
            carries[p] = carry
            kb = (neg_w >> p) & 1
            xp = xv[p]
            carry = c.AND(xp, carry) if kb == 0 else c.OR(xp, carry)
        ge = carry
        q_hi[j] = ge
        new_r = []
        for p in range(d):
            if p == 0 or p >= w_diff or (j > 0 and p == d - 1 and small_m):
                new_r.append(c.XOR(xv[p], ge))
            else:
                kb = (neg_w >> p) & 1
                cp = carries[p]
                # ge & (~cp) is table 0b0100; ge & cp is table 0b1000
                delta = c.gate(0b0100 if kb else 0b1000, ge, cp)
                new_r.append(c.XOR(xv[p], delta))
        r = new_r
        rmax = m_odd - 1
    r = r + [ZERO] * (d - len(r))
    return q_hi + [ZERO] * k, x[:k] + r[:d]



def _nonselected_bits(off, span, size, n0, l):
    """OR of all values r = ((i - off) mod 2^l) mod size over the indices i in [0, off) and [off + span, n0), i.e. the
    executions on which a part with offset `off`, span a*size and size `size` is not selected (exact, by intervals):
    bit j of the result is 1 iff bit j of the local offset is 1 on some such execution."""
    ivs = []
    if off + span < n0:
        ivs.append((span, n0 - off - 1))                       # v = i - off, no wrap
    if off > 0:
        ivs.append(((1 << l) - off, (1 << l) - 1))             # v = i - off + 2^l (wrapped)
    acc = 0
    for lo, hi in ivs:
        if hi - lo + 1 >= size:
            rs = [(0, size - 1)]
        else:
            a_, b_ = lo % size, hi % size
            rs = [(a_, b_)] if a_ <= b_ else [(a_, size - 1), (0, b_)]
        for x, y in rs:
            for j in range(max(1, y.bit_length())):
                if (x >> j) & 1:
                    acc |= 1 << j
                else:
                    z = (x | (1 << j)) & ~((1 << j) - 1)
                    if z <= y:
                        acc |= 1 << j
    return acc


def build_composite_query(parts, w=W):
    """The composed client's query circuit of proof.md section 8 as ONE gate-level circuit: the index inputs
    (l = ref_width(n0) bits), the reference chain D(n0, n_t) / E(n0, a_t n_t) for t = 1..p, then for each part t the
    unranking module of Theorem I on the rank bits of the local offset (bits b.. of D's remainder, since
    n_t = 2^b C(m_t, D_t) with w = 2^b; b = 15 at the listed points, smaller w only in the small-case test) and the
    masks z_t (m_t fresh coin wires), with outputs v_t and q2_t = z_t XOR v_t.
    The builder folds constants and merges identical gates across the whole circuit, so a module gate that would
    repeat a gate of another module or a reference gate is that existing wire.
    Returns (circuit, index wires, number of nodes of the reference part, module outputs, per-part data)."""
    if w < 1 or w & (w - 1):
        raise ValueError("w must be a power of two")
    b = w.bit_length() - 1
    c = Circuit()
    sizes = [w * comb(m, D) for (m, D), _ in parts]
    n0 = sum(a * s for (_, a), s in zip(parts, sizes))
    l = ref_width(n0)
    x = [c.input() for _ in range(l)]
    v, per = x, []
    for t, (((m, D), a), s) in enumerate(zip(parts, sizes)):
        q, r = divmod_constant(c, v, s)
        flag = None
        if t < len(parts) - 1:
            v_next, flag = add_constant(c, v, (1 << l) - (a * s % (1 << l)), l)
        per.append(dict(m=m, D=D, a=a, q=q, r=r, flag=flag))
        if t < len(parts) - 1:
            v = v_next
    ref_nodes = len(c.nodes)
    # Dummy routing: a part that does not hold i gets local rank 0. For t < p, f_t = 0 iff i lies in part t (indices
    # of earlier parts wrap to v_t >= 2^l - O_t >= a_t n_t), so the selection bit of part t is NOT f_t; part p is
    # selected iff f_1 = ... = f_{p-1} = 1. A rank bit is masked (x AND NOT f_t, resp. x AND sel_p) only if it is 1 on
    # some execution where part t is not selected (_nonselected_bits); the others are already 0 there.
    ANDN = 0b0100                                        # x AND NOT y
    p = len(per)
    offs = [0]
    for d, s_ in zip(per, sizes):
        offs.append(offs[-1] + d["a"] * s_)
    sel_last = None
    for t, d in enumerate(per):
        m, D = d["m"], d["D"]
        width = max(1, (comb(m, D) - 1).bit_length())
        raw = d["r"][b:b + width]
        live = _nonselected_bits(offs[t], d["a"] * sizes[t], sizes[t], n0, l)
        if t < p - 1:
            rank = [c.gate(ANDN, rb, d["flag"]) if (live >> (b + j)) & 1 else rb for j, rb in enumerate(raw)]
        else:
            if any((live >> (b + j)) & 1 for j in range(width)):
                sel_last = per[0]["flag"]
                for d2 in per[1:p - 1]:
                    sel_last = c.AND(sel_last, d2["flag"])
            rank = [c.AND(rb, sel_last) if (live >> (b + j)) & 1 else rb for j, rb in enumerate(raw)]
        d["rank_raw"], d["rank"] = raw, rank
    outs = []
    for d in per:
        m, D = d["m"], d["D"]
        rank = d["rank"]
        z = [c.input() for _ in range(m)]
        steps = []
        start = len(c.nodes)
        vv = build_unrank(c, rank, m, D, _step_out=steps)
        q2 = [c.XNOR(zj, c.nodes[vj][1]) if (vj >= 0 and c.nodes[vj][0] == "not") else c.XOR(zj, vj)
              for zj, vj in zip(z, vv)]
        d.update(z=z, v=vv, q2=q2, steps=steps, start=start, end=len(c.nodes))
        outs += vv + q2
    return c, x, ref_nodes, outs, per


_QC = {}


def comp_query_gates(parts, w=W):
    """Qc(parts): the gates of build_composite_query that feed a module output and are not reference-circuit nodes.
    The reference chain itself is charged at its fixed sizes D(n0, n_t) and E(n0, a_t n_t)."""
    key = (tuple(parts), w)
    if key not in _QC:
        c, x, ref_nodes, outs, per = build_composite_query(parts, w)
        seen, stack = set(), [o for o in outs if o >= 0]
        while stack:
            u = stack.pop()
            if u in seen:
                continue
            seen.add(u)
            nd = c.nodes[u]
            if nd[0] == "g":
                stack += [y for y in nd[2:] if y >= 0]
            elif nd[0] == "not" and nd[1] >= 0:
                stack.append(nd[1])
        _QC[key] = sum(1 for u in seen if u >= ref_nodes and c.nodes[u][0] != "in")
    return _QC[key]


def comp_point(parts, w=W):
    """Composition of parts [((m_1, D_1), a_1), ..., ((m_p, D_p), a_p)], p >= 2, each a_t >= 1 copies of a Theorem I
    instance, as one native point of n0 = sum a_t n_t bits (proof.md Part II)."""
    if len(parts) < 2 or any(a < 1 for _, a in parts):
        raise ValueError("needs p >= 2 parts with a_t >= 1")
    pts = [point(m, D, w) for (m, D), _ in parts]
    n0 = sum(a * pt["n0"] for (_, a), pt in zip(parts, pts))
    servers = []
    for j in range(2):
        s = dict(S=0, R=0, B=0, U=0, GA=0, GP=0, Cq=0, Ca=0)
        for t, ((_, a), pt) in enumerate(zip(parts, pts)):
            sv = pt["servers"][j]
            last = t == len(parts) - 1
            s["S"] += (a - 1) * align(sv["S"], w) + sv["S"] if last else a * align(sv["S"], w)
            for f in ("R", "B", "U", "GA", "GP", "Ca"):
                s[f] += a * sv[f]
            s["Cq"] += sv["Cq"]
        servers.append(s)
    GQ = comp_query_gates(parts, w) + sum(ref_D(n0, pt["n0"]) for pt in pts) + \
        sum(ref_E(n0, a * pt["n0"]) for (_, a), pt in list(zip(parts, pts))[:-1])
    GR = sum(comp_sel(pt, a) for (_, a), pt in zip(parts, pts)) + 3 * (len(parts) - 1)
    return dict(family="finite-differences", variant="fd-composition", params=dict(parts=parts, k=w),
                source_stated=True, n0=n0, servers=servers, GQ=GQ, GR=GR, kc="perfect", kp="perfect")


def comp_id(parts):
    return "comp_" + "_".join("m%dD%dx%d" % (m, D, a) for (m, D), a in parts)


def composition_test(cases=(((6, 3), 2, (7, 3), 1, (8, 3), 3), ((7, 3), 1, (6, 3), 1), ((8, 3), 3, (6, 3), 2),
                            ((6, 3), 1, (6, 3), 1, (7, 3), 2, (6, 3), 1))):
    """Index routing of the composed client, for every index below n0, with the reference circuits' functions
    (D: (floor(v/m), v mod m); E: ((v - m) mod 2^l, [v >= m])) on l = ref_width(n0) bits: exactly one part is
    selected by the flag chain, its copy number is < a_t, and (part, copy, offset) recovers the index; every part's
    offset is a valid index (< n_t). Small Theorem I instances with w = 1 give the sizes n_t = C(m, D)."""
    checked = 0
    for case in cases:
        parts = [((case[2 * t][0], case[2 * t][1]), case[2 * t + 1]) for t in range(len(case) // 2)]
        sizes = [comb(m, D) for (m, D), _ in parts]
        n0 = sum(a * s for (_, a), s in zip(parts, sizes))
        l = ref_width(n0)
        offsets = [0]
        for (_, a), s in zip(parts, sizes):
            offsets.append(offsets[-1] + a * s)
        for i in range(n0):
            v, flags, routes = i, [], []
            for t, ((_, a), s) in enumerate(zip(parts, sizes)):
                q, r = divmod(v, s)
                assert 0 <= r < s
                routes.append((q, r))
                if t < len(parts) - 1:
                    flags.append(1 if v >= a * s else 0)
                    v = (v - a * s) % (1 << l)
            t_sel = next((t for t, f in enumerate(flags) if f == 0), len(parts) - 1)   # the mux chain
            q, r = routes[t_sel]
            assert q < parts[t_sel][1] and offsets[t_sel] + q * sizes[t_sel] + r == i, (case, i)
            assert offsets[t_sel] <= i < offsets[t_sel + 1]
            checked += 1
    return checked


COMPOSITE_CASES = (
    # (parts, w): every index below n0 and every mask vector (z_1, ..., z_p) is evaluated.
    ((((6, 3), 1), ((3, 1), 1)), 1),
    ((((7, 3), 2), ((8, 3), 1)), 2),
    ((((9, 3), 1), ((3, 1), 1), ((4, 1), 1)), 1),
    ((((10, 3), 1), ((2, 1), 2), ((3, 1), 1), ((2, 1), 1)), 1),
    ((((10, 5), 1), ((3, 1), 1)), 1),
    ((((11, 3), 1), ((4, 1), 1)), 1),
    ((((11, 5), 1), ((3, 1), 1)), 1),
    ((((14, 7), 1), ((2, 1), 1)), 1),
    ((((15, 3), 1), ((2, 1), 1)), 1),
    ((((7, 3), 1), ((5, 3), 1)), 4),
)


def _eval_cone(c, colmap, outputs, mask):
    """Bit-sliced evaluation of the gates feeding `outputs`, freeing every value after its last use."""
    need, stack = set(), [o for o in outputs if o >= 0]
    while stack:
        u = stack.pop()
        if u in need:
            continue
        need.add(u)
        nd = c.nodes[u]
        if nd[0] == "g":
            stack += [y for y in nd[2:] if y >= 0]
        elif nd[0] == "not" and nd[1] >= 0:
            stack.append(nd[1])
    order = sorted(need)
    last = {}
    for u in order:
        nd = c.nodes[u]
        for y in (nd[2:] if nd[0] == "g" else nd[1:] if nd[0] == "not" else ()):
            if y >= 0:
                last[y] = u
    keep = set(o for o in outputs if o >= 0)
    val = {ZERO: 0, ONE: mask}
    for u in order:
        nd = c.nodes[u]
        if nd[0] == "in":
            val[u] = colmap[u]
        elif nd[0] == "g":
            val[u] = _slice(nd[1], val[nd[2]], val[nd[3]], mask)
            for y in nd[2:]:
                if y >= 0 and last.get(y) == u and y not in keep:
                    del val[y]
        else:
            val[u] = ~val[nd[1]] & mask
            if nd[1] >= 0 and last.get(nd[1]) == u and nd[1] not in keep:
                del val[nd[1]]
    return [val[o] for o in outputs]


def composite_query_test(cases=COMPOSITE_CASES, chunk_bits=20):
    """The composed query circuit (build_composite_query, the same builder as at the listed points, here with small
    Theorem I-style modules and w = 2^b, b in {0, 1, 2}) on EVERY valid input: every index i < n0 and every mask
    vector (z_1, ..., z_p) in {0,1}^(m_1 + ... + m_p), bit-sliced. For each part t the outputs must be v_t = 1_S and
    q2_t = z_t XOR v_t, where S is the colex-unranked subset of rank floor(r_t / w), r_t being the reference chain's
    offset (v_1 = i, v_{t+1} = (v_t - a_t n_t) mod 2^l, r_t = v_t mod n_t), computed here directly with integers.
    Also checks that comp_query_gates counts the built circuit's reachable non-reference gates.
    Returns (number of (index, mask) inputs, number of output-bit checks)."""
    inputs_checked = checks = 0
    for parts, w in cases:
        parts = list(parts)
        b = w.bit_length() - 1
        c, x, ref_nodes, outs, per = build_composite_query(parts, w)
        sizes = [w * comb(m, D) for (m, D), _ in parts]
        n0 = sum(a * s for (_, a), s in zip(parts, sizes))
        l = ref_width(n0)
        M = sum(d["m"] for d in per)
        B = 1 << M
        assert B >= 8
        z_wires = [zw for d in per for zw in d["z"]]
        subsets = {(d["m"], d["D"]): colex_subsets(d["m"], d["D"]) for d in per}
        R_full = max(1, (1 << chunk_bits) >> M)
        pat = [sum(1 << pos for pos in range(B) if (pos >> j) & 1) for j in range(M)]
        all_out = []
        for d in per:
            all_out += d["v"] + d["q2"]
        ones_blk, zero_blk = b"\xff" * (B // 8), b"\x00" * (B // 8)
        zcols_cache = {}
        for i0 in range(0, n0, R_full):
            R = min(R_full, n0 - i0)
            mask = (1 << (R * B)) - 1
            if R not in zcols_cache:
                zcols_cache[R] = [_rep_bits(pat[j], B, R) for j in range(M)]
            zcols = zcols_cache[R]
            idx = list(range(i0, i0 + R))

            def column(bits):
                return int.from_bytes(b"".join(ones_blk if bt else zero_blk for bt in bits), "little")

            colmap = {}
            for bi, wire in enumerate(x):
                colmap[wire] = column([(i >> bi) & 1 for i in idx])
            for j, wire in enumerate(z_wires):
                colmap[wire] = zcols[j]
            got = _eval_cone(c, colmap, all_out, mask)
            # expected outputs, from the integers
            exp_v = []
            for t, d in enumerate(per):
                m, D = d["m"], d["D"]
                rows = []
                for i in idx:
                    vt, sel = i, None
                    for s_ in range(len(parts)):
                        if sel is None and (s_ == len(parts) - 1 or vt < parts[s_][1] * sizes[s_]):
                            sel = s_
                        if s_ == t:
                            break
                        vt = (vt - parts[s_][1] * sizes[s_]) % (1 << l)
                    rank = (vt % sizes[t]) >> b if sel == t else 0     # dummy routing: rank 0 unless selected
                    rows.append(subsets[(m, D)][rank])
                exp_v.append([column([1 if p_ in S else 0 for S in rows]) for p_ in range(m)])
            pos, zoff = 0, 0
            for t, d in enumerate(per):
                m = d["m"]
                for p_ in range(m):
                    ev = exp_v[t][p_]
                    assert got[pos + p_] == ev, ("composite v", parts, w, t, p_, i0)
                    assert got[pos + m + p_] == ev ^ zcols[zoff + p_], ("composite q2", parts, w, t, p_, i0)
                pos += 2 * m
                zoff += m
            inputs_checked += R * B
            checks += R * B * len(all_out)
        seen, stack = set(), [o for o in outs if o >= 0]
        while stack:
            u = stack.pop()
            if u in seen:
                continue
            seen.add(u)
            nd = c.nodes[u]
            if nd[0] == "g":
                stack += [y for y in nd[2:] if y >= 0]
            elif nd[0] == "not" and nd[1] >= 0:
                stack.append(nd[1])
        assert comp_query_gates(parts, w) == sum(1 for u in seen if u >= ref_nodes and c.nodes[u][0] != "in")
    return inputs_checked, checks


def composite_wire_test(parts=None, w=W, max_rounds=60, _detail=None):
    """Rules section 5 kind 3, 'equals another existing wire': for the composed query circuit of the headline, find
    for EVERY counted gate g and EVERY other wire h of the circuit (index and coin inputs, every reference D/E wire,
    every gate of every module, the constants) a valid execution on which g differs from h and one on which g
    differs from NOT h. Executions are chosen deterministically: uniform indices, and for every module k, step p and
    state t, indices whose local rank reaches state t entering step p with residual x at the boundaries
    {0, C(p,t)-1, C(p,t), C(p+1,t)-1} or random structured values, each also shifted by n_k (which keeps module k's
    rank and moves the others). Wires are grouped by their value vectors (up to complement); every group that still
    holds a counted gate and another wire gets more executions targeted at the steps where its gates were built,
    until no such group is left. Returns (counted gates, executions used, groups left); groups left must be 0."""
    parts = parts or COMPOSITIONS[0]
    rnd = _det_rng(4242)
    c, x, ref_nodes, outs, per = build_composite_query(parts, w)
    sizes = [w * comb(d["m"], d["D"]) for d in per]
    offs = [0]
    for d, s_ in zip(per, sizes):
        offs.append(offs[-1] + d["a"] * s_)
    n0 = offs[-1]
    seen, stack = set(), [o for o in outs if o >= 0]
    while stack:
        u = stack.pop()
        if u in seen:
            continue
        seen.add(u)
        nd = c.nodes[u]
        if nd[0] == "g":
            stack += [y for y in nd[2:] if y >= 0]
        elif nd[0] == "not" and nd[1] >= 0:
            stack.append(nd[1])
    counted = sorted(u for u in seen if u >= ref_nodes and c.nodes[u][0] != "in")
    step_of = {}
    for k, d in enumerate(per):
        marks = d["steps"] + [(None, None, d["end"])]
        for (p, t_, a_), (_, _, b_) in zip(marks, marks[1:]):
            for u in range(a_, b_):
                step_of[u] = (k, p, t_)

    def rint(n):
        return (rnd() * (1 << 53) + rnd()) % n if n > 0 else 0

    def pattern(bits):
        v, pos = 0, 0
        while pos < bits:
            ln = 1 + rint(max(1, bits // 3))
            if rnd() & 1:
                v |= ((1 << min(ln, bits - pos)) - 1) << pos
            pos += ln
        return v

    def unrank_colex(r, p, t):
        out = []
        while t > 0:
            while comb(p, t) > r:
                p -= 1
            out.append(p)
            r -= comb(p, t)
            t -= 1
        return out

    def index_for(k, p, t, xres):
        m, D = per[k]["m"], per[k]["D"]
        if D - t > m - p - 1 or t > p + 1 or t < 0:
            return []
        pool = list(range(p + 1, m))
        upper = []
        for _ in range(D - t):
            upper.append(pool.pop(rint(len(pool))))
        S = set(upper) | set(unrank_colex(xres, p, t) if t > 0 else [])
        rank = sum(comb(q, j + 1) for j, q in enumerate(sorted(S)))
        base = offs[k] + rint(per[k]["a"]) * sizes[k] + rank * w + rint(w)
        res = [base]
        if base + sizes[k] < n0:
            res.append(base + sizes[k])
        elif base - sizes[k] >= 0 and k > 0:
            res.append(base - sizes[k])
        return res

    def targeted(k, p, t, how_many, lowbits=False):
        out = []
        lo, hi = comb(p, t), comb(p + 1, t)
        if hi <= 0:
            return out
        xs = [0, hi - 1] + ([lo - 1, lo] if 0 < lo < hi else [])
        if lowbits and hi > lo:
            # residuals in the take region whose bits below j+1 are 10...0 or 01...1, for every j: they separate
            # the carries into consecutive bits of the subtraction of C(p, t)
            for j in range((hi - 1).bit_length()):
                y = lo + rint(hi - lo)
                top = y & ~((1 << (j + 1)) - 1)
                for xv in (top | (1 << j), top | ((1 << j) - 1)):
                    if lo <= xv < hi:
                        xs.append(xv)
        for _ in range(how_many):
            r_ = rnd() % 3
            if r_ == 0 and hi > lo:
                xs.append(lo + pattern((hi - lo).bit_length()) % (hi - lo))
            elif r_ == 1 and hi > lo:
                b_ = lo + rint(hi - lo)
                L = 1 + rint(max(1, (hi - 1).bit_length()))
                xv = (b_ & ~((1 << L) - 1)) | pattern(L)
                xs.append(xv if 0 <= xv < hi else b_)
            else:
                xs.append(pattern(hi.bit_length()) % hi)
        for xv in xs:
            out += index_for(k, p, t, xv)
        return out

    samples = [rint(n0) for _ in range(2048)]
    for k, d in enumerate(per):
        for p in range(d["m"]):
            for t in range(0, d["D"] + 1):
                samples += targeted(k, p, t, 1)
    sig, pol = {}, {}
    xi = {wire: b for b, wire in enumerate(x)}

    def absorb(batch, CH=2048):
        for c0 in range(0, len(batch), CH):
            chunk = batch[c0:c0 + CH]
            cols = []
            for wire in c.inputs:
                if wire in xi:
                    b = xi[wire]
                    cols.append(sum(((i >> b) & 1) << j for j, i in enumerate(chunk)))
                else:
                    cols.append(sum((rnd() & 1) << j for j in range(len(chunk))))
            NS = len(chunk)
            mask = (1 << NS) - 1
            val = {ZERO: 0, ONE: mask}
            for wire, col in zip(c.inputs, cols):
                val[wire] = col
            for i, nd in enumerate(c.nodes):
                if nd[0] == "g":
                    val[i] = _slice(nd[1], val[nd[2]], val[nd[3]], mask)
                elif nd[0] == "not":
                    val[i] = ~val[nd[1]] & mask
            for i in range(len(c.nodes)):
                v = val[i]
                if i not in pol:
                    pol[i] = v & 1
                if pol[i]:
                    v = ~v & mask
                sig[i] = hash((sig.get(i, 0), v))
            sig["K"] = hash((sig.get("K", 0), 0))
            del val

    used = 0
    pending = samples
    counted_set = set(counted)
    groups_left = None
    for rnd_i in range(max_rounds):
        absorb(pending)
        used += len(pending)
        groups = {}
        for i in range(len(c.nodes)):
            if c.nodes[i][0] == "in" or i < ref_nodes or i in counted_set:
                groups.setdefault(sig[i], []).append(i)
        groups.setdefault(sig["K"], []).append("K")
        bad = [g for g in groups.values() if len(g) > 1 and any(u in counted_set for u in g if u != "K")]
        groups_left = len(bad)
        if not bad:
            break
        pending, want = [], set()
        for g in bad:
            for u in g:
                if u in step_of:
                    k, p, t_ = step_of[u]
                    ts = range(0, per[k]["D"] + 1) if t_ is None else (t_ - 1, t_, t_ + 1)
                    for t in ts:
                        if 0 <= t <= per[k]["D"]:
                            want.add((k, p, t))
                else:
                    pending += [rint(n0) for _ in range(4)]
        for k, p, t in sorted(want):
            pending += targeted(k, p, t, 2, lowbits=rnd_i >= 1)
    if _detail is not None:
        _detail.extend([[(u, c.nodes[u][:2] if u != 'K' else 'K', step_of.get(u)) for u in g] for g in bad])
    return len(counted), used, groups_left


def mask_odc_test(parts=None, w=W, per_part=6144, chunk=2048, _detail=None):
    """Output-level check (rules section 5 kind 3) of the dummy-routing masking gates of build_composite_query: for
    every masking gate g (masked rank bit j of part t) and every other wire h of the composed query circuit, in both
    polarities, find a valid execution on which connecting g's consumers to h changes a query output:
      (A) h = 1 on an execution where part t is not selected: there g = 0 and the rank is 0, so the rank becomes 2^j,
          a valid rank (2^j < C(m_t, D_t)), and part t's outputs v_t, q2_t change (colex unranking is injective);
      (B) on an execution where part t is selected, g = 1 and h = 0 (the rank decreases, still valid), or g = 0,
          h = 1 and rank + 2^j < C(m_t, D_t) (the rank stays valid).
    Executions: uniform indices plus, per part, uniform indices in the part and indices in the part whose rank has
    bit j equal to 0 with rank + 2^j valid, for every masked bit j. Returns (masking gates, pairs, pairs left)."""
    parts = parts or COMPOSITIONS[0]
    rnd = _det_rng(919)
    c, x, ref_nodes, outs, per = build_composite_query(parts, w)
    b = w.bit_length() - 1
    sizes = [w * comb(d["m"], d["D"]) for d in per]
    offs = [0]
    for d, s_ in zip(per, sizes):
        offs.append(offs[-1] + d["a"] * s_)
    n0 = offs[-1]

    def rint(n):
        return ((rnd() << 53) + rnd()) % n

    masks = []                                           # (part, bit j, gate)
    for t, d in enumerate(per):
        for j, (rw, mw) in enumerate(zip(d["rank_raw"], d["rank"])):
            if mw != rw:
                masks.append((t, j, mw))
    samples = [rint(n0) for _ in range(per_part)]
    for t, d in enumerate(per):
        C_ = comb(d["m"], d["D"])
        samples += [offs[t] + rint(offs[t + 1] - offs[t]) for _ in range(per_part)]
        for (t2, j, _) in masks:
            if t2 != t:
                continue
            for _ in range(16):
                rk = rint(C_)
                rk &= ~(1 << j)
                if rk + (1 << j) < C_:
                    samples.append(offs[t] + rint(d["a"]) * sizes[t] + (rk << b) + rint(w))
    wires = list(range(len(c.nodes)))
    nparts = len(per)
    mask_ids = {g for (_, _, g) in masks}
    # case (A) state per part: wire h is "open" for polarity pol while (h XOR pol) has been 0 on every sampled
    # execution where the part is not selected; the constant ZERO (and ONE = NOT ZERO) is open forever.
    openA = [set(h * 2 + pol for h in wires for pol in (0, 1)) for _ in range(nparts)]
    left = [None] * len(masks)                           # per mask: open (h, pol) codes not yet witnessed by (A)/(B)
    const_ok = [[False, False] for _ in masks]           # per mask: constant 0 witnessed, constant 1 witnessed
    total = len(masks) * (2 * (len(wires) - 1) + 2)      # every other wire and its complement, plus 0 and 1
    xi = {wire: bb for bb, wire in enumerate(x)}
    for c0 in range(0, len(samples), chunk):
        idx = samples[c0:c0 + chunk]
        NS = len(idx)
        mask = (1 << NS) - 1
        val = {ZERO: 0, ONE: mask}
        for wire in c.inputs:
            if wire in xi:
                bb = xi[wire]
                val[wire] = sum(((i >> bb) & 1) << k for k, i in enumerate(idx))
            else:
                val[wire] = sum((rnd() & 1) << k for k in range(NS))
        for u, nd in enumerate(c.nodes):
            if nd[0] == "g":
                val[u] = _slice(nd[1], val[nd[2]], val[nd[3]], mask)
            elif nd[0] == "not":
                val[u] = ~val[nd[1]] & mask
        part_of = []
        for i in idx:
            t = 0
            while t < nparts - 1 and i >= offs[t + 1]:
                t += 1
            part_of.append(t)
        selm = [sum(1 << k for k, tt in enumerate(part_of) if tt == t) for t in range(nparts)]
        ranks = [((i - offs[part_of[k]]) % sizes[part_of[k]]) >> b for k, i in enumerate(idx)]
        for t in range(nparts):
            N_ = ~selm[t] & mask
            if not N_:
                continue
            gone = [code for code in openA[t] if (val[code >> 1] ^ (mask if code & 1 else 0)) & N_]
            openA[t].difference_update(gone)
        for k, (t, j, g) in enumerate(masks):
            C_ = comb(per[t]["m"], per[t]["D"])
            S_ = selm[t]
            G = val[g]
            A1 = S_ & G
            okB = sum(1 << q for q, (tt, rk) in enumerate(zip(part_of, ranks)) if tt == t and rk + (1 << j) < C_)
            B1 = S_ & ~G & okB & mask
            if A1:
                const_ok[k][0] = True
            if ~S_ & mask:
                const_ok[k][1] = True
            cand = openA[t] if left[k] is None else (left[k] & openA[t])
            keep = set()
            for code in cand:
                h = code >> 1
                if h == g:
                    continue
                hv = val[h] ^ (mask if code & 1 else 0)
                if not ((A1 & ~hv) or (B1 & hv)):
                    keep.add(code)
            left[k] = keep
        del val
    # a replacement must not create a cycle: drop descendants h of g (rules section 5: "non-descendant wire")
    def is_descendant(h, g):
        stack, seen = [h], set()
        while stack:
            u = stack.pop()
            if u == g:
                return True
            if u in seen or u < g:
                continue
            seen.add(u)
            nd = c.nodes[u]
            if nd[0] == "g":
                stack += [y for y in nd[2:] if y >= 0]
            elif nd[0] == "not" and nd[1] >= 0:
                stack.append(nd[1])
        return False
    for k, (t, j, g) in enumerate(masks):
        left[k] = set(code for code in left[k] if not is_descendant(code >> 1, g))
    # the constants: 1 is witnessed by (A) on any non-selected execution, 0 by (B) on a selected one with g = 1
    const_left = sum(1 for k in range(len(masks)) if not const_ok[k][0]) + \
        sum(1 for k in range(len(masks)) if not const_ok[k][1])
    if _detail is not None:
        _detail.extend((masks[k], sorted(left[k]), const_ok[k]) for k in range(len(masks)) if left[k] or not all(const_ok[k]))
    return len(masks), total, sum(len(s_) for s_ in left) + const_left


def recon_pair_test(parts=None, w=W, samples=4096):
    """Reconstruction side of the composed client, at the observability level of rules section 5 kind 3. Its existing
    wires are the client state (every module's v_t, the flags f_t and the low index bits) and its own gates; part t's
    reconstruction gates are observable only when part t is selected. For each part t, on `samples` valid executions
    with i uniform in part t's range, checks that every two-element predicate pi_{p,q} = v_p AND v_q of part t differs
    from, and from the complement of, every state wire, both constants and every other two-element predicate of
    every part (the other parts' states are the constant v(0) there, by dummy routing). Returns (predicates checked,
    groups left)."""
    parts = parts or COMPOSITIONS[0]
    rnd = _det_rng(777)
    c, x, ref_nodes, outs, per = build_composite_query(parts, w)
    sizes = [w * comb(d["m"], d["D"]) for d in per]
    offs = [0]
    for d, s_ in zip(per, sizes):
        offs.append(offs[-1] + d["a"] * s_)
    flags = [d["flag"] for d in per[:-1]]
    vwires = [vj for d in per for vj in d["v"]]
    n_pred, n_bad = 0, 0
    for t0, d0 in enumerate(per):
        idx = [offs[t0] + ((rnd() << 53) + rnd()) % (offs[t0 + 1] - offs[t0]) for _ in range(samples)]
        cols = []
        for wire in c.inputs:
            if wire in x:
                b = x.index(wire)
                cols.append(sum(((i >> b) & 1) << j for j, i in enumerate(idx)))
            else:
                cols.append(sum((rnd() & 1) << j for j in range(samples)))
        vals, mask = evaluate_sliced(c, cols, vwires + flags)
        norm = lambda v: v if not (v & 1) else ~v & mask
        groups = {}
        for k in range((w - 1).bit_length()):
            groups.setdefault(norm(sum(((i >> k) & 1) << j for j, i in enumerate(idx))), []).append(("c", k))
        for s_, fv in enumerate(vals[len(vwires):]):
            groups.setdefault(norm(fv), []).append(("f", s_))
        groups.setdefault(0, []).append(("K",))
        pos = 0
        for t, d in enumerate(per):
            vv = vals[pos:pos + d["m"]]
            pos += d["m"]
            for p_ in range(d["m"]):
                groups.setdefault(norm(vv[p_]), []).append(("v", t, p_))
            for p_ in range(d["m"]):
                for q_ in range(p_ + 1, d["m"]):
                    groups.setdefault(norm(vv[p_] & vv[q_]), []).append(("pi", t, p_, q_))
                    if t == t0:
                        n_pred += 1
        n_bad += sum(1 for g in groups.values() if len(g) > 1 and any(e[0] == "pi" and e[1] == t0 for e in g))
    return n_pred, n_bad


COMPOSITIONS = [[((71, 23), 1), ((68, 21), 1), ((67, 21), 1), ((66, 21), 1)]]


def native_points(grid_sizes=None, cap=None, w=W):
    return [point(m, D, w) for m, D in PARAMS] + [comp_point(parts, w) for parts in COMPOSITIONS]
# --- Yukon llm-verifier Docker initial_runs entrypoint (stdin JSON -> stdout JSON) ---
def _yukon_entrypoint():
    import json as _json, sys as _sys
    raw = _sys.stdin.read().strip()
    if not raw:
        for p in native_points():
            s = p["servers"][0]
            Wv = W * s["R"] + s["GA"]
            print(p["params"], "n0=%.3g" % p["n0"], "W=%.4g" % Wv, "S=%.4g" % s["S"],
                  "C=%.4g" % (s["Cq"] + s["Ca"]), "L=%.4g" % (p["GQ"] + p["GR"]),
                  "P=%.4g" % (s["S"] + s["GP"]))
        return
    req = _json.loads(raw)
    mode = req.get("mode")
    if mode == "small_case_test":
        checked = small_case_test()
        pre_checked = preprocess_test()
        rec_checked, rec_witnessed = reconstruct_test()
        out = {"mode": "small_case_test", "passed": True, "checked": checked,
               "preprocess_checked": pre_checked, "reconstruct_vectors": rec_checked,
               "reconstruct_replacements_witnessed": rec_witnessed,
               "composition_indices_checked": composition_test(),
               }
        cq_inputs, cq_checks = composite_query_test()
        out["composite_query_inputs"] = cq_inputs
        out["composite_query_checks"] = cq_checks
        bcr = globals().get("branch_coverage_report")
        if callable(bcr):
            rows = bcr()
            out["branches_covered"] = all(r["exhaustive_firings"] > 0 for r in rows if r["params_firings"] > 0)
            out["branch_coverage"] = rows
        print(_json.dumps(out))
    elif mode == "wire_test":
        gates, used, left = composite_wire_test()
        preds, pleft = recon_pair_test()
        print(_json.dumps({"mode": "wire_test", "passed": left == 0 and pleft == 0,
                           "composite_query_gates": gates, "witness_executions": used, "groups_left": left,
                           "recon_pair_predicates": preds, "recon_groups_left": pleft}))
    elif mode == "mask_test":
        nm, pairs, mleft = mask_odc_test()
        print(_json.dumps({"mode": "mask_test", "passed": mleft == 0, "masking_gates": nm,
                           "gate_wire_polarity_pairs": pairs, "pairs_left": mleft}))
    elif mode == "size":
        k = int(req["k"])
        pts = [point(m, D) for m, D in PARAMS]
        out = []
        for p in pts:
            s1, s2 = p["servers"][0], p["servers"][1]
            out.append({
                "id": f"m{p['params']['m']}D{p['params']['D']}",
                "n0": str(p["n0"]),
                "s1": [str(s1[f]) for f in ("S", "R", "B", "U", "GA", "GP", "Cq", "Ca")],
                "s2": [str(s2[f]) for f in ("S", "R", "B", "U", "GA", "GP", "Cq", "Ca")],
                "gq": str(p["GQ"]), "gr": str(p["GR"]),
                "kc": "p" if p["kc"] == "perfect" else str(p["kc"]),
                "kp": "p" if p["kp"] == "perfect" else str(p["kp"]),
            })
        for parts in COMPOSITIONS:
            p = comp_point(parts)
            s1, s2 = p["servers"][0], p["servers"][1]
            out.append({
                "id": comp_id(parts),
                "n0": str(p["n0"]),
                "s1": [str(s1[f]) for f in ("S", "R", "B", "U", "GA", "GP", "Cq", "Ca")],
                "s2": [str(s2[f]) for f in ("S", "R", "B", "U", "GA", "GP", "Cq", "Ca")],
                "gq": str(p["GQ"]), "gr": str(p["GR"]), "kc": "p", "kp": "p",
            })
        noms = [{"n": str(10 ** k), "X": "m%dD%d" % X, "a": str(a), "Y": "m%dD%d" % Y, "b": str(b)}
                for X, a, Y, b in NOMINATIONS.get(k, [])]
        print(_json.dumps({"mode": "size", "k": k, "count": len(out), "pts": out, "nominations": noms}))
    else:
        raise ValueError(f"unknown mode: {mode}")


if __name__ == "__main__":
    _yukon_entrypoint()
