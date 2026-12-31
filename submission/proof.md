# Finite differences with 4 KiB records: a cheaper client, direct sums, and multi-part compositions

> Written against `rules.md` revision 6.4, sections 2 to 8. The
> scheme is Henzinger–Ragavan's two-server finite-difference construction with odd degree, one 4 KiB record per
> evaluation point. Every cost below is exact for the circuits described. `costs.py` evaluates the cost theorem
> (§5) and lists the 39 instances of Theorem I, one composed native point of Theorem II (§8) and the 4 nominated
> direct sums at `n = 10^23` (§6).
>
> **Changes against the challenge's starter (same scheme).** (1) The client XORs the two
> servers' blocks for each ball set `E` *before* masking with the shared predicate `π_E` (§4.4), so
> `G_R = Σ_{s=2..r} C(m, s) + w·(3·V(m, r) − 2) + 3·(w − 1)` instead of `w·(4·V(m, r) − 3) + …`: about 25% fewer
> client gates at every point. (2) Seven more instances are listed and four heterogeneous direct sums (rules §5.3)
> are nominated at `10^23`; the best one, `4 × (67, 21) ⊕ 1 × (71, 23)`, has 18.4% less `W` and `C` than the best
> copies-only candidate within the storage cap. (3) `costs.py` adds mechanical tests of the preprocessing count
> `Z(m, D)` and of the reconstruction circuit (correctness on valid executions, exact count, single-gate
> irredundancy witnesses), §4.5. (4) **New in this submission (§8):** Theorem II composes Theorem I instances into
> one native point, with the board's own direct-sum routing chained over `p` parts and dummy rank `0` for the parts
> not holding `i`; it is claimed for the listed four-part composition `(71,23) ⊕ (68,21) ⊕ (67,21) ⊕ (66,21)` (one
> copy each), the new headline. It is lower than the best two-part direct sum (the previous headline) on all five
> costs, and lower by 6.78% on `W`, `C` and `L`. The composed query is built as one circuit with the reference chain
> (no module repeats another module's gate: my rejected 6dc161ec); dummy routing makes every other part's client
> state constant whenever a part's reconstruction is observable, so no reconstruction gate can be replaced by
> another part's (my rejected cd2aedfb); witness tests certify the query gates and the masking gates. (5) **Also new (§4.3):** two rules of the query circuit, Rule 5′ and Rule 6, remove
> gates that evaluate identically to an existing wire (an exhaustive scan finds such gates in the starter's query
> circuit at, e.g., `(7, 3)`, `(11, 5)`, `(21, 9)`); `Q` drops by 0–1 per instance. Sections 0–7 are otherwise my
> earlier submission 6bc67191 (AI-valid), with one instance `(68, 21)` added.

Notation. `w = 32768` (one block). `C(a, b)` is a binomial coefficient, zero when `b < 0` or `b > a`.
`V(m, r) = Σ_{s=0..r} C(m, s)`. `[m] = {0, …, m−1}`. For `U ⊆ [m]`, `1_U ∈ {0,1}^m` is its indicator vector and
`int(x) = Σ_p x_p 2^p`. All arithmetic on bits is over F₂; ⊕ is XOR.

## 0. The theorem

**Theorem I.** Let `m` and `D` be integers with `D` odd, `3 ≤ D ≤ m/2`, `(m, D) ≠ (6, 3)`, and put `r = (D−1)/2`. There is a
two-server PIR scheme for databases of `n0 = w·C(m, D)` bits, with perfect correctness and perfect one-server
privacy, whose circuits have, for each server `j ∈ {1, 2}`,

| Quantity | Value |
|---|---|
| `S_j` (bits stored) | `w·2^m` |
| `R_j` (read nodes) | `V(m, r)` |
| `B_j` (distinct blocks read) | `V(m, r)` |
| `U_j` (distinct stored bits used) | `w·V(m, r)` |
| `G_A,j` (answer gates) | `m` |
| `G_P,j` (preprocessing gates) | `w·Z(m, D)` |
| `C_q,j`, `C_a,j` (message lengths) | `m`, `w·V(m, r)` |

and, for the client,

    G_Q = Q(m, D),
    G_R = Σ_{s=2..r} C(m, s) + w·(3·V(m, r) − 2) + 3·(w − 1),

where

    Z(m, D) = Σ_{p=0..m−1} Σ_{t=1..min(D, m−p)} C(m−p−1, t−1) · (2^p − V(p, D−t)),

and `Q(m, D)` is the number of gates of the query circuit of §4.3, an integer computed exactly by `costs.py`.
(The single smallest pair `(6, 3)`, `n0 = 20w`, is excluded: there the construction leaves three gates that
evaluate like an existing wire. It stays in the small-case tests, which may lie outside the stated range (rules §8.5)
and check function, not padding: it is the only small case that fires `rule3_only_msb_ge`.)
Hence the scored costs are

    W = w·V(m, r) + m,      S = w·2^m,      C = m + w·V(m, r),
    L = Q(m, D) + Σ_{s=2..r} C(m, s) + w·(3·V(m, r) − 2) + 3·(w − 1),
    P = w·2^m + w·Z(m, D),

with error bounds ε_c = ε_p = 0 (perfect).

## 1. The scheme

**Index.** The index `i ∈ [n0]` arrives as `⌈log₂ n0⌉` binary wires. Its low 15 bits are the copy number
`c = i mod w`, and the remaining bits are the rank `s = ⌊i / w⌋ ∈ [C(m, D)]`. Because `w = 2^15`, both are wiring.
The rank names the `s`-th `D`-subset `S ⊆ [m]` in colex order, that is, the unique `S = {c_1 < … < c_D}` with
`s = Σ_{t=1..D} C(c_t, t)` (the combinatorial number system).

**Polynomials.** Write the database as `w` copies. Copy `c` has one coefficient `a^c_T = x_{w·rank(T) + c}` for
each `D`-subset `T ⊆ [m]`, and defines the homogeneous multilinear polynomial

    f_c(y) = ⊕_{|T| = D} a^c_T · Π_{p ∈ T} y_p,    y ∈ {0,1}^m.

**Stored structure (both servers identical).** For every `y ∈ {0,1}^m`, block number `int(y)` holds the `w` bits
`f_0(y), …, f_{w−1}(y)`, bit `c` of the block being `f_c(y)`. So `S_j = w·2^m`, and every block is one record.

**Query.** The client computes the membership vector `v = 1_S` from `s`, draws `z` uniformly from `{0,1}^m`
(m fair coins), and sends `q_1 = z` to server 1 and `q_2 = z ⊕ v` to server 2. It keeps `v` and `c`.

**Answer.** Server `j` receives `q_j`. For each set `E ⊆ [m]` with `|E| ≤ r`, in a fixed public order (by size,
then lexicographically), it reads block `int(q_j ⊕ 1_E)` and sends it. The answer is these `V(m, r)` blocks in
order, `w·V(m, r)` bits.

**Reconstruction.** For every listed `E`, the client forms the predicate `π_E = [E ⊆ S]`. It XORs, bitwise over the
`w` positions, all blocks (from both servers) whose `E` has `π_E = 1`, and outputs bit `c` of the result.

## 2. Correctness

Fix the database, the index (so `c` and `S`, `|S| = D`) and `z`.

**Lemma 1.** `⊕_{U ⊆ S} f_c(z ⊕ 1_U) = a^c_S`.

*Proof.* By linearity it suffices to treat one monomial `g(y) = Π_{p ∈ T} y_p` with `|T| = D`. If some
`p ∈ S \ T`, pair each `U ⊆ S` with `U △ {p}`: `g` does not depend on coordinate `p`, so the two terms are equal
and cancel. Otherwise `S ⊆ T`, and as `|S| = |T|`, `T = S`. Then the sum factors as
`Π_{p ∈ S} ((z_p ⊕ 0) ⊕ (z_p ⊕ 1)) = 1`. ∎

**Lemma 2.** The blocks the client XORs are exactly `f(z ⊕ 1_U)` for each `U ⊆ S`, each once.

*Proof.* From server 1, the block for `E` is `f(z ⊕ 1_E)`; with `E ⊆ S` this covers every `U ⊆ S` with
`|U| ≤ r`. From server 2, the block for `E` is `f(z ⊕ 1_S ⊕ 1_E)`; with `E ⊆ S` this is `f(z ⊕ 1_{S \ E})` and
covers every `U = S \ E` with `|U| = D − |E| ≥ D − r = r + 1`. Since `D = 2r + 1`, every `U ⊆ S` has exactly one
of `|U| ≤ r` and `|U| ≥ r + 1`. Different `E` on the same server give different `U`. ∎

Bit `c` of the XOR is therefore `a^c_S = x_i`, for every database, index and coin string: correctness is perfect.

## 3. Privacy

Server `j`'s view is its structure `DS_j`, which is a fixed function of the database, and the query `q_j`. The
blocks it reads and the answer it sends are deterministic functions of these two, and servers use no coins.
`q_1 = z` is uniform on `{0,1}^m`, and for every fixed `v`, `q_2 = z ⊕ v` is uniform too. So for every database
and every two indices, each server's complete view has exactly the same distribution: privacy is perfect.

## 4. Circuits and exact gate counts

A gate is any function of at most two input bits (cost 1); wires, fan-out and constants are free (rules §3).
Every circuit below folds constants, removes unreachable gates, and uses one uniform structural construction across all `(m, D)` (no size-capped pruning). Section 4.3 states plainly which `(m, D)` have been exhaustively verified to contain zero single-gate restricted-ODC removable gates (`{0, 1, a, ¬a, b, ¬b}` and absorbable `NOT`s) and which larger instances are covered by construction plus witness-targeted sampling.

### 4.1 Preprocessing: `G_P,j = w·Z(m, D)`

Per copy, start from `F(y) = a_y` when `|y| = D` (an input wire) and `F(y) = 0` otherwise (a constant). For
`p = 0, …, m−1` in turn, and every `y` with `y_p = 1`, replace `F(y)` by `F(y) ⊕ F(y ⊕ e_p)`. This is the subset
zeta transform; at the end `F(y) = ⊕_{T ⊆ y, |T| = D} a_T = f(y)`.

A step charges a gate exactly when both inputs are non-constant; otherwise the XOR is a wire or a constant.
Before step `p`, `F(y)` is the XOR of `a_T` over the `D`-sets `T` that agree with `y` on coordinates `p, …, m−1` and
lie inside `y` below `p`. So `F(y)` is non-constant iff, with `t = |y ∩ {p, …, m−1}|` and `a = |y ∩ {0, …, p−1}|`,
`t ≤ D` and `a ≥ D − t`. Step `p` combines `y` (with `y_p = 1`, upper weight `t ≥ 1`) and `y ⊕ e_p` (upper weight
`t − 1`, same lower part). Both are non-constant iff `t ≤ D` and `a ≥ D − t + 1`. Counting the upper part
(`y_p = 1` and `t − 1` more of the `m − p − 1` coordinates above `p`) and the lower parts of weight at least
`D − t + 1` gives `Z(m, D)` charged gates per copy. Their input pairs are distinct, so no two gates merge. The
`w` copies are independent, giving `w·Z(m, D)`. Every output is written to the structure (`S_j` bits), and every
block can be read (any `y` is a possible `q_j ⊕ 1_E`), so no stored bit is padding.

### 4.2 Answer: `G_A,j = m`, `R_j = B_j = V(m, r)`, `U_j = w·V(m, r)`

The read for `E` uses the address `int(q_j ⊕ 1_E)`, whose bits are `q_{j,p}` for `p ∉ E` and `¬q_{j,p}` for
`p ∈ E`, with constant base 0. The circuit computes `¬q_{j,p}` once for each `p` and reuses it, so it uses `m` NOT
gates; every coordinate lies in some `E` because `r ≥ 1`. There are `V(m, r)` read nodes. Their addresses are
distinct for every `q_j`, giving `B_j = V(m, r)`. Every bit of every block read is an answer output, giving
`U_j = w·V(m, r)`. The answer is the concatenation of the read outputs, which is wiring.

### 4.3 Query: `G_Q = Q(m, D)`

The circuit takes the rank `s` (`b = ⌈log₂ C(m, D)⌉` wires) and outputs `v = 1_S` and `q_2 = z ⊕ v`.

- **Unranking (uniform structural construction for all `(m, D)`).** Keep physical state flags `τ_1, …, τ_D`
  only for the non-zero remaining counts `t ∈ {1, …, D}` (initially `τ_D = 1`; the absorbing done state `t = 0`
  emits no gate and is tracked only at compile time) and a residual bus `s` on `b = ⌈log₂ C(m, D)⌉` wires.
  All internal wires are tracked as signed literals `(wire, polarity)` so every internal negation is absorbed into
  the 4-bit truth table of its consuming two-input gate (and outputs `v_p` are emitted non-negated, producing zero
  absorbable standalone NOT gates). At compile time the builder maintains, for each reachable *true* remaining
  count `t* ∈ {0, 1, …, D}`:
  - a union `I_{t*}` of closed integer intervals (merged via `merge_iv_c`, collapsing to the enclosing hull
    `[(res[0][0], res[-1][1])]` whenever `len(res) > IV_CAP = 8`, i.e., at least nine disjoint merged intervals;
    block splits via `split_blocks_c` over `width`-bit blocks collapse soundly to the enclosing block hull
    `[(k << width, ((ke + 1) << width) - 1)]` whenever the first and last block indices `k = a >> width`,
    `ke = b >> width` satisfy `ke − k > BLOCK_CAP = 4`, i.e., at least six blocks),
  - a set `P_{t*}` of bit indices `j` where a Rule-4b shift `+2^j` may currently be pending, and
  - an optional flag `msb_only[t*] = (w_{t*} − 1, C(p, t*))` recording when `t*` was entered solely via a 1-step
    Rule-4b shift that placed `[r* ≥ C(p, t*)]` directly on wire `s_{w_{t*} − 1}`.

  At each step `p = m − 1` down to `0`, the builder executes the following uniform structural rules:
  - **Per-step bus trim.** Truncate `s` to `b_p = ⌈log₂ max_{t ∈ T} C(p + 1, t)⌉` wires (`0` if the maximum is `1`),
    and replace each `I_{t*}` (`t* ∈ {0} ∪ T`) by `I_{t*} mod 2^{b_p}`.
  - **Per-state comparison and Rule 3 (cap-prefix carry folding).** For each active `t ∈ T` (`t ≥ 1`):
    - If `C(p, t) = 0` (`p < t`), set `ι_t = τ_t`.
    - If `C(p, t) ≥ C(p + 1, t)`, element `p` is never taken at state `t`.
    - Otherwise let `w_t = min(b_p, ⌈log₂ C(p + 1, t)⌉)` and `r_t = ⌈log₂ C(p, t − 1)⌉` (`0` if `C(p, t − 1) ≤ 1`),
      and form the ripple carry chain of `s[:w_t] + (2^{w_t + 1} − C(p, t))`: `c_0 = 0`, `c_{j+1} = s_j ∨ c_j` if
      `k_j = 1` else `s_j ∧ c_j`, where `k_j` is bit `j` of `2^{w_t + 1} − C(p, t)`.
      - *Rule 3 (cap-prefix carry folding):* For `j ≥ r_t`, `c_{j+1}` feeds only `c_{w_t}`. If
        `msb_only[t] = (w_t − 1, C(p, t))`, omit all carry gates for `j ≥ r_t` and set `c_{w_t} = s_{w_t − 1}`.
        Otherwise, whenever `j ≥ r_t`, `P_t = ∅` (no pending Rule-4b shift), `k_j = 1`, bit `j` of `C(p, t)` is `0`,
        and `(C(p, t) & ¬(2^{j+1} − 1)) | 2^j ≥ C(p + 1, t)`, omit the OR gate (`c_{j+1} = c_j`) and set bit `j` in
        `M_skip`.
  - **Rule 5 (sound guard omission and `p ≤ 4` stay folding).**
    - *State-guard omission:* Set `ι_t = c_{w_t}` (omitting `τ_t`) iff for every other reachable true state
      `t' ∈ dom(I) \ {t}` (explicitly including `t' = 0` whenever `0 ∈ dom(I)`), either:
      (a) `max_{x ∈ I_{t'} mod 2^{w_t}} (x & ¬M_skip) < C(p, t)` (or `max(I_{t'} mod 2^{w_t}) < 2^{w_t − 1}` when
          `msb_only[t]` holds), or
      (b) `t = 1`, `t' ≥ 1`, and either `C(p, t') = 0` or (`C(p, t') ≤ C(p, 1)` and `w_{t'} ≥ w_1`).
      Otherwise set `ι_t = τ_t ∧ c_{w_t}`.
    - *Membership and state update:* Set `v_p = ∨_{t ∈ T} ι_t`. Update each `t ∈ {1, …, D}` reachable at `p − 1` by
      `τ'_t = stay_t ∨ ι_{t+1}` where normally `stay_t = τ_t ∧ ¬ι_t` (no `τ_0` wire is built). When `t = 1`,
      `0 ∉ dom(I)`, and `p ≤ 4` (which, since `D ≥ 3` is odd and `m ≥ 2D ⇒ m − D ≥ D`, holds iff
      `(m, D) ∈ {(6, 3), (7, 3)}` at `p = m − D`), set `stay_1 = ¬ι_1` and mark `r5b_fired = True` (omitting `∨ ι_2`
      when `ι_1` was guarded by `τ_1`, and omitting `∨ ι_2` at `p = 1` whenever `r5b_fired = True`).
  - **Rule 5′ (stay as a negated carry; new in this submission).** The carry of a state's comparison is a fixed
    function of the bus value `x` (the current wires `s`): a skipped bit (Rule 3) has `k_j = 1` and leaves `c` unchanged,
    exactly as `s_j = 0` would, so `c_{w_t}(x) = [(x mod 2^{w_t}) & ¬M_skip ≥ K_t]` with
    `K_t = 2^{w_t} − (k mod 2^{w_t})` (`k = 2^{w_t+1} − C(p, t)`), and `c_{w_t}(x) = x_{w_t − 1}` under `msb_only[t]`.
    When `ι_t = τ_t ∧ c_{w_t}` is guarded and, for every other reachable true state `t' ∈ dom(I) \ {t}`, every
    `x ∈ I_{t'} mod 2^{w_t}` gives `c_{w_t}(x) = 1`, set `stay_t = ¬c_{w_t}` (a negated existing wire, no gate)
    instead of the gate `τ_t ∧ ¬ι_t`. The test is exact on the intervals: for `[a, b]`, the minimum of
    `x & ¬M_skip` over `x ∈ [a, b]` is attained at `a` or at one of the round-ups `(a | 2^j) & ¬(2^j − 1) ≤ b`
    with `a_j = 0` (every `x ∈ (a, b]` first exceeds `a` at such a bit and agrees with that round-up above it), and
    under `msb_only[t]` it is `a ≥ 2^{w_t − 1}`. *Soundness:* `τ_t ∧ ¬ι_t = τ_t ∧ ¬c_{w_t}`; when `τ_t = 1` this is
    `¬c_{w_t}`; when `τ_t = 0` the true state `t* ≠ t` lies in `dom(I)` with bus value in `I_{t*}` by (I3), so
    `c_{w_t} = 1` and both sides are `0`. The function on valid executions is unchanged, so (I1)–(I3) and §2 are
    untouched. Without the rule the gate `τ_t ∧ ¬ι_t` evaluates identically to the existing wire `¬c_{w_t}`, which
    rules §5 kind 3 forbids (`(7, 3)` at `p = 5`: `I_2 = [12, 14] ∪ [16, 27]` lies above `C(5, 3) = 10`).
  - **Rule 6 (membership literal equal to a carry; new in this submission).** On valid executions `v_p` is the
    membership bit: in true state `t*` it is `c^{(t*)}_{w}(x)` when `t*` has a comparison, `1` when
    `C(p, t*) = 0` (then `ι_{t*} = τ_{t*}`), and `0` when `t*` has no `ι` (`t* = 0`, or `C(p, t*) ≥ C(p + 1, t*)`).
    If some state `t_a` with a comparison has a carry that reproduces this value at every `x` of every `I_{t*}`
    (`t* ∈ dom(I)`), set `v_p = c^{(t_a)}_{w}` and build no OR gates for `v_p`. The test is an exact digit-by-digit
    search over each interval (from the top bit down, tracking whether the prefix is still equal to the interval's
    ends and, per carry, whether the masked window value is so far equal to, above or below its `K`) for an `x`
    with `c^{(t*)}(x) ≠ c^{(t_a)}(x)` (resp. `c^{(t_a)}(x) = 0`, resp. `= 1`); the rule fires only if no such `x`
    exists. *Soundness:* the OR built otherwise equals the membership bit on every valid execution (§2), and by the
    test so does `c^{(t_a)}_{w}`. Without the rule the OR gate evaluates identically to the existing carry wire
    (`(11, 5)` at `p = 9`: both states share the carry `[x ≥ 126]` and `v_9 = (τ_4 ∨ τ_5) ∧ c = c`).
  - **Rules 1, 2, and 4 (carry-delta residual update).** Truncate `s` to `b_{p−1} = ⌈log₂ max_{t ∈ T'} C(p, t)⌉`.
    - *Rule 1 (skip `t = 1`):* State `t = 1` transitions to `t* = 0`, which never reads `s` again; emit zero
      residual-update gates for `t = 1`.
    - *Rule 2 (no high-bit clearing):* For each `t ≥ 2` with a comparison above, update only bits
      `j < min(b_{p−1}, w_t, r_t)`.
    - *Rule 4 (multi-step carry-delta / MSB observability folding):* Normally bit `j < r_t` updates as
      `s_j ← s_j ⊕ (ι_t ∧ (c_j ⊕ k_j))` (one gate for `ι_t ∧ ¬c_j` when `k_j = 1`). Rule 4b is eligible at
      `(p, t, j)` only when every pending shift `j_1 ∈ P_t` satisfies either `(j_1 ≥ r_t ∧ j < j_1)` (the old shift
      `j_1` is strictly above bit `j` and dropped by the `r_t`-bit window at the end of step `p`) or
      `(j_1 = j ∧ k_j = 1)` (same bit `j` with `flip_j = 0`, which preserves the single `+2^j` shift without
      stacking). When eligible, `c_j ≠ 0`, and `low = C(p, t) mod 2^j > 0`, let
      `s_min = (C(p, t) & ¬(2^j − 1)) + 2^j`. (Note `j < r_t ⇒ 2^j < C(p, t − 1)`, so `s_min < C(p + 1, t)` always;
      and for any `j ≤ r_t − 2`, `s_min + 2^j < C(p, t) + 2^{j+1} ≤ C(p, t) + 2^{r_t − 1} < C(p, t) + C(p, t − 1) =
      C(p + 1, t)`, so ONLY `j = r_t − 1` can ever satisfy `s_min + 2^j ≥ C(p + 1, t)` — which together with the
      eligibility guard structurally enforces `|P_t| ≤ 1` for all `(m, D)`.) When `s_min + 2^j ≥ C(p + 1, t)`,
      `c_j = 0` occurs on `[C(p, t), C(p + 1, t))` only on the single block `[s_min, min(C(p + 1, t) − 1, s_min + low − 1)]`,
      whose true residual `y = s − C(p, t)` lies in `[y_min, y_max]` with `y_min = s_min − C(p, t)` and
      `y_max = min(C(p + 1, t) − 1, s_min + low − 1) − C(p, t)`. Require `y_max < 2^j` and test the forced-take chain
      `(p − k, t − k)` for `k = 1, 2, …` (updating `y_min ← y_min − C(p − k, t − k)`, `y_max ← y_max − C(p − k, t − k)`
      after each step): if at every step `y_min ≥ C(p − k, t − k)` and `y_max < 2^j` until `t − k = 1` or
      `⌈log₂ C(p − k, t − k − 1)⌉ ≤ j` (bit `j` dropped), replace `ι_t ∧ (c_j ⊕ k_j)` with `ι_t` when `k_j = 0`
      (`s_j ← s_j ⊕ ι_t`, 1 gate) and with `0` when `k_j = 1` (0 gates).
- **Whole-range simulation invariant and proof of correctness for all odd `D` (`3 ≤ D ≤ m/2`; the function is
  correct at `(6, 3)` too, which is excluded from Theorem I only for its kind-3 gates).**
  For any valid input rank `s_0 ∈ [0, C(m, D))`, let `S ⊆ [m]` be the `s_0`-th `D`-subset in colex order, and at the
  start of step `p` let `(t*, r*)` be the *exact mathematical greedy state*: `t* = |S ∩ {0, …, p}| ∈ {0, …, D}` and
  `r* = Σ_{u=1..t*} C(c_u, u) ∈ [0, C(p + 1, t*))`. Let `s_bus = int(s[:b_p])` be the integer on the physical bus.
  We prove by downward induction on `p = m − 1, …, 0` that every valid input satisfies:
  - **(I1 — State flags):** For every `t ∈ T` with `t ≥ 2`, `τ_t = [t* = t]`. For `1 ∈ T`: if `r5b_fired = False`
    (which holds at every step for all `(m, D) ∉ {(6, 3), (7, 3)}`, and for `p ≥ m − D` on `(6, 3)` and `(7, 3)`),
    `τ_1 = [t* = 1]`; if `r5b_fired = True` (which occurs only for `(m, D) ∈ {(6, 3), (7, 3)}` at steps `p < m − D`,
    i.e., `p ≤ 3`), `τ_1 = 1` when `t* = 1`, `τ_1 = 0` when `t* = 0`, and when `t* ≥ 2`, `τ_1 ∈ {0, 1}` with
    `τ_1 = 1` guaranteed whenever `r* < p`.
  - **(I2 — Residual and pending shift):** If `t* ≥ 1`, then `s_bus mod 2^{w_{t*}} = r* + δ`, where either `δ = 0`,
    or `δ = 2^j` with `j ∈ P_{t*}`, `j < w_{t*}`, and `(p, t*, r*, j)` satisfies the forced-take chain contract
    (`C(p − k, t* − k) ≤ r*_k < 2^j` until `t* − k = 1` or `r_{t* − k} ≤ j`). Moreover, if
    `msb_only[t*] = (w_{t*} − 1, C(p, t*))`, then `s_{w_{t*} − 1} = [r* ≥ C(p, t*)]`.
  - **(I3 — Sound true-state bus inclusion):** `t* ∈ dom(I)` and `s_bus ∈ I_{t*}` (indexed by the *true* state `t*`,
    never by a spurious flag).

  *Proof of induction.*
  - *Base (`p = m − 1`):* `t* = D`, `r* = s_0 ∈ [0, C(m, D))`, `τ_D = 1`, `s_bus = s_0 ∈ I_D = {[0, C(m, D) − 1]}`,
    `δ = 0`, `P_D = ∅`, `r5b_fired = False`. Thus (I1)–(I3) hold.
  - *Step `p` comparisons:* If `t* ≥ 1`, `c_{w_{t*}} = [r* ≥ C(p, t*)]`: when `msb_only[t*]` holds this is (I2);
    when `δ = 0`, `r* < C(p + 1, t*)` so every Rule-3 skipped bit `j ≥ r_{t*}` has `r*_j = 0` on the boundary prefix
    above `j`, leaving `c_{w_{t*}}` exact; when `δ = 2^j` (`P_{t*} ≠ ∅`), Rule 3 is disabled (`M_skip = 0`) and (I2)
    guarantees `C(p, t*) ≤ r* < 2^j`, so `s_lo = r* + 2^j ≥ r* ≥ C(p, t*)` (giving `c_{w_{t*}} = 1`) and agrees with
    `r*` on all bits `< j` (giving identical carries `c_0, …, c_{j−1}` and identical low-`j` difference bits).
  - *Step `p` guard omission:* For every active `t ≠ t*`, (I3) ensures `s_bus ∈ I_{t*}`. Under clause (a),
    `s_bus mod 2^{w_t} ∈ I_{t*} mod 2^{w_t}` has masked value `< C(p, t)` (or `< 2^{w_t − 1}` under `msb_only[t]`),
    forcing `c_{w_t} = 0` and hence `ι_t = 0 = τ_t ∧ c_{w_t}`. Under clause (b) (`t = 1`, `t* ≥ 1`), whenever
    `c_{w_1} = 1` we have `s_bus mod 2^{w_{t*}} ≥ s_bus mod 2^{w_1} ≥ C(p, 1) ≥ C(p, t*)`, so `ι_{t*} = 1` already
    sets `v_p = 1`; `t = 1` does not modify `s` (Rule 1), no `τ_0` wire exists, and `stay_1 = τ_1 ∧ ¬ι_1` is still
    `0` when `τ_1 = 0` (while if `r5b_fired`, `p ≤ 3` and `C(q, t') ≤ C(q, 1) = q` for every `q ≤ 3, t' ≥ 2`, so any
    `τ_1 = 1` during `t* ≥ 2` can fire `ι_1 = 1` only when `ι_{t*} = 1` already fires). Thus `v_p = [t* ≥ 1 ∧ r* ≥ C(p, t*)] = [p ∈ S]`,
    and for every `t ≥ 2`, `ι_t = [t* = t ∧ r* ≥ C(p, t)]` is exact!
  - *Preservation to `p − 1`:*
    - *(I1):* Exactness of `ι_t` for `t ≥ 2` immediately yields `τ'_t = [t*' = t]` for all `t ≥ 2`. For `t = 1`,
      when `r5b_fired = False` and Rule 5b does not fire, `ι_1` is `1` on `t* = 1` iff `r* ≥ C(p, 1)` and `τ_1 = 0`
      on `t* ≠ 1`, so `τ'_1 = [t*' = 1]`.
      - When Rule 5b fires (`0 ∉ dom(I)`, `p ≤ 4`, i.e., `(m, D) ∈ {(6, 3), (7, 3)}` at `p = m − D`), `stay_1 = ¬ι_1`
        yields `τ'_1 = 1` on `t*' = 1` (`t* = 1, ι_1 = 0` or `t* = 2, ι_2 = 1`), `τ'_1 = 0` on `t*' = 0` (`t* = 1,
        ι_1 = 1, ι_2 = 0`), and on `t*' ≥ 2`: if `ι_1` is guarded (`(7, 3)` at `p = 4`), `t* ≥ 2 ⇒ τ_1 = 0 ⇒ ι_1 = 0
        ⇒ stay_1 = ¬ι_1 = 1` (which also makes `∨ ι_2` redundant since `ι_2 = 1 ⇒ t* = 2 ⇒ stay_1 = 1`); if `ι_1` is
        unguarded (`(6, 3)` at `p = 3`), any `t*' ≥ 2` with `r*' < p − 1 = 2` had either `t* = t*' ≥ 2, r* = r*' < 2 < 3 = C(3, 1)`
        or `t* = 3, r* = r*' + C(3, 3) = r*' + 1 < 3 = C(3, 1)`, so in both cases `s_bus mod 2^{w_1} = r* < 3` (since
        `δ = 0` at `p = 3` on `(6, 3)`), giving `ι_1 = 0` and hence `τ'_1 = stay_1 = 1`.
      - At subsequent steps `p ≤ 3` with `r5b_fired = True` (i.e., `p ∈ {2, 1}` on `(6, 3)` and `p ∈ {3, 2, 1}` on
        `(7, 3)`), whenever `t*' ≥ 2` and `r*' < p − 1`: either `t* = t*' ≥ 2` stayed with `r* = r*' < p − 1 < p`
        (so by the induction hypothesis `τ_1 = 1`, and `s_bus mod 2^{w_1} = r* < p = C(p, 1)` gives `ι_1 = 0`), or
        `t* = t*' + 1 ≥ 3` took `p` (`C(p, t*) = 1` on `p = 3, t* = 3`, the only reachable case) with
        `r* = r*' + 1 < (p − 1) + 1 = p` (so again by the induction hypothesis `τ_1 = 1` and `ι_1 = 0`), yielding
        `τ'_1 = stay_1 = τ_1 ∧ ¬ι_1 = 1`. In particular, at `p = 1`, `t* = 2` implies `r* ∈ [0, C(2, 2)) = {0}`, so
        `r* = 0 < 1 = p` gives `τ_1 = 1` by (I1), and by (I2) the bus LSB satisfies `s_bus[0] = (r* + δ) mod 2 = 0`
        (since `C(1, 2) = 0` and `w_2 = 0`, no shift is active at `p = 1`), giving `ι_1 = τ_1 ∧ s_bus[0] = 0` and
        hence `stay_1 = τ_1 ∧ ¬ι_1 = 1`, making `∨ ι_2` redundant (`stay_1 ∨ ι_2 = stay_1`). (Both `(6, 3)` and `(7, 3)`
        are also verified exhaustively over all ranks and masks, and mechanically for the strengthened (I1), inside
        `costs.small_case_test()`.)
    - *(I2):* Only `ι_{t*}` (when `t* ≥ 2`) can fire among `t ≥ 2`, so `s` is unchanged on `t* ≤ 1` or on non-takes
      (`r* < C(p, t*)`, which by (I2) forces `δ = 0`). When `t* ≥ 2` takes `p`, bits `j < r_{t*}` receive
      `((r* + δ) − C(p, t*)) mod 2^{r_{t*}}` plus `+2^j` if Rule 4b folds bit `j` on `c_j = 0`; any shift bit `≥ r_{t*}`
      is dropped by the `r_{t*}`-bit window, any shift bit `< r_{t*}` is recorded in `P'_{t* − 1}` and continues the
      verified forced-take chain, and if `t*' = t* − 1` is entered exclusively via `j = r_{t*} − 1` with `P_{t*} = ∅`
      and `s_min − C(p, t*) = C(p − 1, t*')`, every `r*' ≥ C(p − 1, t*')` has `s'_{r_{t*} − 1} = 1` and every
      `r*' < C(p − 1, t*')` has `s'_{r_{t*} − 1} = 0`, establishing `msb_only[t*']`.
    - *(I3):* Each true transition into `t*'` is soundly mapped into `I'_{t*'}`: `t* = 0` stays or receives
      `t* = 1` taking `p` (`s_bus mod 2^{w_1} = p`); `t* = t` staying has `δ = 0` and `s_bus mod 2^{w_t} < C(p, t)`;
      `t* = t + 1` taking `p` has `s_bus mod 2^{w_{t+1}} ∈ [C(p, t + 1), C(p + 1, t + 1) − 1]` (or up to
      `2^{w_{t+1}} − 1` when `P_{t+1} ≠ ∅`), subtracts `C(p, t + 1)` mod `2^{r_{t+1}}` while preserving bits `≥ r_{t+1}`,
      and includes `+2^{sj}` for every `sj ∈ P'_{t*'}`. Because `split_blocks_c` (enclosing block hull whenever
      first and last block indices `k, ke` satisfy `ke − k > 4`, i.e., at least six blocks) and `merge_iv_c`
      (enclosing hull whenever `len(res) > 8`, i.e., at least nine disjoint merged intervals) are monotone
      over-approximations and step `p − 1` reduces mod `2^{b_{p−1}}`, `s'_bus ∈ I'_{t*'}` holds universally. ∎
- **Query.** `q_2 = z ⊕ v`, one XOR (or XNOR if a primary output `v_p` is emitted as a negated wire) per coordinate.

The gate builder (`Circuit.gate`) folds constant inputs, single-argument truth tables, equal inputs `f(x, x)`, and
complementary inputs `f(x, ¬x)` / `f(¬x, x)` to the resulting constant, wire, or NOT (cancelling double negations
`¬(¬x) = x`), canonicalizes argument order, and merges identical gates. `Q(m, D)` is the number of gates that feed an
output, and `costs.py` computes it by building this circuit (`build_query`) via one uniform code path at every `(m, D)`.
The construction is deterministic, so `Q` is a fixed integer for each `(m, D)`; it is a procedure-defined count
(rules §3, §8).

**Restricted-ODC verification scope (exhaustive vs. sampled):**
- *Exhaustively verified `0` removable gates (`{0, 1, a, ¬a, b, ¬b}` and absorbable `NOT`s):* all **83** odd-`D`
  parameter pairs with `3 ≤ D ≤ m/2` and `C(m, D) ≤ 50,000` (`D = 3, m = 6..67`; `D = 5, m = 10..24`;
  `D = 7, m = 14..18`; `D = 9, m = 18` — covering all 10 exhaustive small cases and both `10^9` instances `(16, 5)`
  and `(23, 5)`).
- *Re-run on this submission's circuit (Rules 5′ and 6 included), with the challenge's `checkers/odc_scan.py` on every
  valid rank:* the 83 pairs above and `(20, 7)` (`7.75 × 10^4` ranks), `(29, 5)` (`1.19 × 10^5`), `(23, 9)`
  (`8.17 × 10^5`) and `(29, 7)` (`1.56 × 10^6`): `0` removable gates. (6bc67191 also certified `(27, 11)` and
  `(32, 13)` by witnesses on its circuit; those runs are not repeated here.)
- *Exhaustive "equals an existing wire" scan (rules §5 kind 3, beyond single-gate ODC):* for every odd-`D` pair with
  `3 ≤ D ≤ m/2`, `m ≤ 63` and `C(m, D) ≤ 10^6`, the query circuit is evaluated on every valid rank, and every gate is
  compared with every other wire and its complement (113 pairs). Only `(6, 3)` has such a gate (3 classes; it is excluded from
  Theorem I). This scan found the starter-construction patterns removed by Rules 5′ and 6.
- *Covered by uniform structural construction (plus dense witness-targeted sampling on launch headlines):* every
  remaining `(m, D)` with `C(m, D) > 50,000` not in the instances above (including `(33, 9)` at
  `3.86 × 10^7` ranks, `(36, 9)` at `9.41 × 10^7` ranks, and all instances with `C(m, D) > 3.5 × 10^8`). On the
  `10^{16}` and `10^{24}` launch instances — `(40, 17)` (`1,500` sampled gates), `(46, 13)` (`1,500` sampled gates),
  `(65, 29)` (`800` sampled gates), and `(74, 25)` (`800` sampled gates) — dense state-stratified and
  `(p, t, j)`-targeted sampling found `0` candidate removable gates and `0` absorbable NOTs. No all-`(m, D)` analytic
  proof is claimed that rules out an isolated multi-step arithmetic coincidence at arbitrary unverified sizes.

**Exact `Q(m, D)` values for the 39 listed points:**

| `(m, D)` | `Q(m, D)` | `(m, D)` | `Q(m, D)` | `(m, D)` | `Q(m, D)` | `(m, D)` | `Q(m, D)` |
|---|---:|---|---:|---|---:|---|---:|
| (16, 5) | 766 | (20, 7) | 1,597 | (23, 5) | 1,486 | (23, 9) | 2,670 |
| (27, 11) | 4,380 | (29, 5) | 2,219 | (29, 7) | 3,448 | (32, 13) | 7,561 |
| (33, 9) | 6,051 | (35, 15) | 10,004 | (36, 9) | 7,199 | (36, 15) | 10,865 |
| (40, 17) | 15,184 | (41, 11) | 11,519 | (41, 17) | 16,197 | (43, 13) | 15,057 |
| (45, 19) | 21,703 | (46, 13) | 17,294 | (51, 15) | 24,724 | (52, 23) | 33,922 |
| (53, 17) | 30,429 | (53, 23) | 35,805 | (56, 17) | 34,445 | (56, 25) | 42,492 |
| (60, 19) | 44,372 | (61, 27) | 55,310 | (64, 21) | 55,917 | (65, 29) | 67,347 |
| (66, 21) | 59,931 | (70, 23) | 73,454 | (74, 25) | 89,084 | (58, 29) | 47,015 |
| (62, 27) | 58,172 | (63, 23) | 57,164 | (65, 25) | 64,887 | (66, 27) | 69,701 |
| (67, 21) | 61,911 | (71, 23) | 75,734 | (68, 21) | 63,912 |  |  |

**Exhaustive small-case, invariant, and branch-coverage test (rules §8.5).** `costs.small_case_test()`
exhaustively verifies all **10** cases in `SMALL_CASES` on **every** valid rank `s ∈ [0, C(m, D))` and **every**
mask `z ∈ {0, 1}^m` (2,058,670,336 exhaustive output-wire checks in ~4.5 s via chunked bit-slicing), and
mechanically verifies the simulation invariant (I1)–(I3) (`check_unrank_invariant`) at every step `p = m − 1, …, 0`
and every valid rank `s ∈ [0, C(m, D))` (covering `(6, 3, 3)` within the exhaustive `(6, 3)` sweep, where at `p = 2`
`T = {2: 1, 1: 0, 3: 0}`, no `τ_0` wire exists, and `s_bus = 2 ∈ I_2 = {[0, 3]}`).

**Construction-branch coverage relationship (`SMALL_CASES` vs. listed `PARAMS`):**
- *Rule-level tags:* The 23 firing `_hit(tag)` tags in `build_unrank` and its interval helpers mark every
  **rule-level** construction decision: `block_hull_collapse`, `carry_kb0`, `carry_kb1`, `const_zero`,
  `iv_hull_collapse`, `rule1_skip_t1`, `rule2_trim_rem_w`, `rule3_cap_prefix_skip`, `rule3_only_msb_ge`,
  `rule4_normal_kb0`, `rule4_normal_kb1`, `rule4b_1step_kb0`, `rule4b_1step_kb1`, `rule4b_multistep_kb1`,
  `rule4b_pend_skip`, `rule5_guarded`, `rule5_t1_dom`, `rule5_unguarded`, `rule5b_final_p1`, `rule5b_skip_or_above`,
  and `rule5b_stay1`, and the two new tags `rule5p_stay_neg_carry` (Rule 5′) and `rule6_member_is_carry` (Rule 6). (The formatted tag at `costs.py` Rule 4b can also synthesize a 24th string,
  `rule4b_multistep_kb0`, which never fires in `SMALL_CASES` or any listed `PARAMS`.)
- *Line-level backing (covering low-level gate simplification too):* Low-level gate simplification and helper
  internals that are not individually tagged — including `lgate` constant/equal-input folds, single-argument tables,
  and polarity choices, `Circuit.gate` canonicalization/deduplication, output negation, `_check_multistep_r4b`
  returns, and `r4b_msb_only` setup — are backed by source-line coverage: running `build_unrank` under Python's
  `trace.Trace` and recording every executed line of `costs.py` (all functions it calls, including `lgate`,
  `Circuit.gate` and the interval helpers), the 10 exhaustive `SMALL_CASES` execute **401** distinct lines and the
  39 listed `PARAMS` execute **382**, with **0** lines executed by `PARAMS` that `SMALL_CASES` miss. (The starter
  also reported bytecode-offset coverage; offsets depend on the Python version, so this submission relies on the
  rule-level tags, which are asserted at run time, and on line coverage.)
- *Executable subset assertion:* `costs.branch_coverage_report(SMALL_CASES, PARAMS)` — invoked and asserted inside
  `costs.small_case_test()` — verifies mechanically that the set of rule-level tags fired by all 39 listed
  `PARAMS` is a subset of the set fired by the 10 exhaustive `SMALL_CASES` alone (`missing == []`).

| Exhaustive `(m, D)` | `C(m, D)` | Masks `2^m` | Output checks | New construction branches covered |
|---|---:|---:|---:|---|
| `(6, 3)` | 20 | 64 | 15,360 | `const_zero`, `carry_kb0/1`, `rule3_only_msb_ge`, Rules 1 & 2, `rule4_normal_kb0/1`, `rule4b_1step_kb0/1`, `rule5_guarded/unguarded/t1_dom`, `rule5b_stay1` & `rule5b_final_p1` |
| `(7, 3)` | 35 | 128 | 62,720 | `rule5b_skip_or_above` (`ι_1` guarded at `p=4`) |
| `(8, 3)` | 56 | 256 | 229,376 | `rule3_cap_prefix_skip` (`M_skip`) |
| `(9, 3), (10, 3), (10, 5), (11, 3), (11, 5)` | 84..462 | 512..2,048 | 36,642,816 | All remaining odd `D` with `6 ≤ m ≤ 11` |
| `(14, 7)` | 3,432 | 16,384 | 1,574,436,864 | `rule4b_multistep_kb1` (`p=7, t=7` & `p=6, t=6`, `j=2`) and `rule4b_pend_skip` |
| `(15, 3)` | 455 | 32,768 | 447,283,200 | `merge_iv_c` interval hull collapse (`len(res) > 8`, at least nine disjoint intervals) and `split_blocks_c` block hull collapse (first and last block indices `k, ke` with `ke − k > 4`, at least six blocks) |

**Per-branch coverage report (`costs.branch_coverage_report()`, asserted inside `small_case_test()`):**

| Construction branch | Exhaustive firings (`SMALL_CASES`) | Listed `PARAMS` firings (39 pts) | Exhaustive `(m, D)` cases firing it |
|---|---:|---:|---|
| `block_hull_collapse` | 8 | 19,989 | (15,3)×8 |
| `carry_kb0` | 523 | 269,078 | (6,3)×8, (7,3)×16, (8,3)×22, … (all 10) |
| `carry_kb1` | 536 | 251,605 | (6,3)×15, (7,3)×22, (8,3)×29, … (all 10) |
| `const_zero` | 38 | 681 | (6,3)×3, (7,3)×3, (8,3)×3, … (all 10) |
| `iv_hull_collapse` | 1 | 281 | (15,3)×1 |
| `rule1_skip_t1` | 63 | 1,215 | (6,3)×3, (7,3)×4, (8,3)×5, … (all 10) |
| `rule2_trim_rem_w` | 176 | 22,018 | (6,3)×6, (7,3)×8, (8,3)×10, … (all 10) |
| `rule3_cap_prefix_skip` | 18 | 3,930 | (8,3)×1, (9,3)×1, (10,3)×1, … (8 cases) |
| `rule3_only_msb_ge` | 1 | 0 | (6,3)×1 |
| `rule4_normal_kb0` | 346 | 249,529 | (6,3)×5, (7,3)×8, (8,3)×11, … (all 10) |
| `rule4_normal_kb1` | 335 | 232,811 | (6,3)×7, (7,3)×11, (8,3)×16, … (all 10) |
| `rule4b_1step_kb0` | 13 | 1,435 | (6,3)×1, (7,3)×1, (8,3)×1, … (all 10) |
| `rule4b_1step_kb1` | 15 | 1,655 | (6,3)×1, (7,3)×1, (8,3)×1, … (all 10) |
| `rule4b_multistep_kb1` | 2 | 829 | (14,7)×2 |
| `rule4b_pend_skip` | 4 | 5,720 | (14,7)×4 |
| `rule5_guarded` | 222 | 23,192 | (6,3)×7, (7,3)×10, (8,3)×13, … (all 10) |
| `rule5_t1_dom` | 12 | 0 | (6,3)×2, (7,3)×2, (8,3)×2, … (6 cases) |
| `rule5_unguarded` | 17 | 41 | (6,3)×2, (7,3)×2, (8,3)×2, … (all 10) |
| `rule5b_final_p1` | 2 | 0 | (6,3)×1, (7,3)×1 |
| `rule5b_skip_or_above` | 1 | 0 | (7,3)×1 |
| `rule5b_stay1` | 2 | 0 | (6,3)×1, (7,3)×1 |
| `rule5p_stay_neg_carry` | 4 | 16 | (7,3)×1, (8,3)×1, (10,3)×1, … (4 cases) |
| `rule6_member_is_carry` | 11 | 39 | (6,3)×1, (7,3)×1, (8,3)×1, … (all 10) |

In addition, `small_case_test()` runs supplementary functional checks on `REGIME_CASES` (9 larger instances
including all six `10^9`/`10^{16}`/`10^{24}` launch points; 205 to 239 deduplicated deterministic `(s, z)` inputs
per case, +143,832 output-wire checks → 2,058,814,168 total in ~8–11 s); **no** §8.5 branch coverage is claimed
from `REGIME_CASES`.

### 4.4 Reconstruction: `G_R = Σ_{s=2..r} C(m, s) + w·(3·V(m, r) − 2) + 3·(w − 1)`

The client must output bit `c` of `Y = ⊕ (all blocks, from both servers, whose `E` has `π_E = 1`)` (§1, Lemma 2).
The key observation is that **the two blocks with the same set `E` carry the same predicate**: server 1's block for
`E` is `A_E = f(z ⊕ 1_E)` and server 2's block for `E` is `B_E = f(z ⊕ 1_S ⊕ 1_E)`, and both enter `Y` exactly when
`E ⊆ S`. Hence `Y = ⊕_{|E| ≤ r} π_E ∧ (A_E ⊕ B_E)` (bitwise over the `w` positions), and the circuit is:

- **Predicates.** `π_∅ = 1` (a constant, so no gate uses it), and `π_{{p}} = v_p` is a wire. For `|E| ≥ 2`,
  `π_E = π_{E \ {max E}} ∧ v_{max E}` is one AND: `Σ_{s=2..r} C(m, s)` gates.
- **Pairing.** For every `E` (`V(m, r)` sets) and every bit position `b ∈ [w]`, `X_E[b] = A_E[b] ⊕ B_E[b]`:
  `w·V(m, r)` XOR gates.
- **Masking.** For every `E ≠ ∅` and every `b`, `M_E[b] = π_E ∧ X_E[b]`; for `E = ∅`, `M_∅ = X_∅` (wiring):
  `w·(V(m, r) − 1)` AND gates.
- **Accumulation.** `Y[b] = ⊕_E M_E[b]`, a chain of `V(m, r) − 1` XORs per position, in the public order of the
  sets: `w·(V(m, r) − 1)` gates.
- **Selection.** Output `Y[c]` with a tree of `w − 1` two-way multiplexers `a ⊕ (sel ∧ (a ⊕ b))`, 3 gates each,
  on the 15 wires of `c` (pairing LSB first; `w` is a power of two, so the tree is complete): `3·(w − 1)`.

Total: `Σ_{s=2..r} C(m, s) + w·V + w·(V − 1) + w·(V − 1) + 3·(w − 1) = Σ_{s=2..r} C(m, s) + w·(3V − 2) + 3·(w − 1)`
with `V = V(m, r)`. The starter's circuit masked each of the `2V − 2` non-empty blocks separately and XORed all
`2V` of them (`w·(4V − 3)` gates); the function computed is identical, `⊕_E π_E A_E ⊕ ⊕_E π_E B_E =
⊕_E π_E (A_E ⊕ B_E)`, so correctness (§2) is unchanged.

*Exactness.* No gate has a constant input: `π_E` is a non-constant wire for every `E ≠ ∅` (it is `1` iff
`E ⊆ S`, and both cases occur since `1 ≤ |E| ≤ r < D < m`), and the data inputs are answer wires or gates over
them. All input pairs differ (they involve different sets `E`, positions `b`, or tree nodes), so the builder folds
and merges nothing, and every gate feeds the output (each `X_E[b]` feeds `M_E[b]`, each `M_E[b]` feeds the chain of
position `b`, each `Y[b]` is a leaf of the multiplexer tree). The count is exact.

*No padding (kind 3).* On valid executions, `Y[b] = a^b_S` is the coefficient of copy `b` at the queried set, so
the `w` leaves of the selection tree are independent database bits and every multiplexer gate is irredundant (the
argument of a multiplexer tree with free leaves). A pairing XOR, masking AND or accumulation XOR at set `E` and
position `b` decides `Y[b]` through the block values `f_b(z ⊕ 1_E)` and `f_b(z ⊕ 1_S ⊕ 1_E)`, which vary with the
database independently of the retrieved bit; the masking AND differs from `X_E[b]` exactly on executions with
`E ⊄ S` and `X_E[b] = 1`, which occur. Rather than rely on this informal argument alone, §4.5 certifies every gate
mechanically at small parameters: for each gate and each replacement in `{0, 1, a, ¬a, b, ¬b}` it exhibits a valid
execution of the whole scheme on which the output changes. There are no standalone NOT gates.

### 4.5 Mechanical checks of the preprocessing and reconstruction circuits

`costs.small_case_test` mode of the cost script additionally runs (about 8 s together):

- **`preprocess_test()`** builds the per-copy preprocessing circuit of §4.1 (`build_preprocess`, the subset zeta
  transform from the degree-`D` layer with constant folding) for `(m, D) ∈ {(6,3), (7,3), (8,3), (10,3), (10,5),
  (11,5), (12,5)}`, asserts that its gate count equals the closed form `Z(m, D)`, and checks every output `f(y)`,
  `y ∈ {0,1}^m`, against the definition `⊕_{T ⊆ y, |T| = D} a_T` on 64 deterministic pseudo-random coefficient
  vectors (552,960 checks).
- **`reconstruct_test()`** builds the reconstruction circuit of §4.4 (`build_reconstruct`, the same construction
  with the block width `w` as a parameter) for `(m, D, w) ∈ {(6,3,2), (7,3,4), (8,3,4), (10,5,2)}` and asserts
  1. its gate count equals `GR_formula(m, D, w)` and every gate feeds the output;
  2. on valid executions of the whole scheme (three pseudo-random databases; every rank `s`, every copy `c`, and
     every `z ∈ {0,1}^m` — for `(10, 5)` a fixed deterministic sample of 48 masks), with the blocks computed by the
     preprocessing of §4.1 and read as in §4.2, the output equals `x_i` (306,048 executions);
  3. for **every** gate and **every** replacement in `{0, 1, a, ¬a, b, ¬b}`, some valid execution changes the
     output (3,762 replacements, each with a witness). The cases cover every gate type: predicate ANDs (`r = 2`),
     pairing XORs, masking ANDs, accumulation XORs and selection multiplexers.

## 5. The cost theorem

Collecting §4, each server has `S_j = w·2^m`, `R_j = B_j = V(m, r)`, `U_j = w·V(m, r)`, `G_A,j = m`,
`G_P,j = w·Z(m, D)`, `C_q,j = m` and `C_a,j = w·V(m, r)`. The client has `G_Q = Q(m, D)` and
`G_R = Σ_{s=2..r} C(m, s) + w·(3·V(m, r) − 2) + 3·(w − 1)` as in §4.4. Both
servers are identical, so each maximum in the scored costs is that server's value:

    W = w·V(m, r) + m,   S = w·2^m,   C = m + w·V(m, r),   L = G_Q + G_R,   P = w·2^m + w·Z(m, D),

with perfect correctness and perfect privacy. These are exact values, not bounds, for the circuits described.
`costs.py` evaluates exactly these expressions (`point(m, D)`).

## 6. Native points and nominated direct sums

`costs.py` declares 39 instances `(m, D)` of Theorem I, all inside the theorem's range (`D` odd, `3 ≤ D ≤ m/2`, `(m, D) ≠ (6, 3)`). The first 31 are
the starter's list: for each grid size `10^9, …, 10^24`, the instance whose padded or copied form has the fewest `W`
within `S ≤ 16n`, and the one with the fewest `W` within the storage cap:

    (16,5) (20,7) (23,5) (23,9) (27,11) (29,5) (29,7) (32,13) (33,9) (35,15) (36,9) (36,15) (40,17)
    (41,11) (41,17) (43,13) (45,19) (46,13) (51,15) (52,23) (53,17) (53,23) (56,17) (56,25) (60,19)
    (61,27) (64,21) (65,29) (66,21) (70,23) (74,25)

Eight more serve the nominated direct sums, the composition of §8 and regime minima at `n = 10^23`:

    (58,29) (62,27) (63,23) (65,25) (66,27) (67,21) (71,23) (68,21)

**Nominated direct sums at `n = 10^23`** (rules §5.3; `X` placed first; both parts perfect, so the privacy sum is
`0 ≤ 2^{-128}`). They were chosen by an exhaustive search over all pairs of instances with `30 ≤ m ≤ 75` and all
multiplicities, for the 15 regime objectives of rules §6.2. Exact costs, as computed by the protected checker's
`compute_candidate`:

| `(X, a, Y, b)` | Role | `W` | `S` | `C` | `L` | `P` |
|---|---|---:|---:|---:|---:|---:|
| `((67,21), 4, (71,23), 1)` | fewest `W` within the cap among two-part direct sums | 140,964,798,738,202,963 | 96,714,065,569,170,333,976,494,080 | 140,964,798,738,202,762 | 422,898,698,119,168,610 | 2,278,212,366,882,526,962,469,830,656 |
| `((65,29), 1, (62,27), 2)` | fewest `W` within `S ≤ 16n` | 3,433,110,987,559,534,781 | 1,511,157,274,518,286,468,382,720 | 3,433,110,987,559,534,719 | 10,299,437,732,911,603,163 | 35,192,358,404,451,959,801,708,544 |
| `((65,25), 4, (63,23), 5)` | fewest `W` within `S ≤ 64n` | 800,116,145,578,574,399 | 6,346,860,552,976,803,167,207,424 | 800,116,145,578,573,952 | 2,400,372,854,343,121,250 | 156,312,201,953,017,883,957,919,744 |
| `((66,27), 1, (65,25), 1)` | fewest `W·P` | 1,043,338,332,364,013,699 | 3,626,777,458,843,887,524,118,528 | 1,043,338,332,364,013,699 | 3,130,046,837,251,310,201 | 92,176,077,653,029,994,590,175,232 |

The first row was the headline candidate of 6bc67191; the headline of this submission is the composition of §8. For comparison, the best copies-only
candidate within the cap, 2 copies of `(70, 23)`, has `W = 172,776,766,236,000,396` (22.6% more) and, with the
client of §4.4, `L = 518,335,571,436,601,730` (25.0% less than the starter's 691,112,337,672,536,451 for the same
instance, all other costs equal). Every copies or padding candidate of a listed instance has the same `W, S, C, P`
as with the starter's client and about 25% lower `L`.

## 8. Compositions of several instances (Theorem II) and the headline

### 8.1 Theorem II

Let `p ≥ 2`, let `X_1, …, X_p` be instances `(m_t, D_t)` of Theorem I (§0) with `n_t = w·C(m_t, D_t)`, and let
`a_1, …, a_p ≥ 1`. Put `n0 = Σ_t a_t n_t`, `O_1 = 0`, `O_{t+1} = O_t + a_t n_t`, and let `ℓ = max(1, bitlen(n0 − 1))`
be the index width. `D(n0, ·)`, `E(n0, ·)` and `M(·, ·)` are the challenge's reference circuits of rules §5
(`checker/reference_circuits.py`, `checker 6.3-fix9`), on `ℓ`-bit inputs, with their exact closed forms.
`Sel'(X, 1) = G_R,X` and, for `a ≥ 2`, `Sel'(X, a) = G_R,X + M(a, C_a,X,1) + M(a, C_a,X,2)` (strategy (i) of rules §5
`Sel`: multiplex the copies' answers, then reconstruct once).

**Stated range.** The construction below is written for general `p` and `a_t`, and `costs.py` evaluates its formulas
generally, but **Theorem II is claimed only at the listed composition** `X_1 = (71, 23)`, `X_2 = (68, 21)`,
`X_3 = (67, 21)`, `X_4 = (66, 21)`, `a_1 = … = a_4 = 1` (rules §8: "a submitter unsure of the general case states a
narrower range, down to the listed points alone"). In particular the no-padding certificates of §8.3 are for this
point.

**Theorem II.** There is a two-server PIR scheme for databases of `n0` bits, with perfect correctness and perfect
privacy, whose circuits have, for each server `j`, writing `S̄ = w⌈S/w⌉`,

| Quantity | Value |
|---|---|
| `S_j` | `Σ_{t<p} a_t S̄_{X_t} + (a_p − 1) S̄_{X_p} + S_{X_p}` |
| `R_j`, `B_j`, `U_j`, `G_A,j`, `G_P,j` | `Σ_t a_t ×` the value of `X_t` (Theorem I) |
| `C_q,j` | `Σ_t C_q,X_t = Σ_t m_t` |
| `C_a,j` | `Σ_t a_t C_a,X_t` |

and, for the client,

    G_Q = Qc(X_1, a_1, …, X_p, a_p) + Σ_t D(n0, n_t) + Σ_{t<p} E(n0, a_t n_t),
    G_R = Σ_t Sel'(X_t, a_t) + 3(p − 1),

where `Qc` is the procedure-defined count of §8.2: the gates of the composed query circuit (reference chain, dummy
routing masks and the `p` unranking modules, built as ONE circuit) that feed a query output and are not reference
gates. `costs.py` evaluates exactly these expressions (`comp_point`, with `comp_query_gates`, `ref_D`, `ref_E`,
`ref_M`, `comp_sel`). The closed
forms of `ref_D` and `ref_E` are those of rules §5. Locally they agree with `checkers/reference_circuits.py` (`D`,
`E`) on 3,000 random `(n, m)` pairs with `n, m` up to `10^25`.

### 8.2 The scheme

- **Layout.** Each server stores the parts in order `t = 1, …, p`. Part `t` consists of `a_t` copies of `X_t`'s
  structure, and every copy starts at a block boundary (rules §5, Placement). Reads of a copy use that copy's
  constant base (free).
- **Query.** On `i < n0`, the client sets `v_1 = i`. For `t = 1, …, p` it computes `(q_t, r_t) = D(n0, n_t)(v_t)`,
  that is `q_t = ⌊v_t/n_t⌋` (truncated by wiring to `⌈log₂ a_t⌉` bits) and `r_t = v_t mod n_t`. For `t < p` it also
  computes `(v_{t+1}, f_t) = E(n0, a_t n_t)(v_t)`, that is `v_{t+1} = (v_t − a_t n_t) mod 2^ℓ` and
  `f_t = [v_t ≥ a_t n_t]`.
- **Dummy routing.** For `t < p`, `f_t = 0` iff `i` lies in part `t`: for `i` in a later part `v_t = i − O_t ≥ a_t n_t`;
  for `i` in an earlier part `v_t = i − O_t + 2^ℓ ≥ 2^ℓ − O_t ≥ a_t n_t` (as `O_t + a_t n_t ≤ n0 ≤ 2^ℓ`). So part `t < p`
  is selected iff `f_t = 0`, and part `p` iff `f_1 = … = f_{p−1} = 1`. The client gives every part that does not hold
  `i` the local rank `0`: the rank of part `t` is `ρ_t = ⌊r_t / w⌋` if part `t` holds `i` and `0` otherwise. Each rank
  bit `j` of part `t` is built as `ρ_{t,j} = r_{t,b+j} ∧ ¬f_t` (`t < p`; one gate with an AND-NOT table) or
  `r_{p,b+j} ∧ (f_1 ∧ … ∧ f_{p−1})` (`t = p`; the `p − 2` ANDs of the flags are built once), **except** that the bit
  is wired through unmasked when `r_{t,b+j} = 0` on every execution where part `t` is not selected. That set of
  executions gives `r_t` values in at most four intervals, computed exactly (`_nonselected_bits`): `i ≥ O_t + a_t n_t`
  gives `v_t ∈ [a_t n_t, n0 − O_t − 1]`, `i < O_t` gives `v_t ∈ [2^ℓ − O_t, 2^ℓ − 1]`, each reduced mod `n_t`.
  (A masking gate on an always-0 bit would equal the raw bit, rules §5 kind 3; and `f_1 ∧ … ∧ f_{t−1} ∧ ¬f_t`
  would equal `¬f_t`, so no such selection gate is built.)
- **Part queries.** For each `t` the client runs `X_t`'s query circuit (Theorem I, §4.3) on the local rank `ρ_t`,
  which is always valid (`ρ_t < C(m_t, D_t)`), with fresh independent coins. Server `j` receives the `p` part-queries
  for server `j`, so `C_q,j = Σ_t m_t`. The client state passed to the reconstruction is: each part's membership
  vector `v_t` (its query state), the flags `f_t`, the copy numbers `q_t` (no wires when `a_t = 1`) and the low
  `log₂ w` index bits.
- **The query as one circuit (`build_composite_query`).** The whole query is built in a single gate-level circuit
  by the builder of §4 (constants folded, identical gates merged): first the index wires and the reference chain
  (`divmod_constant` copied verbatim from `checkers/reference_circuits.py`, and the reference adder), then the dummy
  routing masks, then, for each part, the unranking module of §4.3 on the rank wires `ρ_t` (the bits of
  `r_t[15 : 15 + b_t]`, masked as above; `n_t = 2^15·C(m_t, D_t)`) and the coins `z_t`, with outputs `v_t` and
  `q2_t = z_t ⊕ v_t`. (The code takes `w = 2^b` as a parameter and uses `r_t[b : b + b_t]`; `b = 15` at the listed
  point, smaller `b` only in the small-case test of §8.3.) Any module gate that would repeat a gate of another module
  or a reference gate is that existing wire. `Qc` counts the gates feeding a query output that are not reference
  gates; at the headline `Qc = 261,721` (`Σ_t Q(m_t, D_t) = 261,488`, plus 231 masking gates and 2 flag ANDs).
- **Answer.** Every copy of part `t` answers part `t`'s query with `X_t`'s answer circuit (§4.2) on its own
  structure, so `C_a,j = Σ_t a_t C_a,X_t`. `R`, `B`, `U`, `G_A` and `G_P` add up over the copies.
- **Reconstruction.**
  - For each `t`, the client recovers `β_t`, the bit of copy `q_t` of part `t`: it multiplexes each server's `a_t`
    sub-answers by `q_t` with `M(a_t, C_a,X_t)` and runs `X_t`'s reconstruction circuit (§4.4) once on the state
    `v_t` (strategy (i) only: running the reconstruction on every copy would repeat the predicates `π_E` of `v_t`
    for each copy). With `a_t = 1` there is no multiplexer.
  - The output is formed by a chain of `p − 1` two-way multiplexers `M(2, 1)` (3 gates each): `out_p = β_p`, then
    `out_t = (f_t ? out_{t+1} : β_t)` for `t = p − 1, …, 1`, and `out = out_1`.

### 8.3 Correctness, privacy, costs

- **Correctness.** Let `i ∈ [O_t, O_{t+1})`.
  - For `s < t` we have `v_s = i − O_s ≥ a_s n_s`, so `f_s = 1` and `v_{s+1} = i − O_{s+1}` exactly, with no wrap
    since `v_s ≥ a_s n_s`.
  - Then `v_t = i − O_t < a_t n_t`, so `f_t = 0` when `t < p`. Hence `q_t = ⌊(i − O_t)/n_t⌋ < a_t` and
    `r_t = (i − O_t) mod n_t`, which are the copy and offset holding `x_i`; part `t` is selected, so its rank is
    `⌊r_t / w⌋` and its record position is the low index bits.
  - By Theorem I, part `t`'s reconstruction of copy `q_t` returns that copy's bit `r_t`, which is `x_i`, for every
    coin string, and `Sel` returns it.
  - The multiplexer chain returns `β_t`: `f_1 = … = f_{t−1} = 1` pass `out_{s+1}` upward, and `f_t = 0`, or
    `t = p`, selects `β_t`.

  So `ε_c = 0`. The parts not holding `i` receive the valid dummy rank `0`, and their outputs are discarded by the
  chain.
- **Privacy.** Server `j`'s view consists of the `p` part-queries, generated with independent coins, and functions of
  them and of the structure. By Theorem I each part-query has the same distribution for every valid local rank
  (including the dummy rank `0`), and so for every `i` (perfect privacy). Independence makes the joint distribution a product of `p` distributions, none
  of which depends on `i`. So `ε_p = 0`.
- **Costs.**
  - Per server, the structure is the concatenation of the copies, which gives the stated `S_j` with every copy except
    the last aligned. Each copy's reads, gates and preprocessing are those of `X_t`, which gives
    `R, B, U, G_A, G_P`.
  - The client's query circuit consists of the `p` dividers `D(n0, n_t)` and `p − 1` subtractors `E(n0, a_t n_t)`
    (charged at their fixed sizes) and the `Qc` further gates of the single circuit of §8.2.
  - The reconstruction consists of the `p` selections `Sel'(X_t, a_t)` and the `p − 1` reference multiplexers
    `M(2, 1)` (3 gates each).
- **No padding.**
  - Parts, copies and their circuits are those of Theorem I, whose no-padding argument (§4, §4.5) applies to each
    copy.
  - *No gate of the query repeats another existing wire* (rules §5 kind 3, "another existing non-descendant wire,
    possibly negated"), across modules, against the reference chain, the masks, the index and coin wires and the
    constants, and inside each module. Structurally identical gates are merged by construction (§8.2). Functionally,
    `composite_wire_test` (third initial run, `{"mode": "wire_test"}`) certifies it for the headline by explicit
    witnesses: it evaluates the whole composed query on valid executions chosen deterministically (uniform indices,
    plus, for every module, step `p` and state `t`, indices in that module's part whose local rank reaches state `t`
    entering step `p` with residual `0`, `C(p, t) − 1`, `C(p, t)`, `C(p + 1, t) − 1` or structured random values in
    the take and stay regions, including values whose low bits are `10…0` / `01…1` at every bit position, each also
    shifted by `n_k` into another part, where module `k` gets the dummy rank), groups all wires by their value
    vectors up to complement, and adds executions targeted at the steps where the gates of any group still holding a
    counted gate and another wire were built, until no such group is left. It ends with **0** groups after 229,715
    executions: every one of the 261,721 counted gates differs from every other wire and from its complement on some
    valid execution.
  - *The masking gates are output-level irredundant* (`mask_odc_test`, run in the third initial run `{"mode": "wire_test"}`).
    For each of the 231 masking gates `g` (rank bit `j` of part `t`) and every other wire `h` of the query circuit,
    in both polarities, and both constants, it finds a valid execution on which connecting `g`'s consumers to `h`
    changes a query output: either (A) `h = 1` on an execution where part `t` is not selected (there `g = 0` and the
    rank is `0`, so the rank becomes `2^j < C(m_t, D_t)`, a valid rank, and part `t`'s outputs change, as colex
    unranking is injective on valid ranks), or (B) part `t` is selected and `g = 1, h = 0` (the rank decreases and
    stays valid) or `g = 0, h = 1` with rank `+ 2^j < C(m_t, D_t)`. All 122,509,002 (gate, wire, polarity) pairs are
    witnessed except pairs where `h` is a descendant of `g`, which are not admissible replacements. About 10 s.
  - *Reconstruction (output level).* The reconstruction circuit's existing wires are the client state (`v_1, …,
    v_p`, the flags, the low index bits) and its own gates. Part `t`'s gates (predicates `π_E`, pairing, masking,
    accumulation and the record multiplexer of §4.4) reach the output only through the chain of reference
    multiplexers, which passes `β_t` exactly when part `t` is selected. So a part-`t` gate is removable in the sense of
    kind 3 iff it equals an existing wire or its complement on every valid execution with `i` in part `t` (every
    database, every coin string). On those executions:
    - every other part `s` has rank `0`, so `v_s = 1_{[0, D_s)}` is constant, and so is every predicate of part `s`;
      the flags are constant (`f_s = 1` for `s < t`, `f_t = 0`, `f_s = 1` for `s > t`, by the wrap argument of §8.2);
    - `ρ_t` takes every value in `[0, C(m_t, D_t))`, so `S_t` takes every `D_t`-subset of `[m_t]`, with every value of
      the low index bits.

    *Predicates.* Let `r = (D_t − 1)/2` and `2 ≤ |E| ≤ r`. (a) For a different set `E'` with `1 ≤ |E'| ≤ r` (so the
    state wire `v_{t,p}` is the case `E' = {p}`): pick `e` in the symmetric difference, say `e ∈ E \ E'`; a subset
    `S ⊇ E'` with `e ∉ S` exists (`|E'| < D_t ≤ m_t − 1`), and there `π_{E'} = 1 ≠ 0 = π_E` (symmetrically if
    `e ∈ E' \ E`). (b) Against complements: a subset `S ⊇ E ∪ E'` exists (`|E ∪ E'| ≤ 2r < D_t`), on which both are
    `1`. (c) `π_E` is not constant (take `S ⊇ E`, then `S ∌ e` for some `e ∈ E`), so it differs from both constants,
    the flags, every wire of every other part's state and every other part's predicate (all constant here), and
    their complements. (d) `π_E` does not depend on the low index bits, which vary with `S` fixed, so it differs from
    each low bit and its complement. (e) Every other reconstruction gate depends on the database here, or is
    constant here: part `t`'s pairing, masking and accumulation gates change with a part-`t` answer bit for a suitable
    database (the single-gate witnesses of §4.5), and part `s`'s gates either depend on part-`s` answer bits or are
    constant (a masking gate whose predicate is `0` at `v_s`). `π_E` depends on neither. Hence no predicate of part
    `t` is removable; this holds for every `E`, with no enumeration. `recon_pair_test` (in the wire-test run) checks
    the case `|E| = 2` numerically: for each part, on 4,096 executions with `i` uniform in that part, all 9,119
    two-element predicates differ from every state wire, both constants, every other predicate of every part, and
    their complements.

    *Answer-dependent gates of part `t`.* Against wires of part `t` itself these are the single-instance witnesses
    of Theorem I (§4.5). Against other parts' gates: those do not depend on part `t`'s answer bits, while every
    answer-dependent part-`t` gate changes with some part-`t` answer bit on some execution in part `t`. Against
    state wires and constants: those do not depend on the database.
  - Every copy's bits are used. They feed that copy's answer gates and, through the client's multiplexers, the
    output on the executions that select it. No message bit is ignored on every execution.
  - The reference circuits `D`, `E`, `M` are charged at their exact sizes and are exempt from the kind-3 scan
    (rules §5).
  - Every `D(n0, n_t)` is needed: its remainder gives part `t` its rank when part `t` holds `i`, and its quotient
    drives part `t`'s copy selection when `a_t ≥ 2`. Every `E` produces both the next part's offset and the flag `f_t`
    used by the dummy-routing masks and by the chain.
- **Mechanical checks** (run by `small_case_test`).
  - `composition_test`: for four small compositions (2 to 4 parts, with repeated instances and multiplicities 1 to
    3), every index below `n0` is routed with the reference circuits' functions on `ℓ` bits. Exactly the part holding
    the index is selected, its copy number is below `a_t`, `(part, copy, offset)` recovers the index, and every
    part's offset is valid (636 indices).
  - `composite_query_test` (rules §8.5 small-case test of the procedure-defined count `Qc`): the composed query
    circuit is built by the same `build_composite_query` as at the headline, with `w = 2^b` for `b ∈ {0, 1, 2}`
    (rank = bits `b..` of the remainder; the headline has `b = 15`) and small modules, and evaluated bit-sliced on
    **every valid input**: every index `i < n0` and every mask vector `(z_1, …, z_p) ∈ {0,1}^{m_1+…+m_p}`. Each
    module's outputs must be `v_t = 1_S` and `q2_t = z_t ⊕ v_t`, with `S` the colex subset of rank `⌊r_t / w⌋` if
    part `t` holds `i` and of rank `0` otherwise, `r_t` and the holding part being computed from the reference
    chain's integer functions. The ten compositions (`COMPOSITE_CASES`) have 2 to 4 parts,
    multiplicities 1 and 2, and modules that include all ten standalone small cases `(6, 3)`, `(7, 3)`, `(8, 3)`,
    `(9, 3)`, `(10, 3)`, `(10, 5)`, `(11, 3)`, `(11, 5)`, `(14, 7)`, `(15, 3)`, so every rule branch of
    `build_unrank` fires inside the composed builder; the partners are tiny modules `(2, 1)`, `(3, 1)`, `(4, 1)`,
    `(5, 3)` (outside the theorem's range, which rules §8.5 allows) that keep the mask space small. In total
    332,074,496 inputs and 10,703,338,496 output-bit checks, about 12 s. Line coverage: building the
    headline composite executes 523 distinct lines of `costs.py` (builder, masks, `_nonselected_bits`, reference
    chain, `build_unrank`), all among the 544 executed by building the ten test compositions. A planted one-gate fault in a module is caught. The test also checks that `comp_query_gates`
    equals the built circuit's count.

### 8.4 The headline: a four-part composition

The search covered compositions of up to 7 parts drawn from instances with `56 ≤ m ≤ 75`, `n_t > n/60` and
`S/n_t < 3000`, with repetition, under the constraint of being no worse than the best two-part direct sum on every
cost. It found `p = 4` with one copy each of `X_1 = (71, 23)`, `X_2 = (68, 21)`, `X_3 = (67, 21)` and
`X_4 = (66, 21)`. Here `n0 = 100,157,860,700,507,699,281,920 ≥ 10^23` and `ℓ = 77`:

| `t` | `X_t` | `n_t` | `Q` | `D(n0, n_t)` | `E(n0, n_t)` | `G_R,X_t` |
|---|---|---:|---:|---:|---:|---:|
| 1 | (71, 23) | 86838058047777757593600 | 75,734 | 177 | 119 | 305618999147110453 |
| 2 | (68, 21) | 6150301093122287861760 | 63,912 | 770 | 111 | 34260732404825296 |
| 3 | (67, 21) | 4250943402599228375040 | 61,911 | 944 | 115 | 29319924742979817 |
| 4 | (66, 21) | 2918558157008425451520 | 59,931 | 924 | — | 25030183816452478 |

The four modules alone have `Σ Q = 261,488` gates; the composed query circuit (§8.2) has `Qc = 261,721` counted gates
(the modules, 231 dummy-routing masking gates and the 2 ANDs of `f_1 ∧ f_2 ∧ f_3`). Hence
`G_Q = Qc + Σ D + Σ E = 261,721 + 2,815 + 345 = 264,881` and `G_R = Σ G_R,X_t + 9 = 394,229,840,111,368,053`. Per server:

| Quantity | Value |
|---|---|
| `S_j` | 94296213929941075627081728 |
| `R_j = B_j` | 4010272520332 |
| `U_j = C_a,j` | 131408609946238976 |
| `G_A,j` | 272 |
| `G_P,j` | 2130859862415546528484687872 |
| `C_q,j` | 272 |

Scores at `n = 10^23` (pad, `n0 ≥ n`):

    W = 32768·4010272520332 + 272 = 131,408,609,946,239,248
    S = 94,296,213,929,941,075,627,081,728
    C = 272 + 131408609946238976 = 131,408,609,946,239,248
    L = 264,881 + 394,229,840,111,368,053 = 394,229,840,111,632,934
    P = 94296213929941075627081728 + 2130859862415546528484687872 = 2,225,156,076,345,487,604,111,769,600

Compared with the best two-part direct sum `((67,21), 4, (71,23), 1)` (the previous headline):

| Cost | Change |
|---|---|
| `W` | −6.78% |
| `C` | −6.78% |
| `L` | −6.78% |
| `S` | −2.50% |
| `P` | −2.33% |

It is lower on every cost, and lower by more than 5% on `W`. The protected checker `depir_point` reproduces the five
integers from the declared point (conversion `pad`).

## 7. Relation to published work

- **Source.** The protocol is Henzinger and Ragavan, *Two-Server Private Information Retrieval in Sublinear Time and
  Quasilinear Space* (EUROCRYPT 2026; ePrint 2025/2008): Construction 3.1 / Fig. 3 with Theorem 3.8 for odd `D`,
  binary field, truth-table storage, with `w` copies sharing one query as in the authors' record implementation.
- **What is new in 6bc67191 (sections 0–7).** The block layout (one 4 KiB record per evaluation point), the explicit circuits and their
  exact gate counts, and the parameter choices are the starter's. New in 6bc67191: the reconstruction
  circuit of §4.4 that pairs the two servers' blocks before masking (`w·(3V − 2)` instead of `w·(4V − 3)` gates,
  the "cheaper client" the starter left open), seven additional instances, four heterogeneous nominated direct sums
  at `10^23` found by exhaustive search (the best has 18.4% less `W` and `C` than any copies-only candidate within the
  storage cap), and mechanical tests of the `Z(m, D)` count and of the reconstruction circuit (§4.5). No new
  mathematical claim about the underlying protocol is made.
- **New in this submission.** Rules 5′ and 6 of the query circuit (§4.3), and multi-part compositions (§8), the
  natural generalisation of the board's two-part direct sums: proving them as a native point lets the client chain
  the same reference circuits over any number of parts, with the composed query built and counted as one circuit.
- **Still open.** Shared heterogeneous Hasse tables and answering with a basis of the ball values.
