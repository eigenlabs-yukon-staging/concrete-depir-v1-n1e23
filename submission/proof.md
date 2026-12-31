# Two-server cube PIR with the covering code {000, 111}: exact circuits, plain and with 2-D subset tables

> Written against `rules.md` revision 6.4, sections 2 to 8. The scheme is the classical two-server
> information-theoretic PIR of Chor, Goldreich, Kushilevitz and Sudan (the three-dimensional cube with the covering
> code `{000, 111}` of radius 1), given here as explicit Boolean circuits with exact gate counts.
> **Part I** (Theorem I) is the plain scheme: each server stores the database and scans it. It is Theorem I of my
> earlier submission f6a0ae1f (AI-valid), reproduced verbatim so that this submission is self-contained.
> **Part II** (Theorem II) keeps the client and the messages, but has each server precompute, for each answer
> direction, all subset-XORs of sub-rectangles of chunk pairs on the two other axes (a two-dimensional "four Russians"
> table). Each answer vector is then an XOR of reads addressed by query bits, which cuts `W` from about `5n` to about
> `0.123n` at storage `≤ 1000n`.
> Theorem II replaces the one-dimensional tables of f6a0ae1f's Theorem II, which needed two contractions and AND
> gates, with one two-dimensional table per answer direction.
> **Part III** lists the two native points and their exact scores. Every cost is exact for the circuits described,
> and `costs.py` evaluates the cost theorems and lists the native points.

Notation. `w = 32768` (one block). `[N] = {0, …, N−1}`. For an integer `N ≥ 2`, `bitlen(N−1)` is the number of bits
of `N − 1`. Bits are elements of F₂; `⊕` is XOR, `∧` is AND, `¬` is negation. For `j ∈ [N]`, `e_j ∈ {0,1}^N` is the
unit vector with a 1 at position `j`. A vector `S ∈ {0,1}^N` is identified with the subset `{j : S[j] = 1}`.

# Part I — The plain cube scheme (Theorem I)

## 0. The theorem

**Definitions.** `T(1) = 0` and `T(e) = 2^e + T(⌈e/2⌉) + T(⌊e/2⌋)` for `e ≥ 2` (the full one-hot decoder of §3.1).
For `2 ≤ N ≤ 2^e` with `e = bitlen(N−1)`, the pruned decoder count `Dec(e, N)` is

    Dec(e, N) = T(e)                                          if N = 2^e,
    Dec(e, N) = N − f(e, N) + T(a) + Dec(e − a, N_h)           if N < 2^e,

where `a = ⌈e/2⌉`, `H = ⌊(N−1)/2^a⌋`, `N_h = H + 1`, `r = (N−1) mod 2^a`, and the number of *forced lines* is
`f(e, N) = [r = 0] + [H = 1]·(2^a − 1 − r)` (§3.1). (`N < 2^e` implies `e ≥ 2`, and `N_h − 1 = H` has bit length
`e − a`, so the recursion is well formed.) `costs.py` computes `T` and `Dec` exactly (`T`, `dec_count`).

**Theorem I.** Let `N1 ≥ 2`, `e2 ≥ 1`, `e3 ≥ 1` be integers, `N2 = 2^e2`, `N3 = 2^e3`, `e1 = bitlen(N1 − 1)`,
`n0 = N1·N2·N3` and `K = N1 + N2 + N3`. There is a two-server PIR scheme for databases of `n0` bits, with perfect
correctness and perfect one-server privacy, whose circuits have, for each server `j ∈ {1, 2}` (the two servers are
identical),

| Quantity | Value |
|---|---|
| `S_j` (bits stored) | `n0` |
| `R_j` (read nodes) | `⌈n0 / w⌉` |
| `B_j` (distinct blocks read) | `⌈n0 / w⌉` |
| `U_j` (distinct stored bits used) | `n0` |
| `G_A,j` (answer gates) | `4·n0 + 4·N1·N2 − N1 − N2 − N3` |
| `G_P,j` (preprocessing gates) | `0` |
| `C_q,j` (query bits) | `K` |
| `C_a,j` (answer bits) | `K` |

and, for the client,

    G_Q = Dec(e1, N1) + T(e2) + T(e3) + K,
    G_R = 3·K − 1.

Hence the scored costs are

    W = w·⌈n0/w⌉ + 4·n0 + 4·N1·N2 − N1 − N2 − N3,    S = n0,    C = 2·K,
    L = Dec(e1, N1) + T(e2) + T(e3) + 4·K − 1,         P = n0,

with error bounds `ε_c = ε_p = 0` (perfect). The theorem holds for every parameter triple in this range; the listed
native point is `(N1, e2, e3) = (44408921, 25, 26)` (§6).

## 1. The scheme

**Database as a cube.** The database `x ∈ {0,1}^{n0}` is viewed as an array `x[a][b][c]`, `a ∈ [N1]`, `b ∈ [N2]`,
`c ∈ [N3]`, with `x[a][b][c] = x_t` for `t = (a·N2 + b)·N3 + c`. An index `i ∈ [n0]` is given to the client as
`l = e1 + e2 + e3` bits, least significant first (`l = bitlen(n0 − 1)`). Because `N2` and `N3` are powers of two,
its coordinates are read off by wiring: `i3 = ` bits `[0, e3)`, `i2 = ` bits `[e3, e3 + e2)`, `i1 = ` bits
`[e3 + e2, l)`, and `i = (i1·N2 + i2)·N3 + i3`, with `i1 = ⌊i / (N2·N3)⌋ < N1` exactly when `i < n0`.

For `A ⊆ [N1]`, `B ⊆ [N2]`, `C ⊆ [N3]` put `F(A, B, C) = ⊕_{a ∈ A, b ∈ B, c ∈ C} x[a][b][c]`. `F` is F₂-trilinear
in the indicator vectors of `A`, `B`, `C`.

**Data structure and layout.** Each server stores `DS_j = x` (`S_j = n0` bits), bit `t` of `x` at position `t`.
Block `β` holds positions `[β·w, (β+1)·w)`; there are `⌈n0/w⌉` blocks, the last one partial when `w ∤ n0` (at the
listed point `w | n0`). Preprocessing writes `x` and computes nothing (`G_P,j = 0`; storing costs `S_j`, so
`P = n0`).

**Query.** The client draws uniform coins `S1 ∈ {0,1}^{N1}`, `S2 ∈ {0,1}^{N2}`, `S3 ∈ {0,1}^{N3}` (`K` coins) and
computes the one-hot vectors `E_1 = e_{i1} ∈ {0,1}^{N1}`, `E_2 = e_{i2}`, `E_3 = e_{i3}`. It sends

    q_1 = (S1, S2, S3)                          to server 1,
    q_2 = (S1 ⊕ E_1, S2 ⊕ E_2, S3 ⊕ E_3)          to server 2,

and keeps `(E_1, E_2, E_3)` as its state. Each query has `C_q,j = K` bits.

**Answer.** A server receiving `(T1, T2, T3)` returns the three vectors

    y1[a] = F({a}, T2, T3)  (a ∈ [N1]),    y2[b] = F(T1, {b}, T3)  (b ∈ [N2]),    y3[c] = F(T1, T2, {c})  (c ∈ [N3]),

`C_a,j = K` bits. Write `y^1` for server 1's answer and `y^2` for server 2's.

**Reconstruction.** The client outputs

    out = ⊕_{d=1..3} ⊕_{j ∈ [N_d]} E_d[j] ∧ (y^1_d[j] ⊕ y^2_d[j])  =  ⊕_d (y^1_d[i_d] ⊕ y^2_d[i_d]).

## 2. Correctness

Fix `x`, `i` and the coins; write `e_1 = E_1`, `e_2 = E_2`, `e_3 = E_3` (unit vectors at `i1`, `i2`, `i3`) and use
trilinearity of `F` over F₂ in the indicator vectors, so that `F(e_1, e_2, e_3) = x[i1][i2][i3] = x_i`.

* Direction 1: `y^1_1[i1] = F(e_1, S2, S3)` and
  `y^2_1[i1] = F(e_1, S2 ⊕ e_2, S3 ⊕ e_3) = F(e_1,S2,S3) ⊕ F(e_1,e_2,S3) ⊕ F(e_1,S2,e_3) ⊕ x_i`, so
  `ρ_1 := y^1_1[i1] ⊕ y^2_1[i1] = F(e_1,e_2,S3) ⊕ F(e_1,S2,e_3) ⊕ x_i`.
* Direction 2, in the same way: `ρ_2 := y^1_2[i2] ⊕ y^2_2[i2] = F(e_1,e_2,S3) ⊕ F(S1,e_2,e_3) ⊕ x_i`.
* Direction 3: `ρ_3 := y^1_3[i3] ⊕ y^2_3[i3] = F(e_1,S2,e_3) ⊕ F(S1,e_2,e_3) ⊕ x_i`.

Each cross term appears exactly twice, so `out = ρ_1 ⊕ ρ_2 ⊕ ρ_3 = x_i ⊕ x_i ⊕ x_i = x_i`. This holds for every
database, every index `i < n0` and every coin string: `ε_c = 0`. (This is the covering-code argument: the 8 vertices
of the cube spanned by `S` and `S ⊕ e` are the radius-1 balls around `000` (server 1) and `111` (server 2); each
server's "base" term `F(T1, T2, T3)` is counted an even number of times and is therefore not sent.)

## 3. Circuits and exact gate counts

Gates are arbitrary two-input Boolean functions, cost 1 each; wiring, fan-out and constants are free. A negation is
never a separate gate: it is absorbed into the truth table of the consuming two-input gate (`costs.py`, `Circuit.gate`,
represents wires as literals `(node, polarity)`). Identical gates are merged. Every count below is the number of gates
of the circuit built by `costs.py`, and `small_case_test()` asserts that each built circuit has exactly the closed-form
number of gates and that every gate is reachable from an output.

### 3.1 One-hot decoders

**Full decoder.** `full_decoder(bits)` on `e` bits returns the `2^e` lines `ℓ_j = [int(bits) = j]`:

    full_decoder(b_0..b_{e−1}):
      if e = 1: return (¬b_0, b_0)                        -- literals, no gate
      a = ⌈e/2⌉;  lo = full_decoder(b_0..b_{a−1});  hi = full_decoder(b_a..b_{e−1})
      return ( AND(lo[j mod 2^a], hi[⌊j/2^a⌋])  for j in [2^e] )

It has `T(e)` gates: `2^e` top ANDs plus the two sub-decoders (all lines of both are used: line `j` with
`j mod 2^a = u`, `⌊j/2^a⌋ = v` exists for every pair `(u, v)`).

**Pruned decoder.** `decoder(bits, N)` with `e = bitlen(N − 1)` bits returns lines `ℓ_j`, `j ∈ [N]`, which equal
`[int(bits) = j]` on every *valid* input `int(bits) < N` (inputs `≥ N` never occur):

    decoder(bits, N):
      if N = 2^e: return full_decoder(bits)
      a = ⌈e/2⌉;  H = ⌊(N−1)/2^a⌋;  r = (N−1) mod 2^a
      lo = full_decoder(b_0..b_{a−1});   hi = decoder(b_a..b_{e−1}, H + 1)
      for j in [N], with u = j mod 2^a, v = ⌊j/2^a⌋:
        if v = H and r = 0:              ℓ_j = hi[v]          -- "lo forced": wire, no gate
        elif H = 1 and v = 0 and u > r:  ℓ_j = lo[u]          -- "hi forced": wire, no gate
        else:                            ℓ_j = AND(lo[u], hi[v])

*Function.* On a valid input with high part `v' = int(b_a..b_{e−1})` and low part `u' = int(b_0..b_{a−1})`, we have
`v' ≤ H`, and `v' = H` implies `u' ≤ r`. If `v = H` and `r = 0`, then `hi[H] = 1` forces `u' = 0 = u`, so
`ℓ_j = hi[v] = [input = j]`. If `H = 1`, `v = 0` and `u > r`, then `lo[u] = 1` means `u' = u > r`, which forces
`v' = 0 = v`, so `ℓ_j = lo[u] = [input = j]`. Otherwise `ℓ_j = lo[u] ∧ hi[v] = [input = j]`. The hi sub-decoder is
valid on its inputs because every valid input has `v' < H + 1`; the lo decoder is a full decoder.

*Count.* The two "forced" cases cover `[r = 0]` lines (`j = H·2^a`) and, when `H = 1`, the `2^a − 1 − r` lines
`u ∈ (r, 2^a)`, `v = 0`; they never coincide (the first has `v = H ≥ 1`, the second `v = 0`). Every other line is a
fresh AND gate (distinct `(u, v)` pairs give distinct gates). Every line of `lo` is used (row `v = 0` contains all
`u ∈ [2^a]`, since `N > 2^a·H ≥ 2^a`), and every line of `hi` is used (column `u = 0` gives `j = v·2^a < N` for every
`v ≤ H`). Hence `decoder` has exactly `Dec(e, N)` gates, all reachable from its lines.

**Lemma D (irredundancy).** For every gate `g` of `decoder(bits, N)` and every replacement of `g` by
`0, 1, a, ¬a, b, ¬b` (its own operands, possibly negated), there is a valid input on which some line `ℓ_j` changes.
*Proof* by induction on `e`. A top AND `ℓ_j = lo[u] ∧ hi[v]` is 1 only on input `j`. Replacement by `0`, by `¬lo[u]`
or by `¬hi[v]` gives 0 on input `j`; replacement by `1` differs on any other valid input (`N ≥ 2`). Replacement by
`lo[u]` differs on a valid input with low part `u` and high part `≠ v`, which exists because the line is not
"hi forced": if `u ≤ r`, use high part `H`, or `0` when `v = H` (`H ≥ 1`); if `u > r`, then `H ≥ 2` (else the line
would be forced) and any high part in `[0, H) \ {v}` works. Replacement by `hi[v]` differs on a valid input with high
part `v` and low part `≠ u`, which exists because the line is not "lo forced": for `v < H` all `2^a ≥ 2` low parts are
valid; for `v = H`, `r ≥ 1`. A gate inside `lo` or `hi`: by induction (the full decoder is the case `N = 2^e`, where no
line is forced) some line of that sub-decoder changes on some valid sub-input. A change of `lo[u]` at low value `u'` is
visible at input `u'` (high part 0, valid since `N > 2^a`) on line `j = u` (row `v = 0`), which is `lo[u] ∧ hi[0]`
with `hi[0] = 1` there, or the wire `lo[u]` itself. A change of `hi[v]` at high value `v' ≤ H` is visible at input
`v'·2^a` (valid) on line `j = v·2^a` (column `u = 0`), which is `lo[0] ∧ hi[v]` with `lo[0] = 1` there, or the wire
`hi[v]` itself (column 0 is never "hi forced" since `u = 0 ≤ r`). ∎

`small_case_test()` (`decoder_test`) checks, for **every** range `2 ≤ N ≤ 2^e` with `e ≤ 8` (all split shapes and all
three line kinds occur there), that the built pruned decoder has `Dec(e, N)` gates, that each line equals
`[input = j]` on every valid input, and that every single-gate replacement changes some line on some valid input
(248,376 replacements witnessed).

### 3.2 Query circuit: `G_Q = Dec(e1, N1) + T(e2) + T(e3) + K`

Inputs: the `l` index bits and the `K` coins. The circuit computes `E_1 = decoder(i1 bits, N1)`,
`E_2 = full_decoder(i2 bits)`, `E_3 = full_decoder(i3 bits)` (the index bits are partitioned, so the three decoders
share no gate), and the `K` output gates `q_2[d][j] = XOR(S_d[j], E_d[j])`. `q_1 = (S1, S2, S3)` is wiring, and the
state `(E_1, E_2, E_3)` is the decoders' lines. Total `Dec(e1, N1) + T(e2) + T(e3) + K`. When `N_d = 2` the decoder
is the literal pair `(¬b, b)`, and the XOR gates absorb the negation. Since `i < n0`, the input of the `N1`-decoder
is valid (`i1 < N1`), and the `N2`-, `N3`-decoders see all values.

### 3.3 Answer circuit: `G_A,j = 4·n0 + 4·N1·N2 − N1 − N2 − N3`, `R_j = B_j = ⌈n0/w⌉`, `U_j = n0`

The server reads every block once: read node `β ∈ [⌈n0/w⌉]` at the constant address `β` (constants are free), whose
output wires are the stored bits `x_t`, `t ∈ [β·w, min((β+1)·w, n0))`. Then (`build_answer`):

1. `v[a][b] = ⊕_{c ∈ [N3]} (T3[c] ∧ x[a][b][c])` for all `(a, b)`: `N1·N2·(2·N3 − 1)` gates (an AND per term and a
   chain of `N3 − 1` XORs).
2. `M[a][b] = T1[a] ∧ T2[b]`: `N1·N2` gates.
3. `y3[c] = ⊕_{(a,b)} (M[a][b] ∧ x[a][b][c])`: `N3·(2·N1·N2 − 1)` gates.
4. `y1[a] = ⊕_b (T2[b] ∧ v[a][b])`: `N1·(2·N2 − 1)` gates; `y2[b] = ⊕_a (T1[a] ∧ v[a][b])`: `N2·(2·N1 − 1)` gates.

Indeed `y1[a] = ⊕_b T2[b] ⊕_c T3[c] x[a][b][c] = F({a}, T2, T3)`, `y2[b] = F(T1, {b}, T3)` and
`y3[c] = F(T1, T2, {c})`. All these gates are distinct (each has its own operand pair), so

    G_A,j = N1N2(2N3 − 1) + N1N2 + N3(2N1N2 − 1) + N1(2N2 − 1) + N2(2N1 − 1) = 4·n0 + 4·N1·N2 − N1 − N2 − N3.

There are `⌈n0/w⌉` read nodes at distinct constant addresses (`R_j = B_j = ⌈n0/w⌉`), and each of the `n0` stored
bits feeds an AND of step 1 (`U_j = n0`; a partial last block has no positions beyond `n0 − 1`).

### 3.4 Reconstruction circuit: `G_R = 3·K − 1`

Inputs: the state `E_1, E_2, E_3` and the two answers. For each `d` and `j ∈ [N_d]`: `z_{d,j} = XOR(y^1_d[j], y^2_d[j])`
and `p_{d,j} = AND(E_d[j], z_{d,j})` (`2·K` gates). Each direction's `N_d` terms are XORed in a chain (`N_d − 1`
gates), and the three direction sums are joined by two XORs; in total `K − 1` XORs. Total `3·K − 1`. The output is
`⊕_d ⊕_j E_d[j](y^1_d[j] ⊕ y^2_d[j]) = ⊕_d ρ_d = x_i`, since `E_d` is one-hot.

## 4. Privacy

Server 1 receives `(S1, S2, S3)`, uniform on `{0,1}^K` whatever `i`. Server 2 receives `(S1 ⊕ E_1, S2 ⊕ E_2,
S3 ⊕ E_3)`: for each fixed `i` this is a uniform `K`-bit string XORed with a fixed string, hence uniform. A server's
structure is `x`, it has no coins, its reads are at constant addresses and its answer is a function of `x` and the
query. So each server's view has the same distribution for every index: `ε_p = 0`.

## 5. No padding

1. **Stored bits.** Every stored bit `x_t` is read (all blocks are read on every execution) and feeds an AND gate of
   step 1. There are no headers, gaps or copies; `S_j = U_j = n0`.
2. **Message bits.** Each query bit feeds a gate (`T1[a]` feeds `M[a][b]`, `T2[b]` feeds `M` and step 4, `T3[c]`
   feeds step 1), and no query bit equals another bit of the same query on every execution (each server's query is
   uniform on `{0,1}^K`). The client uses `y_d[j]` on every execution with `i_d = j`; no answer bit equals another
   answer bit on every execution (for instance with `T1 = T2 = T3 = 1…1` and a database with a single 1 at
   `x[a][b][c]`, exactly the answer bits `y1[a]`, `y2[b]`, `y3[c]` are 1).
3. **Removable gates (output-level).** *Principle.* Let `g = f(u, v)` be a gate (AND or XOR on its two operand
   literals). Suppose a family of valid executions, parametrised by two free bits `p, q`, makes `(u, v)` take all four
   values (or, for the reconstruction chains below, all three values that occur), while some output equals
   `g ⊕ κ` with `κ` independent of `p, q`. Every replacement in `{0, 1, u, ¬u, v, ¬v}` is a different function of
   `(u, v)` on those values than `f`, so it changes that output on one member of the family. All valid query values
   occur (each server's query is uniform on `{0,1}^K`, §4), and every database is valid. We exhibit the family for
   each gate; unlisted query bits are 0 and unlisted database bits are 0.
   * Query, decoder gates: Lemma D (§3.1) gives a valid index on which a decoder line `E_d[j]` changes; that line is
     an operand of the output `q_2[d][j] = S_d[j] ⊕ E_d[j]`, which then changes. Query XOR `q_2[d][j]`: `u = S_d[j]`
     (a free coin), `v = E_d[j]` (index with `i_d = j` or `≠ j`), output `q_2[d][j] = g`.
   * Answer, step 1, `g = T3[c] ∧ x[a][b][c]`: `T3[c] = p`, `x[a][b][c] = q`, `T2[b] = 1`; output `y1[a] = g`.
     Step-1 chain XOR adding the term of `c = k ≥ 1`: `T3 = 1…1`, `T2[b] = 1`, `x[a][b][0] = p`, `x[a][b][k] = q`;
     then `u = p`, `v = q` and `y1[a] = g`.
   * Step 2, `g = M[a][b] = T1[a] ∧ T2[b]`: `T1[a] = p`, `T2[b] = q`, `x[a][b][0] = 1`; output `y3[0] = g`.
   * Step 3, `g = M[a][b] ∧ x[a][b][c]`: `T1[a] = 1`, `T2[b] = p`, `x[a][b][c] = q`; `y3[c] = g`. Step-3 chain XOR
     adding the term of pair `(a, b)` (not the first pair `(a0, b0)` in chain order): `T1 = T2 = 1…1`,
     `x[a0][b0][c] = p`, `x[a][b][c] = q`; `y3[c] = g`.
   * Step 4, `g = T2[b] ∧ v[a][b]`: `T3[0] = 1`, `T2[b] = p`, `x[a][b][0] = q` (so `v[a][b] = q`); `y1[a] = g`.
     Its chain XOR adding `b = k ≥ 1`: `T3[0] = 1`, `T2 = 1…1`, `x[a][0][0] = p`, `x[a][k][0] = q`; `y1[a] = g`.
     The `y2` gates are symmetric (`T1` in place of `T2`, output `y2[b]`).
   * Reconstruction. Its output equals `x_i` on every valid execution (§2), and a replaced gate changes it to
     `x_i ⊕ (g' ⊕ g)` where `g'` is the replaced value, because every gate of the reconstruction circuit reaches the
     output through XORs only, except the `z` gates, which pass through `p = E_d[j] ∧ z`. Fix `d = 1` (the other
     directions are symmetric) and `j ∈ [N1]`; pick `b0 ≠ i2`, `c0 ≠ i3` and coins `S2 = e_{b0}`, `S3 = e_{c0}`.
     Then `y^1_1[j] = x[j][b0][c0]` and `y^2_1[j] = x[j][b0][c0] ⊕ x[j][b0][i3] ⊕ x[j][i2][c0] ⊕ x[j][i2][i3]`.
     - `z = y^1_1[j] ⊕ y^2_1[j]` with `i1 = j`: `x[j][b0][c0] = p`, `x[j][i2][c0] = q` give `(u, v) = (p, p ⊕ q)`,
       all four values, with `E_1[j] = 1` passing `z` to the output.
     - `p = E_1[j] ∧ z`: `E_1[j] = 1` (`i1 = j`) or `0` (`i1 ≠ j`, possible as `N1 ≥ 2`), and `z = x[j][i2][i3]`
       (with the coins above and only that database bit possibly set) free; all four values occur.
     - Chain XOR `acc ⊕ p_{d,k}` within direction `d`: since `E_d` is one-hot, at most one of `acc`, `p_{d,k}` is 1;
       the three values `(0,0)`, `(1,0)`, `(0,1)` occur (choose `i_d < k`, `= k`, and `z = 1` or `0` as above), and
       each of `0, 1, u, ¬u, v, ¬v` differs from XOR on one of these three values.
     - The two XORs joining the three directions, `g1 = ρ_1 ⊕ ρ_2` and `g2 = g1 ⊕ ρ_3`, where
       `ρ_d = y^1_d[i_d] ⊕ y^2_d[i_d]`. With coins `S1 = e_{a0}` (`a0 ≠ i1`), `S2 = e_{b0}`, `S3 = e_{c0}`, the identities
       of §2 give `ρ_1 = α ⊕ β ⊕ x_i`, `ρ_2 = α ⊕ γ ⊕ x_i`, `ρ_3 = β ⊕ γ ⊕ x_i` with `α = x[i1][i2][c0]`,
       `β = x[i1][b0][i3]`, `γ = x[a0][i2][i3]`, three free database bits distinct from `x_i`. For `g1`,
       `(ρ_1, ρ_2)` takes all four values (`x_i = 0`, `α, β, γ` free). For `g2`, `u = g1 = β ⊕ γ` is free and
       `v = ρ_3 = u ⊕ x_i`, so `(u, v)` takes all four values as `x_i` varies.
   Every single-gate replacement in every circuit is moreover machine-checked at small parameters (§7): it changes the
   protocol's final output on some valid execution (11,196 replacements witnessed), and Lemma D is checked for all
   pruned decoders with `e ≤ 8`.
   *Reads.* Each read node fetches a different block whose bits feed step-1 ANDs; replacing a read's output wire by a
   constant or another wire changes `y1` for a database and query as in step 1.
4. **Static duplicate reads.** The read addresses are the distinct constants `0, …, ⌈n0/w⌉ − 1`.
5. **Error or leakage subcircuits.** None; the scheme is perfect.

## 6. The cost theorem of Part I and its native point

Collecting §3, each server has `S_j = U_j = n0`, `R_j = B_j = ⌈n0/w⌉`, `G_A,j = 4n0 + 4N1N2 − N1 − N2 − N3`,
`G_P,j = 0`, `C_q,j = C_a,j = K`; the client has `G_Q = Dec(e1, N1) + T(e2) + T(e3) + K` and `G_R = 3K − 1`. Both
servers are identical, so each maximum in the scored costs is that server's value. `costs.py` evaluates exactly these
expressions (`point(N1, e2, e3)` with `GA_formula`, `GQ_formula`, `GR_formula`, `dec_count`, `T`) and nothing else.

**Native point** `cube_44408921_25_26`: `N1 = 44,408,921`, `N2 = 2^25`, `N3 = 2^26`, `e1 = 26`,
`n0 = 44408921·2^51 = 100,000,000,033,762,897,297,408 ≥ 10^23` (the smallest `N1` with `N1·2^51 ≥ 10^23`),
`K = 145,072,217`.

| Quantity | Value |
|---|---|
| `S_j = U_j` | 100000000033762897297408 |
| `R_j = B_j = n0/w` | 3051757813530361856 |
| `G_A,j` | 400000006095515923668903 |
| `G_P,j` | 0 |
| `C_q,j = C_a,j` | 145072217 |
| `G_Q` | 290188131 |
| `G_R` | 435216650 |

Decoder detail: `Dec(26, N1)`: `a = 13`, `H = 5421`, `r = 88`, no forced line, so `Dec(26, N1) = N1 + T(13) +
Dec(13, 5422)`; `Dec(13, 5422) = 5422 + T(7) + Dec(6, 43)` (`H = 42`, `r = 45`); `Dec(6, 43) = 43 + T(3) + Dec(3, 6)`
(`H = 5`, `r = 2`); `Dec(3, 6) = 6 − 2 + T(2) + Dec(1, 2)` (`H = 1`, `r = 1`: the two "hi forced" lines `j = 2, 3`),
with `T(2) = 4`, `T(3) = 12`, `T(7) = 164`, `T(13) = 8,444`, `Dec(1, 2) = T(1) = 0`. So `Dec(3, 6) = 8`,
`Dec(6, 43) = 63`, `Dec(13, 5422) = 5,649`, `Dec(26, N1) = 44,408,921 + 8,444 + 5,649 = 44,423,014`;
`T(25) = 33,567,148`, `T(26) = 67,125,752`; `G_Q = 44,423,014 + 33,567,148 + 67,125,752 + 145,072,217 = 290,188,131`.

**Scored costs at `n = 10^23`.** `n0 ≥ n`, so the board pads the point to `n` (rules §5.1; costs unchanged):

    W = 32768·3051757813530361856 + 400000006095515923668903 = 500,000,006,129,278,820,966,311
    S = 100,000,000,033,762,897,297,408          (n ≤ S ≤ 1000n)
    C = 2·145,072,217 = 290,144,434
    L = 290,188,131 + 435,216,650 = 725,404,781
    P = 100,000,000,033,762,897,297,408

The protected checker `depir_point` reproduces these five integers from the declared point (conversion `pad`). No
direct sums are nominated.

## 7. Cost script and small-case tests

`costs.py` (standard library only, exact integers, deterministic) exposes `native_points()`, `small_case_test()` and
the JSON entrypoint (`{"mode": "size", "k": 23}`, `{"mode": "small_case_test"}`). The test runs the same builders
(`decoder`, `full_decoder`, `build_query`, `build_answer`, `build_reconstruct`) that define the counted circuits:

* **Counts.** For 18 parameter triples (including non-powers of two `N1 ∈ {3, 5, 6, 7, 9, 13, 17, 25, 44, 100}`),
  the built query, answer and reconstruction circuits have exactly the closed-form `G_Q`, `G_A`, `G_R` gates, and
  every gate is reachable from an output.
* **Decoders.** Every pruned decoder with `e ≤ 8` (§3.1): count, function on every valid input, Lemma D.
* **Query circuit, every input.** In the 7 protocol cases below, the query circuit's outputs are compared with the
  definition on every index and coin string: `E_d = e_{i_d}`, `q_1 = S`, `q_2 = S ⊕ E`.
* **Protocol, every input.** For `(N1, e2, e3) ∈ {(2,1,1), (3,1,1)}` every database (`2^8` and `2^12` of them), and
  for `(5,1,1), (6,1,1), (7,1,1), (3,2,1), (2,2,2)` 64 pseudo-random databases each: the composed protocol (query
  circuit → both answer circuits → reconstruction circuit, bit-sliced over all executions) outputs `x_i` for
  **every** index `i < n0` and **every** coin string (15,204,352 executions in total).
* **Single-gate replacements.** In each of these 7 cases, every gate of the query circuit, of server 1's answer
  circuit, of server 2's answer circuit and of the reconstruction circuit is replaced by `0, 1, a, ¬a, b, ¬b` in
  turn, and an execution (database, index, coins) on which the protocol's output changes is found (11,196
  replacements).

The test runs in about 20 s. The small cases exercise every branch of the builders that the listed point uses: the
pruned decoder with both kinds of forced lines and with non-forced lines, the full decoder recursion, and the
`N_d = 2` literal decoders.


# Part II — Two-dimensional subset tables (Theorem II)

Part II keeps the query circuit, the reconstruction circuit and the answer vectors `y1, y2, y3` of Part I. Only each
server's data structure and answer circuit change. For each direction `d`, the server precomputes, for every pair of
chunks on the two other axes and every pair of subsets of those chunks, the XOR of the selected sub-rectangle of
slices, as an `N_d`-bit vector. Then `y_d` is the XOR of one read entry per chunk pair, and no AND gates are needed.

## II.0 Theorem II

**Axes and partitions.** The axes are `0 (a), 1 (b), 2 (c)`, with lengths `N_0 = N1`, `N_1 = N2`, `N_2 = N3`. For
direction `d`, the two other axes are `(d1, d2) = (1, 2), (0, 2), (0, 1)` for `d = 0, 1, 2`. Direction `d` is answer
vector `y_{d+1}`, indexed by axis `d`.

Each axis `x` carries a partition of `[N_x]` into consecutive *chunks*. It is given by a triple
`(k_hi, n_hi, k_lo)` of integers with `k_hi, k_lo ≥ 1`, `n_hi ≥ 0` and `n_hi·k_hi ≤ N_x`: first `n_hi` chunks of size
`k_hi`, then `⌊ρ/k_lo⌋` chunks of size `k_lo`, then one chunk of size `ρ mod k_lo` if that is nonzero, where
`ρ = N_x − n_hi·k_hi`. A plain integer `k` means `(k, 0, k)`. (`axis_chunks`, `axis_counts` in `costs.py`.) For axis
`x`, with chunk sizes `κ` running over its chunks, put

    m_x = number of chunks,      Pw_x = Σ_chunks 2^κ,      D_x = Σ_chunks (2^κ − κ − 1) = Pw_x − m_x − N_x.

In closed form:
- `m_x = n_hi + ⌈ρ/k_lo⌉`;
- `Pw_x = n_hi·2^{k_hi} + ⌊ρ/k_lo⌋·2^{k_lo} + [ρ mod k_lo > 0]·2^{ρ mod k_lo}`.

**Theorem II.** Let `N1, e2, e3, N2, N3, e1, n0, K` be as in Theorem I with `w | N1`, `w | N2`, `w | N3`, and give
each axis a partition as above. There is a two-server PIR scheme for databases of `n0` bits, with perfect
correctness and perfect one-server privacy, whose circuits have, for each server `j ∈ {1, 2}` (identical servers),

| Quantity | Value |
|---|---|
| `S_j` | `Σ_{d=0..2} Pw_{d1}·Pw_{d2}·N_d` |
| `R_j = B_j` | `Σ_d m_{d1}·m_{d2}·N_d / w` |
| `U_j` | `w·R_j` |
| `G_A,j` | `Σ_d (m_{d1}·m_{d2} − 1)·N_d` |
| `G_P,j` | `Σ_{x=0..2} (n0/N_x)·D_x  +  Σ_d D_{d1}·D_{d2}·N_d` |
| `C_q,j = C_a,j` | `K` |

and for the client `G_Q = Dec(e1, N1) + T(e2) + T(e3) + K` and `G_R = 3K − 1` (Part I §3.2 and §3.4). Hence
`W = w·R_j + G_A,j`, `S = S_j`, `C = 2K`, `L = G_Q + G_R` and `P = S_j + G_P,j`, with `ε_c = ε_p = 0`.
`costs.py` evaluates exactly these expressions (`t2_quantities`, `t2_point`).

## II.1 Data structure, layout and preprocessing

**Entries.** Take a direction `d`, a chunk `[s1, s1 + z1)` of axis `d1`, a chunk `[s2, s2 + z2)` of axis `d2`, and
patterns `p1 ∈ {0,1}^{z1}`, `p2 ∈ {0,1}^{z2}`. The entry is the `N_d`-bit vector

    Ent[j] = ⊕_{t1 < z1, p1_{t1} = 1} ⊕_{t2 < z2, p2_{t2} = 1} x⟨d = j, d1 = s1 + t1, d2 = s2 + t2⟩,    j ∈ [N_d],

where `x⟨…⟩` is the cube bit with those three coordinates. Each triple (direction, chunk of `d1`, chunk of `d2`)
is a *region*. It holds `2^{z1+z2}` entries, indexed by `P = p1 + 2^{z1}·p2`, and has `2^{z1+z2}·N_d/w` blocks.

**Layout** (`t2_layout`). Regions are placed one after another, in order of non-increasing `z1 + z2`, with ties
broken by `d`, then the chunk of `d1`, then the chunk of `d2`. Bit `j` of entry `P` of a region with base block `β`
lies in block `β + ⌊j/w⌋·2^{z1+z2} + P`, at offset `j mod w`.
- *No gaps.* Within a region, `(⌊j/w⌋, P) ↦ ⌊j/w⌋·2^{z1+z2} + P` is a bijection onto the region's blocks (since
  `w | N_d`), and regions are consecutive. So the layout is a bijection onto `[0, S_j)`, and
  `S_j = Σ_regions 2^{z1+z2}·N_d = Σ_d Pw_{d1}·Pw_{d2}·N_d`.
- *Alignment.* Every earlier region has `z1' + z2' ≥ z1 + z2`. Its block count `2^{z1'+z2'}·N_{d'}/w` is therefore a
  multiple of `2^{z1+z2}`, and hence so is every base `β`. A read address `β + t·2^{z1+z2} + P` therefore has `P` as
  its low `z1 + z2` bits and the constant `β/2^{z1+z2} + t` as its high bits.

**Preprocessing** (`build_preprocess_t2`). For each region and offset `j`, the entry for `(p1, p2)` is:
- the constant 0 if `p1 = 0` or `p2 = 0`;
- the database bit itself if both are single bits, with no gate;
- if `p2` has at least 2 bits: `XOR(entry(p1, p2 ⊕ 2^{h2}), entry(p1, 2^{h2}))`, where `h2` is the highest bit of
  `p2`;
- otherwise (`p2` a single bit, `p1` with at least 2 bits): `XOR(entry(p1 ⊕ 2^{h1}, p2), entry(2^{h1}, p2))`.

Entries with `p2` a single bit are computed first. Each nonzero, non-singleton entry costs one XOR. Identical gates
merge, and two kinds of gates arise.

1. *1-D subset sums* (exactly one of `p1, p2` is a single bit): the XOR of a subset (size ≥ 2) of one chunk of one
   axis `x`, with the other two coordinates fixed. In both tables that chunk axis `x`, the same partition of `x`
   gives, for every value of the other two coordinates, exactly the same recursion (remove the highest selected
   element). The two tables therefore build the same gates, and each is counted once.
   - Per chunk of size `κ` and fixed other coordinates, there are `2^κ − 1 − κ` such sums.
   - The other two coordinates take `n0/N_x` values, so this kind contributes `Σ_x (n0/N_x)·D_x`.
2. *2-D subset sums* (both `p1, p2` have at least 2 bits): `(2^{z1} − 1 − z1)(2^{z2} − 1 − z2)` per region and
   offset, so `Σ_d N_d·D_{d1}·D_{d2}` in total.
   - These XOR a rectangle with both sides at least 2 in the plane `(d1, d2)`, at a fixed coordinate `d`.
   - Their operand pairs differ from those of every other gate, so no two of them merge.

Each gate computes a distinct nonconstant XOR of at least two database bits, equal to neither operand. Hence
`G_P,j = Σ_x (n0/N_x)·D_x + Σ_d D_{d1}·D_{d2}·N_d`, and writing the structure costs `S_j`.

## II.2 Answer circuit

**Reads.** For each region (direction `d`, chunks `[s1, s1+z1)` of `d1` and `[s2, s2+z2)` of `d2`) and each
`t ∈ [N_d/w]`, there is one read node. Its address is the constant high part `β/2^{z1+z2} + t`, with the pattern
`(T_{d1}[s1], …, T_{d1}[s1+z1−1], T_{d2}[s2], …, T_{d2}[s2+z2−1])` (LSB first) as its low bits. This is wiring and
constants, with no gate. The read returns bits `j ∈ [t·w, (t+1)·w)` of the entry selected by the query's patterns on
the two chunks.
- There are `R_j = Σ_d m_{d1}·m_{d2}·N_d/w` read nodes.
- Different read nodes address disjoint block ranges `[β + t·2^{z1+z2}, β + (t+1)·2^{z1+z2})`, so every execution
  reads `R_j` distinct blocks: `B_j = R_j`.

**Gates** (`build_answer_t2`). For each `d` and `j ∈ [N_d]`, `y_d[j]` is the XOR chain, over the `m_{d1}·m_{d2}`
regions of direction `d` in (chunk of `d1`, chunk of `d2`) order, of the read bit at entry offset `j`. That is
`m_{d1}·m_{d2} − 1` gates per `(d, j)`, so `G_A,j = Σ_d (m_{d1} m_{d2} − 1)·N_d`. Since the chunks partition the
axes,

    y_d[j] = ⊕_{regions} ⊕_{t1, t2 selected by T} x⟨d = j, d1 = s1 + t1, d2 = s2 + t2⟩
           = ⊕_{i1 ∈ [N_{d1}], i2 ∈ [N_{d2}]} T_{d1}[i1]·T_{d2}[i2]·x⟨d = j, d1 = i1, d2 = i2⟩,

which is `y1[a] = F({a}, T2, T3)`, `y2[b] = F(T1, {b}, T3)` and `y3[c] = F(T1, T2, {c})`, exactly Part I's answer.
When a direction has a single region, the chain is empty and the read wire is the output.

**Used bits.** Every read wire feeds a chain XOR, or is an output. So `U_j = w·R_j` positions are used on every
execution, which is the worst case.

## II.3 Correctness and privacy

The answers equal Part I's answers for the same query (§II.2), and Part I's query and reconstruction circuits are
unchanged. So Part I §2 gives `out = x_i` on every database, index and coin string: `ε_c = 0`.

Each server's query is uniform on `{0,1}^K` for every index. The structure depends only on `x`, and the server has
no coins. The read addresses are functions of the query, and so is the answer, given the structure. Hence each
server's whole view has the same distribution for every index: `ε_p = 0`.

## II.4 No padding

1. **Stored bits.** Every position is an entry bit (the layout is a bijection). On an execution whose query has
   patterns `(p1, p2)` on the region's two chunks, the bit's block is read and the bit feeds a gate or is an output.
   Every pattern pair occurs, because queries are uniform. This includes the entries with `p1 = 0` or `p2 = 0`, which
   hold zeros. They are read, and feed the chain, exactly on the executions with such patterns, so they are used in
   the sense of rules §4.1 and §5 kind 1. Serving those patterns without them would need address-dependent masking
   gates. There are no alignment gaps.
2. **Message bits.** As in Part I; the formats are identical.
3. **Gates.** We use Part I's principle (§5.3), with unlisted query and database bits set to 0. Take the chain XOR
   that adds region `(r, q)` of direction `d` at offset `j`, and let `(r0, q0)` be the first region of the chain.
   - Put `T_{d1} = 1` at the first element of chunks `r0` and `r`, and `T_{d2} = 1` at the first element of chunks
     `q0` and `q`.
   - Put database bits `x⟨j, s_{r0}, s_{q0}⟩ = p` and `x⟨j, s_r, s_q⟩ = q`.
   - Every region other than `(r0, q0)` and `(r, q)` then reads a zero vector at offset `j`: either its pattern is
     0, or its sub-rectangle contains no set database bit.
   - So the operands are `(p, q)` and `y_d[j] = g`.
4. **Reads.** Take a read wire `ω` (direction `d`, region `(r, q)`, offset `j`) and the query
   `T_{d1} = e_{s_r}`, `T_{d2} = e_{s_q}`, `T_d = 0`. Then `y_d[j] = ω = x⟨j, s_r, s_q⟩`.
   - Under this query, the reads of the other two directions see pattern 0 on their chunks of axis `d`, so they read
     zero vectors.
   - The other reads of direction `d` fetch other entries or other offsets.
   - So no wire other than `ω` and its descendants depends on `x⟨j, s_r, s_q⟩`. Flipping that bit flips `ω` and
     `y_d[j]`, while any constant or non-descendant replacement stays fixed.
   - Hence every replacement changes an output on one of the two databases.
5. **Static duplicate reads.** Different read nodes address disjoint block ranges.
6. **Error or leakage.** None.

The query and reconstruction gates are Part I's circuits, whose arguments use only valid executions and answer
values, and these are the same here.

**Machine checks** (§II.5). Every answer gate of both servers under each of the six replacements, and every read node
with all its wires forced to 0 or to 1, changes the protocol's output on some valid execution.

## II.5 Small-case tests (`t2_small_case_test`)

The tests run the same builders that define the counted circuits (`t2_layout`, `build_preprocess_t2`,
`build_answer_t2`) on the following parameters `(N1, e2, e3, partitions, w)`:
- protocol cases: `(3,1,1,(2,1,2),1)`, `(2,1,1,(1,2,1),2)`, `(4,1,2,(3,2,3),2)`, `(6,1,1,((3,1,2),2,1),1)`,
  `(4,2,2,(3,(2,1,1),(3,1,2)),4)`, `(5,2,1,(5,4,2),1)`;
- count-only cases: `(8,3,2,(3,3,2),4)`, `(12,2,3,(5,2,3),4)`, `(8,3,3,(4,3,5),8)`,
  `(8,3,3,((3,2,2),(4,1,3),(5,1,2)),8)`.

These cover three-run partitions (`k_hi` chunks, `k_lo` chunks, a shorter last chunk), single-chunk axes, single-region
tables and `w ∈ {1, 2, 4, 8}`. The tests check:

- **Counts.** The built answer circuit has exactly `G_A,j` gates, all reachable. It has exactly `R_j` read nodes at
  distinct (base, `t`), and every read wire feeds a gate or an output. The preprocessing circuit, with identical
  gates merged, has exactly `G_P,j` gates and `S_j` outputs.
- **Preprocessing.** Its outputs equal the structure defined in §II.1 (computed directly by `t2_structure`) on 4
  pseudo-random databases per case.
- **Protocol.** Every database for the first two cases, and 32 pseudo-random databases for the others, with
  bit-sliced reads that select each read's block from the pattern bits on each execution. On every index and every
  coin string, the protocol outputs `x_i`, and both servers' answers equal the definition `F`.
- **Replacements.** Every answer gate of server 1 and server 2 under all six replacements, and every read with its
  wires forced to 0 or to 1, changes the protocol's output on some valid execution.

The Part II tests take about 23 s, and the whole `small_case_test` about 45 s.

# Part III — Native points and scores at n = 10^23

`costs.py` lists two native points; no direct sums are nominated. Both are padded to `n = 10^23` (rules §5.1).

| Point | Theorem | Parameters |
|---|---|---|
| `cube_44408921_25_26` | I | `N1 = 44,408,921`, `e2 = 25`, `e3 = 26` |
| `cube2d_44433408_25_26_k7_7_7h9461292l6` | II | `N1 = 1356·2^15 = 44,433,408`, `e2 = 25`, `e3 = 26`; partitions `a: 7`, `b: 7`, `c: (7, 9461292, 6)` |

**Point `cube2d_44433408_25_26_k7_7_7h9461292l6`.**
- `w = 2^15` divides `N1 = 1356·2^15`, `N2 = 2^25` and `N3 = 2^26`.
- `n0 = 1356·2^66 = 100,055,139,855,800,607,965,184 ≥ 10^23`, and `K = 145,096,704`.
- *Axis a:* `N1 = 7·6,347,629 + 5`, so `m_a = 6,347,630`, `Pw_a = 812,496,544`, `D_a = 761,715,506`.
- *Axis b:* `2^25 = 7·4,793,490 + 2`, so `m_b = 4,793,491`, `Pw_b = 613,566,724`, `D_b = 575,218,801`.
- *Axis c:* 9,461,292 chunks of 7, then `ρ = 879,820 = 6·146,636 + 4`, so `m_c = 9,607,929`,
  `Pw_c = 1,220,430,096`, `D_c = 1,143,713,303`.
- *Decoder:* `Dec(26, N1) = N1 + T(13) + Dec(13, 5424) = 44,433,408 + 8,444 + 5,651 = 44,447,503`, with
  `Dec(13, 5424) = 5424 + T(7) + Dec(6, 43) = 5424 + 164 + 63`. No line is forced, because `r = 2^13 − 1`.
- *Client totals:* `G_Q = 44,447,503 + 33,567,148 + 67,125,752 + 145,096,704 = 290,237,107` and
  `G_R = 3K − 1 = 435,290,111`.

| Quantity (each server) | Value |
|---|---|
| `S_j` | 99999997887199744029097984 (`≤ 1000n`) |
| `R_j = B_j` | 187217692274620804 |
| `U_j = w·R_j` | 6134749340454774505472 |
| `G_A,j` | 6134749340454629408768 |
| `G_P,j` | 93003802255981052158410752 |
| `C_q,j = C_a,j` | 145096704 |
| `G_Q`, `G_R` | 290237107, 435290111 |

Scores:

    W = 32768·187217692274620804 + 6134749340454629408768 = 12,269,498,680,909,403,914,240
    S = 99,999,997,887,199,744,029,097,984
    C = 290,193,408
    L = 725,527,218
    P = 99999997887199744029097984 + 93003802255981052158410752 = 193,003,800,143,180,796,187,508,736

**Point `cube_44408921_25_26`** (Part I §6): `W = 500,000,006,129,278,820,966,311`,
`S = P = 100,000,000,033,762,897,297,408`, `C = 290,144,434` and `L = 725,404,781`.

The protected checker `depir_point` reproduces both points' five integers. The headline is the Part II point. Its
`W·C` and `W·L` are about 40 times lower than the Part I point's, which keeps the lowest `C` and `L`.

**Choice of partitions.**
- Up to lower-order terms, `W ≈ 2·n0·Σ_d 1/(k_{d1} k_{d2})` and `S ≈ n0·Σ_d 2^{k_{d1}+k_{d2}}/(k_{d1} k_{d2})`.
- With chunks of 7 on every axis, `S ≈ 1003n`, just over the cap. With `(7, 7, 6)`, `S ≈ 725n`.
- The listed point uses chunks of 7 on axes a and b and the largest number of 7-chunks on axis c (9,461,292; the rest
  are 6-chunks) for which `S ≤ 1000n`.
- An exhaustive search over base sizes 5–8 per axis, with one axis mixing `k` and `k + 1`, found no smaller `W`
  under the cap.

# Relation to published work

- **Source.** B. Chor, O. Goldreich, E. Kushilevitz, M. Sudan, *Private Information Retrieval*, FOCS 1995 / J. ACM 45
  (1998): the two-server scheme with communication `O(n^{1/3})` obtained by embedding the database in a
  3-dimensional cube and letting each of two servers emulate the four servers of the radius-1 ball around its
  codeword of the covering code `{000, 111}`. The cancellation of each server's "base" bit (each server sends only
  the `K` bits `y1, y2, y3`) is the standard optimisation of that construction.
- **What is new here.** The explicit circuits with exact gate counts (a pruned decoder for a non-power-of-two side,
  whose forced lines are wires, with an irredundancy lemma; an answer circuit whose contraction `v` serves two
  directions), the exact cost theorem for every `(N1, e2, e3)`, the choice of a non-power-of-two side so that `n0`
  exceeds `10^23` by only `3.4·10^{-10}` relative, and the small-case machine checks.
- **Context on this board.** The finite-difference schemes (starter) have `C` and `L` near `10^17`; this scheme
  trades server work (`W ≈ 5n`, a linear scan) for `C ≈ 2.9·10^8` and `L ≈ 7.3·10^8`, so it improves the `C`, `L`,
  `C·L`, `W·C` and `W·L` regimes by many orders of magnitude, while its `W`, `S` and `P` are those of a linear scan.
- **Part II.** Precomputing all subset sums of small blocks is the "method of four Russians" (Arlazarov, Dinic,
  Kronrod, Faradzev, 1970). Trading server preprocessing and storage for server time in CGKS-type PIR goes back to
  Beimel, Ishai and Malkin (*Reducing the servers' computation in private information retrieval: PIR with
  preprocessing*, CRYPTO 2000). New here are:
  - the two-dimensional tables, one per answer direction, which remove all AND gates from the answer;
  - a layout whose read addresses are the query's pattern bits under constant high bits, so no address gates are
    needed;
  - the exact cost theorem for arbitrary three-run axis partitions, including the exact count of preprocessing gates
    shared between tables;
  - the irredundancy arguments, including for the zero entries;
  - the small-case machine checks.
