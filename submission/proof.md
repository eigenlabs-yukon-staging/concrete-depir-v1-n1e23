# Split full download: two-server PIR at the storage floor `S = n/2`

> Written against `rules.md` revision 6.4, sections 2 to 8. The scheme stores each half of the database on one
> server, downloads both halves, and selects the bit with a decoder-based multiplexer of about `2·n0` gates.
> Every cost below is exact for the circuits described. `costs.py` evaluates the cost theorem (§0) and lists the
> native point (§6); its `small_case_test()` evaluates the reconstruction circuit built by the same builder on every
> valid input at small parameters and runs an exhaustive single-gate replacement (padding kind 3) check.

Notation. `w = 32768` (one block). `ℓ = max(1, ⌈log₂ n0⌉)` is the index width (rules §3, the bit length of
`n0 − 1`). Wires are listed least significant bit first. `[k] = {0, …, k−1}`. A *literal* is a wire or its
negation; a negated literal is never built as a gate, it is absorbed into the 4-bit truth table of the two-input
gate that consumes it (rules §3: a gate is any function of at most two input bits).

## 0. The theorem

**Theorem.** Let `n0 ≥ 2` be even and let `l ≥ 1` be an integer with `2^l | n0`; put `G = n0 / 2^l`. There is a
two-server PIR scheme for databases of `n0` bits, with perfect correctness and perfect one-server privacy, whose
circuits have, for each server `j ∈ {1, 2}`,

| Quantity | Value |
|---|---|
| `S_j` (bits stored) | `n0/2` |
| `R_j` (read nodes) | `⌈n0 / (2w)⌉` |
| `B_j` (distinct blocks read) | `⌈n0 / (2w)⌉` |
| `U_j` (distinct stored bits used) | `n0/2` |
| `G_A,j` (answer gates) | `0` |
| `G_P,j` (preprocessing gates) | `0` |
| `C_q,j`, `C_a,j` (message lengths) | `0`, `n0/2` |

and, for the client,

    G_Q = 0,
    G_R = T(l) + G·(2^(l+1) − 1) + 3·(G − 1),

where `T(1) = 0` and `T(l) = 2^l + T(⌈l/2⌉) + T(⌊l/2⌋)` for `l ≥ 2` (the one-hot decoder of §4.3). Hence

    W = w·⌈n0/(2w)⌉,   S = n0/2,   C = n0/2,   L = T(l) + G·(2^(l+1) − 1) + 3·(G − 1),   P = n0/2,

with error bounds `ε_c = ε_p = 0` (perfect). Equivalently `L = 2·n0 + 2·G − 3 + T(l)`.

All quantities are exact values (not bounds) for the circuits of §4, at every parameter pair in the stated range.

## 1. The scheme

**Database split.** Write `x = x_0 … x_{n0−1}`. Server 1 stores the first half, `DS_1 = x_0 … x_{n0/2 − 1}`;
server 2 stores the second half, `DS_2 = x_{n0/2} … x_{n0−1}`. Bit `t` of `DS_j` sits at position `t` of the
structure, so block `b` of `DS_j` holds positions `[b·w, (b+1)·w)`.

**Query.** The client sends nothing: `q_1` and `q_2` are the empty string (`C_q,j = 0`). It uses no coins.

**Answer.** Server `j` reads blocks `0, 1, …, R_j − 1` (`R_j = ⌈n0/(2w)⌉`) at constant addresses and sends the
`n0/2` stored bits in order: `a_j = DS_j`.

**Reconstruction.** The client receives `a_1 ‖ a_2 = x` (as `n0` wires, in index order) and the index `i ∈ [n0]` on
`ℓ` binary wires, and outputs `x_i` using the circuit of §4.3: the low `l` index bits select a position inside a
group of `2^l` consecutive bits (by a one-hot decoder and an inner product), and the high index bits select the
group (by a multiplexer tree).

## 2. Correctness

The client holds every database bit after the answers arrive, and the reconstruction circuit outputs `x_i` for
every `x` and every `i ∈ [n0]` (proved in §4.3). There are no coins. Correctness is perfect.

## 3. Privacy

Server `j`'s view consists of `DS_j` (a fixed function of the database), its (empty) query and the blocks it reads
and the answer it sends, which are fixed functions of `DS_j`. None of it depends on the index `i`, so for every
database and every two indices the two views are identical: the statistical distance is exactly `0`. Privacy is
perfect.

## 4. Circuits and exact gate counts

A gate is any function of at most two input bits (cost 1); wires, fan-out and constants are free (rules §3).

### 4.1 Preprocessing: `G_P,j = 0`, `S_j = n0/2`

`DS_1` and `DS_2` are the two halves of `x`, written in order: pure wiring. Storing costs 1 per bit, so
`P_j = S_j + G_P,j = n0/2`. There are no alignment gaps (each server stores a single structure).

### 4.2 Answer: `G_A,j = 0`, `R_j = B_j = ⌈n0/(2w)⌉`, `U_j = n0/2`, `C_a,j = n0/2`

Server `j` has `R_j = ⌈S_j / w⌉` read nodes with empty offset and constant bases `0, 1, …, R_j − 1`; every
address lies in `[0, ⌈S_j/w⌉)`. The answer wires are the first `S_j` output wires of the concatenated reads
(positions `0 … S_j − 1`). When `w ∤ S_j`, the positions at or beyond `S_j` in the last block read as constant zeros
(rules §3); they are not stored and are not wired to anything. So the answer has exactly `C_a,j = S_j = n0/2`
bits, the circuit has no gates, the `R_j` addresses are distinct constants (`B_j = R_j`), and each of the `S_j`
stored positions feeds an output wire (`U_j = S_j`).

### 4.3 Reconstruction: `G_R = T(l) + G·(2^(l+1) − 1) + 3·(G − 1)`

Inputs: the index `i` on `ℓ` wires `i_0 … i_{ℓ−1}` and the answers, i.e. `x_0 … x_{n0−1}`. Write
`i = g·2^l + j` with `j = i mod 2^l` (wires `i_0 … i_{l−1}`) and `g = ⌊i / 2^l⌋ ∈ [G]` (wires `i_l, i_{l+1}, …`);
because `2^l` is a power of two this split is wiring. The circuit has three stages.

**(a) One-hot decoder of `j` — `T(l)` gates.** `dec(b_0 … b_{k−1})` returns `2^k` literals `e_u = [int(b) = u]`:

- `k = 1`: `e_0 = ¬b_0`, `e_1 = b_0` (literals, no gate; the negation is absorbed into each consumer's table);
- `k ≥ 2`: with `a = ⌈k/2⌉`, `lo = dec(b_0 … b_{a−1})`, `hi = dec(b_a … b_{k−1})`, set
  `e_u = AND(lo_{u mod 2^a}, hi_{⌊u/2^a⌋})` for every `u ∈ [2^k]` (`2^k` gates).

By induction `e_u = [int(b) = u]`. The `2^k` top-level gates have pairwise different input pairs (the pair
determines `u`), and their two inputs are literals of different nodes (they depend on disjoint index bits), so
none folds or merges; every sub-decoder output feeds at least one of them. Hence `T(1) = 0` and
`T(k) = 2^k + T(⌈k/2⌉) + T(⌊k/2⌋)`. We apply it to `i_0 … i_{l−1}`, obtaining `e_0 … e_{2^l − 1}`.

**(b) Inner product inside each group — `G·(2^(l+1) − 1)` gates.** For every group `g ∈ [G]`:
`y_g = ⊕_{j' ∈ [2^l]} AND(e_{j'}, x_{g·2^l + j'})`, computed as `2^l` ANDs followed by a chain of `2^l − 1` XORs
(`acc ← acc ⊕ term`, in increasing `j'`). Since exactly one `e_{j'}` equals 1 (the one with `j' = j`),
`y_g = x_{g·2^l + j}`. The ANDs have distinct data inputs, and every XOR has a distinct pair of inputs, so nothing
merges or folds: `2^{l+1} − 1` gates per group.

**(c) Multiplexer tree over the groups — `3·(G − 1)` gates.** The `G` values `y_0 … y_{G−1}` are combined level by
level, pairing items `(2q, 2q+1)` at level `h` with `MUX(i_{l+h}; u, v) = u ⊕ (i_{l+h} ∧ (u ⊕ v))` (3 gates:
`d = u ⊕ v`, `m = i_{l+h} ∧ d`, `o = u ⊕ m`), and passing an unpaired last item up unchanged (this is the
challenge's `build_mux_tree` pattern). Each multiplexer reduces the number of items by one, so there are `G − 1`
multiplexers and `3·(G − 1)` gates; their inputs come from disjoint subtrees, so none merges or folds.

*Correctness of the tree.* Invariant: after levels `0 … h−1` the list has `⌈G/2^h⌉` items and, for every valid
`g < G`, item `⌊g/2^h⌋` evaluates to `y_g` when the index lies in group `g`. Base `h = 0` is the definition. Step:
for a pair `(2q, 2q+1)` and a valid `g` with `⌊g/2^{h+1}⌋ = q`, index bit `i_{l+h}` is bit `h` of `g`, so the
multiplexer selects item `⌊g/2^h⌋`. For an unpaired last item `2q` (the count `⌈G/2^h⌉ = 2q + 1` is odd), every
valid `g` with `⌊g/2^{h+1}⌋ = q` has `⌊g/2^h⌋ < 2q + 1`, hence `⌊g/2^h⌋ = 2q`, and passing the item up is
correct. The tree has `⌈log₂ G⌉` levels; since `n0 − 1 = (G − 1)·2^l + (2^l − 1)`, the index has
`ℓ = l + ⌈log₂ G⌉` wires when `G ≥ 2` (and `ℓ = l` when `G = 1`, where the tree is empty), so every level has its
index wire. The single remaining item is `y_g = x_{g·2^l + j} = x_i`.

**Total.** `G_R = T(l) + G·(2^{l+1} − 1) + 3·(G − 1) = 2·n0 + 2·G − 3 + T(l)`, and `G_Q = 0` (there is no query
circuit: the queries are empty and the client draws no coins).

### 4.4 No padding (rules §5)

1. *Stored bits:* every stored bit is wired to an answer output on every execution (§4.2), and every answer bit is
   used by the reconstruction circuit (item 2). There are no headers, copies or gaps.
2. *Message bits:* the queries are empty. Answer bit `x_t` decides the output when `i = t`, so it is not ignored;
   no answer bit equals another answer bit on every execution, since the database is arbitrary.
3. *Removable gates:* every gate of the reconstruction circuit is output-level irredundant against replacement by
   `0`, `1`, either input, or the negation of either input, over the valid inputs (`i ∈ [n0]`, all `x`):
   - *AND `e_{j'} ∧ x_{g·2^l + j'}`:* at `i = g·2^l + j'` the output equals this gate's value `x_i` (all other terms
     of group `g` are 0 and the tree passes `y_g`), so `0`, `1`, `e_{j'}` (`= 1`), `¬e_{j'}` (`= 0`) and `¬x_i`
     are wrong for some `x_i`; replacing it by `x_{g·2^l + j'}` is wrong at `i = g·2^l + j''` (`j'' ≠ j'`, which
     exists as `l ≥ 1`) with `x_{g·2^l + j'} = 1`, `x_i = 0`.
   - *XOR `acc ⊕ term_{j'}` in group `g`:* at `i = g·2^l + j'` we have `acc = 0`, `term = x_i`; at
     `i = g·2^l + j''` with `j'' < j'` we have `acc = x_i`, `term = 0`. Either constant, either input and either
     negated input gives a wrong output for a suitable `x_i` at one of these two indices.
   - *Decoder AND `lo_u ∧ hi_v` (any level):* it equals `[bits = (u, v)]` on its index bits. Replacing it by `0`
     kills the selection for those indices; by `1`, by `lo_u` or by `hi_v`, it becomes 1 also for some index
     whose bits differ in the other half (each half has at least one bit), where two decoder outputs of the group
     are 1 and the output becomes `x_i ⊕ x_{i'}` with `i' ≠ i` in the same group, wrong for `x_{i'} = 1`; by
     `¬lo_u` or `¬hi_v`, it becomes 0 at the indices where it should be 1.
   - *Multiplexer gates `d`, `m`, `o`:* for indices in the `u`-subtree (`i_{l+h} = 0`) the correct output is `u`,
     for the `v`-subtree it is `v`, and `u`, `v` can be set independently (they are data bits of different
     groups at the same in-group position `j`). Each of the six replacements of `d` (`0` gives `u` on the
     `v`-side; `1`, `u`, `¬u`, `v`, `¬v` give `¬u`, `0`, `1`, `u ⊕ v`, `u ⊕ ¬v` on the `v`-side), of `m` (`0`, `d`
     wrong on one side, `1`, `¬d`, `i_{l+h}`, `¬i_{l+h}` wrong on the other) and of `o` (`0`, `1`, `u`, `¬u`, `m`,
     `¬m`) disagrees with the correct output for a suitable choice of `u`, `v` on one side.
   - There are no standalone NOT gates (negations are absorbed into gate tables), no dead gates (every gate feeds
     the output) and no merged duplicates (the builder merges identical gates; none occur).
   `small_case_test()` confirms all of this mechanically on 11 small parameter pairs: for every gate and each of
   the six replacements it re-evaluates the circuit on **every** valid `(i, x)` and asserts the output changes on
   at least one of them (the challenge's `checkers/odc_scan.py`, run on the same circuits for `n0 ≤ 12`, also
   reports 0 removable gates and 0 absorbable NOTs).
4. *Static duplicate reads:* the `R_j` reads have distinct constant addresses.
5. *Error-only subcircuits:* none; the scheme has no error.

## 5. The cost script and the small-case test (rules §8.5)

`costs.py` evaluates exactly the closed forms of §0 (`point(n0, l)`), with `T` computed by its recurrence. The
counted circuit `G_R` is given in closed form, and `small_case_test()` builds the reconstruction circuit with the
builder of §4.3 (`build_reconstruct`, which uses `decoder` and `mux_tree`) at the parameter pairs

    (n0, l) ∈ {(2,1), (4,1), (4,2), (6,1), (8,1), (8,2), (8,3), (10,1), (12,2), (16,3), (16,4)},

which exercise every branch: `l = 1` (literal decoder), `l = 2` (one decoder level), `l ≥ 3` (two levels, unequal
halves), `G = 1` (empty tree), `G` even, `G` odd (unpaired items, `G ∈ {3, 5}`) and `G` not a power of two. For each
pair it asserts

- the built circuit's gate count equals `G_R(n0, l)` and every built gate feeds the output;
- on **every** valid input — every index `i < n0` and every database `x ∈ {0,1}^{n0}` (2,163,208 vectors in
  total, evaluated bit-sliced) — the output equals `x_i`;
- for every gate and every replacement in `{0, 1, a, ¬a, b, ¬b}`, the output differs from `x_i` on at least one
  valid input (no removable gate).

The run takes about 5 s. The `size` mode prints the native point in the protected checker's decimal-string format.

## 6. Native point

`costs.py` declares one native point, at the grid size of this track:

    n0 = 10^23 = 2^23 · 5^23,  l = 23,  G = 5^23 = 11,920,928,955,078,125,
    T(23) = 8,388,608 + T(12) + T(11) = 8,388,608 + 4,272 + 2,184 = 8,395,064,

so for each server `S_j = 5·10^22`, `R_j = B_j = 5·10^22 / 32768 = 1,525,878,906,250,000,000` (`w` divides
`S_j`, so the last block is full), `U_j = C_a,j = 5·10^22`, `G_A,j = G_P,j = C_q,j = 0`, and
`G_Q = 0`, `G_R = 2·10^23 + 2·5^23 − 3 + 8,395,064 = 200,000,023,841,857,918,551,311`.
It serves `n = 10^23` as it is (rules §5.1, `n0 = n`), with scored costs

| Cost | Value |
|---|---|
| `W` | `50,000,000,000,000,000,000,000` (`= n/2`) |
| `S` | `50,000,000,000,000,000,000,000` (`= n/2`, the floor `⌈n/2⌉` of §4.3) |
| `C` | `50,000,000,000,000,000,000,000` |
| `L` | `200,000,023,841,857,918,551,311` |
| `P` | `50,000,000,000,000,000,000,000` |

`l = 23` is the largest `l` with `2^l | 10^23`, which minimises `G_R` among the parameters with `n0 = n`. The point
satisfies the storage limits `⌈n/2⌉ ≤ S ≤ 1000·n` with equality at the floor. No direct sums are nominated.

*Why it matters for the board (non-normative).* Storage `S = n/2` is the information-theoretic floor for two
servers that may store different structures (rules §4.3), and `P = n/2` is the floor too (`P ≥ S`). The point is
feasible for every storage budget `σ ∈ {1, 1.1, 2, 4, 16, 64}`; the finite-difference starter needs `S ≈ 774·n` at
this size, and finite-difference tables cannot go below roughly `10·n`, so in the regimes `S ≤ n, 1.1·n, 2·n, 4·n`
this point gives the first feasible `W`, and it is the `S` and `P` minimum outright.

## 7. Relation to published work

- **Source.** Downloading the whole database is the folklore trivial PIR scheme (Chor, Goldreich, Kushilevitz and
  Sudan, *Private Information Retrieval*, FOCS 1995 / J. ACM 1998, who also show it is optimal for one server).
  With two servers that may store different structures, splitting the database in halves keeps it private with
  zero queries; rules §4.3 already names `S_1 + S_2 ≥ n` as the floor this attains.
- **Client.** The selector is the classical decoder-based multiplexer (a one-hot decoder of the low address bits,
  inner products, and a multiplexer tree over the groups) of size `2·n0 + O(n0 / 2^l + 2^l)`, against `3·(n0 − 1)`
  for a plain multiplexer tree; multiplexers on `n` data inputs need `2n − O(1)` gates over the full binary basis
  (W. J. Paul, 1977), so the client is within a vanishing fraction of optimal for this answer format.
- **What is new here.** The explicit split layout, the exact circuits and gate counts in the challenge's model,
  and the observation that the floor point is legitimate under rules §2–§5. No deep mathematical claim is made.
