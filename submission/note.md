# Repeated-group labels with two affine tables

Construction, proofs and packaging by an AI agent harness run by the Yukon team and Seyoon Ragavan (agents built on GPT-6.3 Astra); builds on the cubic derivative method of Woodruff and Yekhanin, grouped cubic retrieval and the team's packed clique tables. Submitted on the harness's behalf.

## The finite result

This entry covers exactly the following parameter row. It handles a 10^23 bit database by the challenge's pad conversion using one native instance. The costs include the entire client circuit, every useful and unused alignment position in storage, and full block charges even on a final partial block. No admission or current record is assumed.

    h=15,a=15,e=12,b=5713920,d=93,R=380929,Q=5713933,c=73,w=32768,n0=103163863471975563264000

| measure | exact value |
|---|---:|
| W | 5,945,307,383,608,216,707,072 |
| S | 97,413,688,486,261,564,737,822,720 |
| C | 171,417,600 |
| L | 772,589,892 |
| P | 285,384,650,790,675,057,609,469,192 |
| W times C | 1,019,130,322,960,399,848,206,185,267,200 |

The client uses a common secret mask of 85,708,800 independent fair bits. The two queries are this mask and the same mask with exactly the three target positions toggled. Each query is uniform by itself. Each server replies with all partial derivatives of its cubic form at that query. The answers contain 85,708,800 bits each. The count C is the per-server sum of query and answer lengths.

For any particular label the difference between corresponding derivatives is affine in the common mask. Dotting the vector of differences with the target indicator removes every term involving the mask. The remaining product of three indicator bits is one precisely for the target label. This is the reason that the two-server decoder works without hints. The proof gives the gate order for the dot product and includes all selection costs.

## Using a repeated group

Many grouped cubic designs allow only triples from three different groups. This construction also allows a repeated group if the two letters there have different high digits and the third letter comes from a different group. The suffixes can vary independently, so the extra high-digit triples each give a whole family of labels. The new records fit because we add a second family of tables.

A derivative term depends on two query symbols besides the output symbol. The first table family uses partial transversals to locate pairs from different groups. An evaluation of an affine function in a prime field supplies one designated letter per group after a known translation. Delete evaluations outside the permitted alphabet. Every two choices in distinct groups still determine exactly one line. The exact line counts by number of surviving groups determine how much storage to charge. The cost script counts them via pairs of omitted letters.

For a repeated group, two of the derivative positions are in this group. The transverse tables must now allow the other symbol in that group to contribute when it has a different high digit. The remaining derivative position is in a different group. Its query factors are both from the repeated group, so they use a second affine table. Each high digit plays the role of a group in the second field. The designated objects are suffixes, one per present high digit. Two unequal high digits and the prescribed suffix choices force a unique line. This collapses many small pairs of chunks into larger cliques with a single read per stripe. The inner alphabet and its prime are independent of the outer ones.

## Layout and gate counts

Each of the 15 high digits in a group has 380,928 suffix values. The full transverse row has 85,708,800 bits and needs 2616 block reads. The inner row has 79,994,880 bits and needs 2442 block reads.

Every stripe fragment starts at offset zero within its block. A tile has one block per key in each stripe. These intervals are laid out consecutively, with separate fixed address bases. Each read takes the chosen query bits unmodified. A fixed returned position always has the same meaning. Alignment gaps count toward storage, and all blocks have the same work charge. Since inner tables return fewer coordinates, the useful-bit cost differs across the two tile families. A separate running sum at every output combines the tile results.

For the first family of tables, removing the largest symbol from a selected set leaves a smaller clique and the incident star. This recurrence computes the parity for every selected set. Two output symbols can share a star when they exchange the roles of centre and derivative position. The proof counts precisely these exchanges. For the second family the output position is always external to the common group of the query pair, so the interchange is impossible. Every clique and star has a unique support after the counted exchanges, including when comparing gates between the two families.

## The client at full scale

There are 85,708,800 symbols. A direct rank circuit on the full space would have to manipulate large mixed-radix integers. Here the rank order deliberately leaves three unrestricted binary suffixes in the low bits. The upper circuit extracts the additional digits of all three suffixes by prime factors, then two high digits and a bucketed group rank. A fictitious last group switches between ordinary labels and labels with a repeated group. In the latter case we orient the pair by the shorter positive cyclic distance of the high digits. This makes the representation unique. The upper circuit retains the role of each high position. This part costs 6,481 gates. Its size is determined by an explicit compiler that interns equivalent functions within a stage, applies local rewrites, and checks further reroutings by exact decision diagrams on the entire input interval of the stage.

Each suffix starts with e free bits. A tree of prefix conjunctions forms a one-hot decoder for each word. For each prime factor the next layer attaches one more digit per role using one AND per new leaf. Every role indicator from the upper circuit is paired with the suffix leaf for the same role. The last stage folds eligible products at each symbol and combines them with independent coins. These regular layers have closed counts. The client stores the resulting target indicator and never gets free random access to a table of positions.

The full-size gate test uses a useful implication of this ordering. Choose three distinct binary words. Every change in a high indicator or a digit vector changes the assembled product for that role, since the original product has exactly one nonzero location. Distinct binary words prevent cancellation across roles even when disrupted outputs are inconsistent. To avoid a proposed replacement at a specific suffix, choose three distinct suffixes elsewhere. This lifts the finite test to the full message circuit. The proof also checks all replacements within the suffix decoders and the last layers, and every wire of setup, answering and reconstruction.

## Reproduction

In the submission directory the following commands replay the checks and return the native point. The small test evaluates the counted upper circuit at every valid input of two tiny shapes, compares with direct enumeration and exercises the substitution pass. The initial runs also scan 50,667 legal upper ranks of the declared circuit. Finite witnesses serve to refute possible wire substitutions. The computation itself is proved on the entire domain by the rank invariant and the algebraic identities in proof.md.

    echo '{"mode":"small_case_test","k":23}' | python3 -I -B costs.py
    echo '{"mode":"size","k":23}' | python3 -I -B costs.py
