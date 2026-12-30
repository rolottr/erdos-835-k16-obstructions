# Finite checks for Erdős #835

These are computer experiments and exact finite searches. The Lean proofs in the parent directory are unchanged. Neither the finite searches nor the Lean theorems decide whether a colouring exists at k = 16 or for any k > 2. See [prior work](../PRIOR_WORK.md) for attribution and overlapping results.

## Reproduction

Run these commands from the repository root on Linux with Python 3.10+, GCC with C++20, Bash, gzip and GNU coreutils.

| Command | Scope |
|---|---|
| `./gate0/verify.sh` | Checks used in CI. Recompute the partition census, validate every supplied table, compare overlapping catalogs, recombine the domains and replay the 80-candidate extension test. Run all arithmetic checks and their controls. |
| `./gate0/rebuild.sh cyclic` | Regenerate every table for each of the 49 pairs twice. Compare both enumerations to each other, the saved tables and the inventory. Repeat the 80-candidate calculation in C++. |
| `./gate0/rebuild.sh patterned` | Rebuild all 14 patterned domains, compare with the compressed catalog, test seven strong neighbours, reconstruct the double witness, and sweep the 3,003 sextets of one partition. |

The two rebuilds need an x86-64 CPU with AVX-512 BITALG, BW, F and the associated vector instructions enabled by GCC's `-march=native`. They can take tens of minutes. Running `./gate0/rebuild.sh` without an argument runs both in a temporary directory. The supplied tables are the trust boundary of the portable checks. A valid list can still omit tables. Claims about all possible tables rely on the rebuilds. No SAT solver, solver log or search cutoff is used for these claims.

## Order-17 model at k = 16

Assume a 17-cycle on points acts by permuting the colours. Write F for its 15 fixed points and label the moving points by residues modulo 17. The blocks F plus one moving point form a clique, so label their colours by that point. Translation adds one to the colour. Follow [Aleznox's reduction](https://github.com/Aleznox/erdos-835/blob/78812f7684264895c561dfcfc8188a605b6ec01a/PAIRS.md) and keep colour zero.

* Omitting i from F requires a pair of residues. The admissible pairs form a perfect matching of the 16 nonzero residues, with each circular difference from 1 through 8 once. This is a **starter**. The 15 starters partition all 120 edges. A starter is **strong** when the eight sums modulo 17 are distinct and nonzero.
* Omitting i and j requires a triple. A table for this pair contains one triple from each translation orbit and covers each edge outside the two starters once. This follows by considering the possible extensions of the 13 fixed points and any two residues. The 40 triples cover 120 allowed edges. Tables with a common omitted index must be disjoint, since otherwise two blocks of one colour share 15 points.
* A **star** tests only the tables from one centre to its neighbours. Failure rules out any partition containing the star. Success leaves all other pairs and higher layers to be checked.

### Partitions with at least eight strong starters

[The census](cyclic/census.cpp) generates 3,857 starters by matching the first unused vertex at an unused distance. There are 224 strong starters. Sort these by edge mask. By minimizing the smallest strong member over all common multipliers, one can take that member minimal in its orbit. Choose seven more disjoint strong members in increasing order. The edge {1,16} has sum zero, so a different starter must cover it. Try every eligible such starter, then every cover of the first remaining edge recursively. This also reaches partitions with more than eight strong members. [Normalization](cyclic/normalize.py) removes row permutations and common multipliers.

The census has **65 classes with eight strong starters and four with ten**. A [second enumeration](patterned/src/check_ge8_strong.cpp) groups strong starters into disjointness cliques and completes them with nonstrong starters. Its 62 classes containing the patterned starter and seven without it agree with the first census after converting labels.

[The 26 stars](cyclic/stars.json) cover every class. A record gives the centre, six neighbours and zero-based class indices. Each entry of [tasks.json](cyclic/tasks.json) specifies two matchings. The corresponding entry of [tables.json](cyclic/tables.json) is a sorted domain of sorted tables. Triple labels are zero-based lexicographic indices among the 680 triples. The 49 domains contain **23,684 tables**. Each domain hash covers compact JSON without a trailing newline.

Each search branches on an uncovered constraint of minimum degree. A row is a triple covering three edges and one orbit. Branches partition the completions by the row covering the chosen constraint. Each branch removes all conflicting rows. At depth 40 the cover is complete. [One solver](cyclic/enumerate.cpp) uses precomputed rows and [another](cyclic/replay.cpp) reconstructs the matrix using subset bit masks and rotations. The [main verifier](cyclic/verify_835_r1.py) intersects compatibility masks, while [the second join](cyclic/check_joins.py) combines two groups of three tables. Both give zero choices for each of the 26 stars. Thus a colouring with the stipulated action could have **at most seven strong starters**.

### Patterned centre and the boundary of the search

The patterned starter pairs x with −x. It is fixed by all nonzero multipliers. There are 14 multiplier orbits of strong starters. The [compressed catalog](patterned/data/sym_14strong_tables.txt.gz) has 6,440 tables, which expand to 103,040 labelled tables. Each header gives the orbit number, representative's starter index and table count. [The comparison](compare.py) checks all 14 shared domains by translating the row labels.

The extended search anchors a seven-clique of strong neighbours at the representative of its first occupied multiplier orbit. Another member of that orbit may yield a repeated representative of a configuration. The **1,407,664 anchored cliques** are search cases and can include equivalent objects. The search extends prefixes in increasing index order after the anchor. A greedy colouring bounds the size of any remaining clique. Pairwise compatibility masks retain exactly those tables disjoint from all tables already chosen. [The audit](patterned/src/audit_strong7.cpp) checks the 1,262 surviving six-table assignments directly against their triples. None extends to a seventh strong neighbour. Thus **when the patterned starter is present, at most six starters can be strong**. This additional conclusion depends on the extended search.

Two useful checks illustrate why the qualifiers matter.

* In [one partition](cyclic/partition.json), centre 14 has zero compatible assignments for neighbours 0,1,2,3,4,5 and one for 0,1,4,9,8,5. [This witness](cyclic/witness.json) uses 240 distinct triples. Both extension programs rule out all 80 edge-disjoint candidates for a seventh neighbour with those tables fixed. The extended sweep finds nine compatible sextets among the 3,003 choices in that partition, with zero extensions across 486 assignment–candidate pairs.
* [A different sextet](patterned/data/double_sol_6clique.json) has two explicit assignments. Both fail for its two candidate strong neighbours. [A seven-strong partition](cyclic/boundary.json) without the patterned starter passes the matching requirements alone. The tests give no complete colouring for it.

## Arithmetic and small cases

* [The exact LP verifier](algebra/verify_ef835_r1.py) checks primal distance distributions, nonnegative dual eigenvalues and equality of objectives in the two-point Delsarte relaxation for 2 ≤ k ≤ 30. With V = C(2k,k), the values are V/(k+1) for even k and V/(k+2) for odd k. The respective dual matrices are kI + A₁ and (k−1)I + A₁ − Aₖ, with Aᵢ the distance matrices. A rational simplex calculation checks k through 8 using the same eigenvalue routine. The even-k optimum does not produce an independent set. Additional checks concern Steiner divisibility, 135 cyclic shifts on fixed colour classes and orbit-size arithmetic under specified free-action assumptions.
* [Small graphs](algebra/small_graphs.py) checks k = 2 through 5 by direct colouring search with a fixed clique, cross-checks through 4 in fixed vertex order, and compares the recursive Johnson sieve with compositeness of k+1 through k = 399. A separate two-exchange packing test has no full pattern at k = 4 or 6. These are checks of known cases.
* The [ordered triple calculation](cyclic/triple_replay.py) compares a dense discriminant expansion with the recurrence in the main verifier. It uses the [three-block formula](https://github.com/Aleznox/erdos-835/blob/78812f7684264895c561dfcfc8188a605b6ec01a/THREE_BLOCKS.md) for each of five equality patterns of three prescribed colours. For primes 3 ≤ k+1 ≤ 31 the checks cover 105,312 ordered eight-cell types, including 4,401 for k = 16. The main verifier also checks divisibility by the number of distinct actions of colour-preserving slot permutations and complements stabilizing the type on its occupied cells. The two implementations share the formula. Integral nonnegative totals do not establish joint realizability.
* For r paired exchanges with one pair fixed, the marked cube check sums alternating differences over injections of the other r−1 pairs. It compares with the marked edge difference times k!/(k−r+1)!. The code checks the scalar factor on each residual size in the prime range above, round-robin factorizations for r = 2, and the affine planes on eight points with zero to three points pinned. These examples do not constitute a formal general degree theorem.

Negative controls corrupt the triple numerator, marked multiplier, partition, table, disjointness and exclusion verdict. Separate tests alter the LP upper bound and the k = 2 colouring. The scripts reject unexpected exits and compare restored controls. The optional exact-cover solvers also have small planted faults.
