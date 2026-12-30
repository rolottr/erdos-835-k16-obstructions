# Erdős Problem #835 — Structural Obstructions (`k = 16` and Prime `p = k + 1`)

Pure-kernel Lean 4 formalization (`leanprover/lean4:v4.34.1`, Mathlib `v4.34.1`) of conditional structural obstructions for the smallest open case `k = 16` (`J(32, 16)`, 17-colourings / large sets `LS(15, 16, 32)` of 17 disjoint Steiner systems `S(15, 16, 32)`) and general prime `p = k + 1` cases of [Erdős Problem #835](https://www.erdosproblems.com/835).

**Author:** Nicolas Fernando Martini (`nmartini.dev@gmail.com`)  
**Upstream target:** `google-deepmind/formal-conjectures` — [`FormalConjectures/ErdosProblems/835.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/835.lean) (commit `d5e7b76052b93154250a86c7bf68e578edc2e1f7`)  
**Status:** Preliminary partial result (`Property 16` and general `erdos_835` remain **OPEN**).  
The Lean evidence and review history below apply to v0.1.0. The v0.2.0 additions are computational and have no new Lean proof or independent review claim.

## What v0.2.0 adds

Under a 17-cycle on points that permutes the colours, the first layers of a hypothetical colouring give 15 matchings called starters. A starter is strong if its eight edge sums modulo 17 are distinct and nonzero. The finite searches give two conditional restrictions.

* **At most seven strong starters.** The 69 partition classes with eight or more strong starters all contain one of 26 incompatible stars. Two exact-cover searches supply 23,684 candidate tables for 49 pairs.
* **At most six if the patterned starter is present.** A separate search uses 6,440 tables for 14 representative pairs with the matching x ↔ −x. It tests seven strong neighbours of that centre. The restriction leaves stars with weaker neighbours open.

The release also includes explicit six-table witnesses, bounded exact Delsarte LP certificates for 2 ≤ k ≤ 30, small graph checks and named-colour triple counts through prime k+1 = 31. See [finite checks and their limits](gate0/README.md) for the reduction, data format, positive controls and extended searches. The [2026-12-30 prior-work check](PRIOR_WORK.md) credits the earlier cyclic reduction and three-block calculations, including Aleznox and MaxwellLaw. No symmetry is assumed in the original problem.

## Prior Work & Context (Checked 2026-12-20; Yi Yu's notes and Aleznox's concurrent submissions added 2026-12-21)

Full prior-work inventory: [`docs/prior_work_835.md`](docs/prior_work_835.md). Highlights as of 2026-12-20, with the two entries added on 2026-12-21 (Yi Yu's notes, read that day, and Aleznox's concurrent submissions) marked accordingly:

- **Databases & upstream:** `teorth/erdosproblems` lists #835 as `verifiable`; `erdosproblems.com/835` (last edited 22 Jan 2026, 9 comments, 0 proof claims; formalised statement: Yes); `erdosproblemaday.com/problem/835` lists `VERIFIABLE (computable)` with a partial working report (`https://erdosproblemaday.com/report/835`, 2026-07-27). OEIS lists no sequences mentioning #835.
- **Composite `k + 1` and Johnson bound:** Ma–Tang composite non-existence (`PALOMAR-2026-11-01-000008`, `formal-conjectures` PR #7659), `indepNum_johnson_le_johnsonBound` (`PALOMAR-2026-11-06-000013`, PR #7790), and `property_iff_chromaticNumber` (PR #9184, 2026-12-04).
- **Small cases `3 ≤ k ≤ 15`:** `k = 4` (`S(3, 4, 8)`) and `k = 6` (`W_12 = S(5, 6, 12)`, distinct from `W_24 = S(5, 8, 24)`) are classical; `ElVec1o/erdos835-paper` (Zenodo `21431725`), `EuclidProofs/euclid-erdos-835`, `formal-conjectures` open PR #8338 (`3 ≤ k ≤ 15`), and `gameruchral71-ctrl/erdos-835` (2026-12-18 independent rediscovery of `k = 10, 12` via `S(4, 5, 15)`, whose correction notes a forum comment eliminating `3 ≤ k ≤ 14` and checking `k ≤ 500` leaving `k = 16, 112, 256, 268`) cover small cases.
- **Automorphism context:** Earlier September 2026 notes on `erdosproblems.ai/wiki/problems/set_systems/E0835` report large-prime exclusions at `k = 16`, single-design `PGL` exclusions, and complement-closure arguments. **Yi Yu**, *Erdos Problem 835: Involution Exclusions at k = 10, 18 and Bounds on 2-Subgroups* and *Involution and Order-Four Obstructions for Admissible Colourings* (Zenodo [`24702043`](https://zenodo.org/records/24702043), [`24702045`](https://zenodo.org/records/24702045); notes dated 30 November 2026, posted 1 December 2026; written proofs, AI-reviewed, not formalized in Lean). They prove that for even `k ≥ 4` every nonidentity involution in the symmetry group of an admissible colouring is fixed-point-free on points and fixes every colour, that such an involution can exist only if `k ≡ 2 (mod 4)` and `k ∉ {10, 18}`, and hence that the symmetry group has odd order when `4 ∣ k`; they also bound the `2`-subgroups when `k ≡ 2 (mod 8)`. The odd-order statement for `4 ∣ k` is the statement of `autColoring_odd_order_of_four_dvd` below, which is therefore a Lean 4 formalization of a result posted 19 days earlier, not a new result. (Full texts retrieved 21 December 2026; they had not been read on 20 December 2026.)
- **Concurrent work by Aleznox** ([`Aleznox/erdos-835`](https://github.com/Aleznox/erdos-835); tracker submissions [`qeqmx9`](https://erdosproblemaday.com/submission/qeqmx9) and [`kyjrfw`](https://erdosproblemaday.com/submission/kyjrfw), 20 December 2026, the first one three minutes before this repository's submission according to the tracker's review; AI-assisted with Codex GPT-6, and the arguments below use no computer search). It obtains by hand, independently of this repository, the same restriction of the `k = 16` symmetry-group order (the order divides 15, 17 or 21, i.e. lies in the seven-element set below) and the exclusion of involutions for every `4 ∣ k`, and adds a matching identity and a conditional obstruction for one starter partition under an order-17 action. The `k = 16` order restriction and the involution exclusion are concurrent rediscoveries here. Further submissions on the same symmetry restrictions appeared on 21 December 2026 (Aleznox [`v97meq`](https://erdosproblemaday.com/submission/v97meq), [`nhw29k`](https://erdosproblemaday.com/submission/nhw29k), [`ztd629`](https://erdosproblemaday.com/submission/ztd629), and [`y8p5dn`](https://erdosproblemaday.com/submission/y8p5dn) by another submitter, which also excludes a cyclic group of order 21, as `k16_autColoring_card21_nonabelian` does); they postdate version 0.1.0 of this repository and were not compared further.
- **Walsh–Hadamard context:** EPAD `/submission/6ww239` (2026-12-20, unverified) derives a combined `(N_14, N_10)` inequality via a mod-7 congruence leaving `N_10 = 0` open. No earlier full proof or direct claim of the exact `N_10 ≥ 457,092` bound or combined Lean 4 classification was found in the sources checked on 2026-12-20.

## Main Formalized Results

See [`docs/frontier_report.md`](docs/frontier_report.md) for the full technical summary, mathematical attribution, and theorem inventory.

- **Universal & `k = 16` Automorphism Obstructions** (`Erdos835/Automorphisms.lean`, `Erdos835/Classification16.lean`):
  - `autColoring_no_prime_gt_succ`, `autSteiner_universal_prime_gap`, `autColoring_universal_prime_gap`, `autSteiner_no_dihedral` (shift-and-reflection `D_{2k - 1}` action fixing `2k - 1`), `autColoring_odd_order_of_four_dvd` (`4 ∣ k`; the statement was posted earlier by Yi Yu, see **Prior Work**), `colorPermHom_injective_of_pow_two` (`k = 2^m ≥ 4`).
  - `k16_autColoring_card_mem`: restricts `|AutColoring 16 c|` to the **7-element candidate set `{1, 3, 5, 7, 15, 17, 21}`** (`≤ 21`; realizability remains open). The same restriction was obtained concurrently by Aleznox (see **Prior Work**).
  - `k16_autColoring_card21_nonabelian`: any order-21 group is non-abelian (ruling out `C_21`).
  - `k16_autColoring_exists_global_fixed_point`: every admissible 17-colouring fixes a global point `x : Fin 32`.
- **Unconditional Walsh–Hadamard Irregularity Bounds** (`Erdos835/Walsh.lean`, `Erdos835/Irregularity.lean`):
  - `walsh_bFn_eq` (`W b = 2^k b` for the shifted indicator `b(U) = 1_B(U) - 1/(k+1) * 1_{|U|=k}`) and `G_fn_interchange`.
  - `s15_16_32_all_8sets_irregular`, `s15_16_32_all_12sets_irregular`, `s15_16_32_casibus_mod7_congruence`.
  - `s15_16_32_mod5_congruence` (`∑ g_X(D) ≡ 1 (mod 5)`), `simple_pairs_card_le_two`, and **`s15_16_32_irregular_10sets_ge`** proving **`N_10 ≥ ⌈88 C(32, 8) / 2025⌉ = 457,092`** unconditionally for every `S(15, 16, 32)`.
- **Combined Umbrella Theorems & Witnesses** (`Erdos835/Main.lean`, `Erdos835/Witnesses.lean`):
  - `admissible_16_combined_obstructions` (universally quantified over every admissible `c`) and `property_16_combined_obstructions` (existential bridge from `Property 16`).
  - Constructive `k = 2` non-vacuity witnesses `property_two` and `steiner_1_2_4_exists`.

## What Is Not Claimed

- Neither `¬ Property 16` (`χ(J(32, 16)) ≥ 18`), existence of `S(15, 16, 32)` / `LS(15, 16, 32)`, nor general Erdős Problem #835 (`∃ k > 2, Property k`) is settled.
- The 7-element candidate set `{1, 3, 5, 7, 15, 17, 21}` gives necessary conditions only and does not prove realizability of any order (nor exclude the trivial group).
- Bounded C searches (`experiments/dlx_erdos835.c`, `experiments/test_z17_starters.c`) are empirical observations only and establish no exhaustive non-existence outside their stated finished cases.
- No priority is claimed for the involution exclusion at `4 ∣ k` (posted by Yi Yu on 1 December 2026, Zenodo `24702043`/`24702045`) or for the restriction of the `k = 16` group order to `{1, 3, 5, 7, 15, 17, 21}` (obtained concurrently by Aleznox on 20 December 2026). What this repository adds is a Lean 4, kernel-checked form of these statements and the further obstructions listed above; whether any of those was stated earlier elsewhere was not exhaustively checked (full texts of open PR #8338 and of some September 2026 notes were still not retrieved on 2026-12-21).

## How to Verify

```bash
lake exe cache get
./verify.sh
```

`verify.sh` runs `scripts/lean_gate.py` (source scan, `lake build`, `leanchecker` kernel replay, and axiom audit on all 29 headline theorems verifying `Classical.choice`, `Quot.sound`, `propext` only with zero `sorry`, `admit`, or `native_decide`), followed by all Python `-O` self-tests and normal checks (`experiments/{check_n10_m2,probe_835_k16,probe_835_v2}.py`) and compiling/running both C suites (`experiments/{dlx_erdos835,test_z17_starters}.c`) with `-O2 -Wall -Wextra -Werror`.

Version 0.2.0 also checks `SHA256SUMS`, clears the local project build before compiling, replays all eight project modules individually, prints the axioms of the same headline theorems and runs `./gate0/verify.sh`. Use a Linux environment with Lean via elan, Python 3.10+, GCC with C++20 and GNU coreutils. CI checks the supplied table catalogs. To regenerate them and run the complete patterned seven-neighbour sweep on a suitable AVX-512 host, run `./gate0/rebuild.sh`. See [reproduction instructions](gate0/README.md#reproduction).

## AI Involvement

The following history concerns v0.1.0. The added v0.2.0 programs, documentation and verification work were AI-assisted. The original review did not cover them.

- Lean 4 formalization, C/Python experiments, and packaging drafted with **Gemini Neon** (Google DeepMind via Antigravity).
- Blind statement check (`Verdict: ready`, 0 Critical / 0 Major) and independent blind adversarial review (which caught doc/script issues and contributed the deduction `N_10 ≥ 457,092`, subsequently formalized in Lean 4) performed by **Codex `gpt-6.3-astra` High** (OpenAI).
- Publication approved and overseen by **Nicolas Fernando Martini** (`rolottr`). Not human peer-reviewed.

Licensed under Apache-2.0 ([`LICENSE`](LICENSE)). See [`NOTICE`](NOTICE) and [`CITATION.cff`](CITATION.cff).
