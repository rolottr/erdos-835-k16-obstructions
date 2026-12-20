# Erdős Problem #835 — Structural Obstructions (`k = 16` and Prime `p = k + 1`)

Pure-kernel Lean 4 formalization (`leanprover/lean4:v4.34.1`, Mathlib `v4.34.1`) of conditional structural obstructions for the smallest open case `k = 16` (`J(32, 16)`, 17-colourings / large sets `LS(15, 16, 32)` of 17 disjoint Steiner systems `S(15, 16, 32)`) and general prime `p = k + 1` cases of [Erdős Problem #835](https://www.erdosproblems.com/835).

**Author:** Nicolas Fernando Martini (`nmartini.dev@gmail.com`)  
**Upstream target:** `google-deepmind/formal-conjectures` — [`FormalConjectures/ErdosProblems/835.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/835.lean) (commit `d5e7b76052b93154250a86c7bf68e578edc2e1f7`)  
**Status:** Preliminary partial result (`Property 16` and general `erdos_835` remain **OPEN**).  
**Evidence labels:** Scope: `partial` | Proof: `Lean 4 kernel-verified` (standard axioms only; zero `sorry`, `admit`, `native_decide`) | Review: `cross-family AI blind review (Codex gpt-6.3-astra High); not human peer-reviewed`.

## Prior Work & Context (Checked 2026-12-20)

Full prior-work inventory: [`docs/prior_work_835.md`](docs/prior_work_835.md). Highlights as of 2026-12-20:

- **Databases & upstream:** `teorth/erdosproblems` lists #835 as `verifiable`; `erdosproblems.com/835` (last edited 22 Jan 2026, 9 comments, 0 proof claims; formalised statement: Yes); `erdosproblemaday.com/problem/835` lists `VERIFIABLE (computable)` with a partial working report (`https://erdosproblemaday.com/report/835`, 2026-07-27). OEIS lists no sequences mentioning #835.
- **Composite `k + 1` and Johnson bound:** Ma–Tang composite non-existence (`PALOMAR-2026-11-01-000008`, `formal-conjectures` PR #7659), `indepNum_johnson_le_johnsonBound` (`PALOMAR-2026-11-06-000013`, PR #7790), and `property_iff_chromaticNumber` (PR #9184, 2026-12-04).
- **Small cases `3 ≤ k ≤ 15`:** `k = 4` (`S(3, 4, 8)`) and `k = 6` (`W_12 = S(5, 6, 12)`, distinct from `W_24 = S(5, 8, 24)`) are classical; `ElVec1o/erdos835-paper` (Zenodo `21431725`), `EuclidProofs/euclid-erdos-835`, `formal-conjectures` open PR #8338 (`3 ≤ k ≤ 15`), and `gameruchral71-ctrl/erdos-835` (2026-12-18 independent rediscovery of `k = 10, 12` via `S(4, 5, 15)`, whose correction notes a forum comment eliminating `3 ≤ k ≤ 14` and checking `k ≤ 500` leaving `k = 16, 112, 256, 268`) cover small cases.
- **Automorphism & Walsh–Hadamard context:** Earlier September 2026 notes on `erdosproblems.ai/wiki/problems/set_systems/E0835` report large-prime exclusions at `k = 16`, single-design `PGL` exclusions, and complement-closure arguments. Zenodo `24702043` and `24702045` (2026-12-01) study involution and 2-subgroup obstructions for `4 ∣ k` and `k = 10, 18` (full texts not directly retrieved). EPAD `/submission/6ww239` (2026-12-20, unverified) derives a combined `(N_14, N_10)` inequality via a mod-7 congruence leaving `N_10 = 0` open. No earlier full proof or direct claim of the exact `N_10 ≥ 457,092` bound or combined Lean 4 classification was found in the sources checked on 2026-12-20.

## Main Formalized Results

See [`docs/frontier_report.md`](docs/frontier_report.md) for the full technical summary, mathematical attribution, and theorem inventory.

- **Universal & `k = 16` Automorphism Obstructions** (`Erdos835/Automorphisms.lean`, `Erdos835/Classification16.lean`):
  - `autColoring_no_prime_gt_succ`, `autSteiner_universal_prime_gap`, `autColoring_universal_prime_gap`, `autSteiner_no_dihedral` (shift-and-reflection `D_{2k - 1}` action fixing `2k - 1`), `autColoring_odd_order_of_four_dvd` (`4 ∣ k`), `colorPermHom_injective_of_pow_two` (`k = 2^m ≥ 4`).
  - `k16_autColoring_card_mem`: restricts `|AutColoring 16 c|` to the **7-element candidate set `{1, 3, 5, 7, 15, 17, 21}`** (`≤ 21`; realizability remains open).
  - `k16_autColoring_card21_nonabelian`: any order-21 group is non-abelian (ruling out `C_21`).
  - `k16_autColoring_exists_global_fixed_point`: every admissible 17-colouring fixes a global point `x : Fin 32`.
- **Unconditional Walsh–Hadamard Irregularity Bounds** (`Erdos835/Walsh.lean`, `Erdos835/Irregularity.lean`):
  - `walsh_bFn_eq` (`W b = 2^k b` for the shifted indicator `b(U) = 1_B(U) - 1/(k+1) * 1_{|U|=k}`) and `G_ind_interchange`.
  - `s15_16_32_all_8sets_irregular`, `s15_16_32_all_12sets_irregular`, `s15_16_32_casibus_mod7_congruence`.
  - `s15_16_32_mod5_congruence` (`∑ g_X(D) ≡ 1 (mod 5)`), `simple_pairs_card_le_two`, and **`s15_16_32_irregular_10sets_ge`** proving **`N_10 ≥ ⌈88 C(32, 8) / 2025⌉ = 457,092`** unconditionally for every `S(15, 16, 32)`.
- **Combined Umbrella Theorems & Witnesses** (`Erdos835/Main.lean`, `Erdos835/Witnesses.lean`):
  - `admissible_16_combined_obstructions` (universally quantified over every admissible `c`) and `property_16_combined_obstructions` (existential bridge from `Property 16`).
  - Constructive `k = 2` non-vacuity witnesses `property_two` and `steiner_1_2_4_exists`.

## What Is Not Claimed

- Neither `¬ Property 16` (`χ(J(32, 16)) ≥ 18`), existence of `S(15, 16, 32)` / `LS(15, 16, 32)`, nor general Erdős Problem #835 (`∃ k > 2, Property k`) is settled.
- The 7-element candidate set `{1, 3, 5, 7, 15, 17, 21}` gives necessary conditions only and does not prove realizability of any order (nor exclude the trivial group).
- Bounded C searches (`experiments/dlx_erdos835.c`, `experiments/test_z17_starters.c`) are empirical observations only and establish no exhaustive non-existence outside their stated finished cases.
- Absolute first-discovery priority is not claimed, as full texts of some external preprints (e.g., Zenodo `24702043`, `24702045`) and open PR #8338 were not directly retrieved on 2026-12-20.

## How to Verify

```bash
lake exe cache get
bash verify.sh
```

`verify.sh` runs `scripts/lean_gate.py` (source scan, `lake build`, `leanchecker` kernel replay, and axiom audit on all 29 headline theorems verifying `Classical.choice`, `Quot.sound`, `propext` only with zero `sorry`, `admit`, or `native_decide`), followed by all Python `-O` self-tests and normal checks (`experiments/{check_n10_m2,probe_835_k16,probe_835_v2}.py`) and compiling/running both C suites (`experiments/{dlx_erdos835,test_z17_starters}.c`) with `-O2 -Wall -Wextra -Werror`.

## AI Involvement

- Lean 4 formalization, C/Python experiments, and packaging drafted with **Gemini Neon** (Google DeepMind via Antigravity).
- Blind statement check (`Verdict: ready`, 0 Critical / 0 Major) and independent blind adversarial review (which caught doc/script issues and contributed the deduction `N_10 ≥ 457,092`, subsequently formalized in Lean 4) performed by **Codex `gpt-6.3-astra` High** (OpenAI).
- Publication approved and overseen by **Nicolas Fernando Martini** (`rolottr`). Not human peer-reviewed.

Licensed under Apache-2.0 ([`LICENSE`](LICENSE)). See [`NOTICE`](NOTICE) and [`CITATION.cff`](CITATION.cff).
