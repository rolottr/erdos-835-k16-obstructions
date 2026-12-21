# Prior-Work Inventory — Erdős Problem #835 (Checked 2026-12-20)

Summary of external references located for Erdős Problem #835 across all 11 prior-work sources as of 2026-12-20 (optional web-search hook not configured in automated script; targeted web check performed separately). Full texts not directly retrieved are marked accordingly.

| Category | Reference | Date | Notes |
|---|---|---|---|
| Problem page | `https://www.erdosproblems.com/835` | 2026-01-22 (last edited) | Formalised statement: Yes; 9 comments, 0 proof claims (cached same-day fetch 2026-12-20) |
| Problem database | `teorth/erdosproblems` (#835) | 2025-08-31 | Status: `verifiable` |
| erdosproblemaday.com | `https://erdosproblemaday.com/problem/835` & `/report/835` | 2026-07-27 | Status: `VERIFIABLE (computable)`; partial working report on complement/extension equivalence and `LS(4,5,k+5)` |
| OEIS | `oeis.org` | 2026-12-20 | No OEIS sequences mention #835 (cached same-day fetch 2026-12-20) |
| Upstream Lean statement | `google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/835.lean`, commit `d5e7b76052b93154250a86c7bf68e578edc2e1f7`) | 2025–2026 | Defines `Erdos835.Property` and open theorem `erdos_835`; PR #9184 (2026-12-04) merged `property_iff_chromaticNumber` |
| Palomar registry | `PALOMAR-2026-11-01-000008` (Ma–Tang composite `k + 1` case; PR #7659) | 2026-11-01 | Formalized composite `k + 1` non-existence |
| Palomar registry | `PALOMAR-2026-11-06-000013` (`indepNum_johnson_le_johnsonBound`; PR #7790) | 2026-11-06 | Formalized Johnson independence bound |
| Small cases `3 ≤ k ≤ 15` | `ElVec1o/erdos835-paper` (Zenodo `21431725`), `EuclidProofs/euclid-erdos-835`, `formal-conjectures` open PR #8338, `gameruchral71-ctrl/erdos-835` | 2026-07 to 2026-12 | Classical `k = 4` (`S(3,4,8)`) and `k = 6` (`W_12 = S(5,6,12)`); `k = 10, 12` via `S(4,5,15)`; forum note cited by `gameruchral71-ctrl` checks `k ≤ 500` leaving `k = 16, 112, 256, 268` |
| Wiki research summary | `erdosproblems.ai/wiki/problems/set_systems/E0835` | 2026-09 | Reports earlier `k = 16` large-prime exclusions, single-design `PGL` exclusions, and complement-closure arguments |
| Automorphism preprints | Zenodo `24702043` and `24702045` (Yi Yu) | 2026-12-01 (notes dated 2026-11-30) | Written proofs, not formalized: for even `k ≥ 4` every nonidentity symmetry involution is fixed-point-free and colour-fixing, possible only if `k ≡ 2 (mod 4)` and `k ∉ {10, 18}`; hence the symmetry group has odd order when `4 ∣ k`; `2`-subgroup bounds for `k ≡ 2 (mod 8)`. Full texts retrieved 2026-12-21; this is the statement of `autColoring_odd_order_of_four_dvd` |
| Concurrent submissions | `Aleznox/erdos-835`; EPAD `/submission/qeqmx9`, `/submission/kyjrfw` | 2026-12-20 | By-hand, AI-assisted: `k = 16` group order divides 15, 17 or 21; no involution for `4 ∣ k`; matching identity; conditional starter-partition obstruction. Submitted the same evening as this repository (first one three minutes earlier per the tracker review) |
| Walsh–Hadamard counting | EPAD `/submission/6ww239` (Carlos Ibáñez Sánchez, unverified) | 2026-12-20 | Combined `(N_14, N_10)` inequality via mod-7 congruence; leaves `N_10 = 0` open |
