# Quality pass, group B
Files: `Carleson`, `Jones`, `Corridor`, `SeparatedByGraphs`, `CorridorSolution`, `CorridorSolution/*` (M04, M05, M06).

## Q1 library duplicates
Searched by keyword in Mathlib, Tau Ceti and the toolkit: the measure of a graph, Fubini over `ℂ`, `log (1 + A/r)` against powers,
`z.im + w.im ≤ ‖z - conj w‖` (now a one-line use of `Complex.im_le_norm` in `Jones`). No duplicate of a whole lemma was found; all
are kept. Not checked: `exact?` statement by statement.

## Q2 project duplicates
* The values of `χ₀` below and above the corridor, proved three times, are now public in `Corridor`.
* Fubini over `ℂ` (two private versions) is one public lemma in `Corridor`.
* `IsCorridorProfile.nonneg`, `.hasDerivAt` moved to `CorridorSolution/Defs`, which re-proved the first.
* New private helpers for repeated arguments: `norm_le_of_mem_corridorSet`, `nonneg_of_norm_le`, `norm_inv_two_pi_I`,
  `norm_sub_le_im_of_re_eq`, `integral_poissonTerm_mul_nonneg`, `isOpen_upperHalfPlane_diff`.
* In files of other groups (not touched): see below.

## Q3 hypotheses and imports
`#lint` (all linters, slow ones included) on the nine modules: no error. An unused hypothesis of the far-field lemma of the
error bound was removed when it was split off, and an auxiliary constant of the cutoff bound. Imports were read, not tested with a
tool.

## Q4 proofs
Split: `exists_abs_deriv_le`, `theorem4`, the error bound of 1.7, `corridorSolution_printed_unbounded`
(`reflectedIntegral_one`), Cauchy's theorem between slices (two derivative lemmas), the kernel bound and Case A of the estimates,
`lintegral_exp_neg_measure_Iic_le_one`. No declaration has more than about 80 lines. Not done: the `linter.flexible` run.

## Q5 names and docstrings
Module docstrings of `Carleson`, `Jones`, `Corridor`, `SeparatedByGraphs`, `CorridorSolution` now list the main results. No public
declaration was renamed.

## Q6 blueprint
M04, M05, M06 updated; references to files in `scratch/` removed from M05.

## Changed public declarations
| declaration | change |
|---|---|
| `corridorCutoff_eq_zero` | new |
| `corridorCutoff_eq_one` | was private; `0 < μ` weakened to `0 ≤ μ` |
| `corridorCutoff_eventuallyEq_zero`, `_one` | were private in `CorridorSolution/Density` |
| `lintegral_complex_eq_lintegral_lintegral` | new (was private) |
| `IsCorridorProfile.nonneg`, `.hasDerivAt` | were private, now in `CorridorSolution/Defs` |

`check_statements.py impl-complete` reports 10 changes, all of private or moved helpers of this group; no theorem of
`comparator/config.json` changed.

## For other groups
* `IsOpen (O \ (S₁ ∪ S₂))` for relatively closed `S₁`, `S₂` is re-proved with `sdiff_inter_sdiff` in `Basic`, `Reduction`,
  `Aronszajn`, `JordanDomains`, `SeparatedByGraphs` and `CorridorSolution/Slices`: a lemma
  `IsRelClosed.isOpen_diff_union` in `Basic` would serve all.
* `SectorSolution` can use the four public lemmas on the values of `χ₀`.
