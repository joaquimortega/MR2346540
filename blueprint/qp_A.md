# Quality pass, group A
Files: `Basic`, `Aronszajn`, `Localization`, `Reduction`, `SectorSolution`, `Transversal`; blueprint M01, M02, M03, M07.

* **Q1 (library duplicates).** Searched by keyword in Mathlib, Tau Ceti and the toolkit index. Kept: `locallyLipschitzOn_mul_real` (Mathlib's `LocallyLipschitzOn.mul` is for seminormed
  groups), `differentiableOn_reflect` (`DifferentiableAt.conj_conj` of Mathlib is only pointwise, the lemma here is for an arbitrary set), `measurable_dbar`, `integrable_of_norm_le_div_norm`,
  the lemmas on `IsRelClosed` (a notion of this project). Not checked: `exact?` on the other general lemmas (`two_mul_norm_dbar_cplx`, the two radial integrals).
* **Q2 (project duplicates).** The unions and intersections of relatively closed sets (private in `Localization`, repeated inline in `Localization` and `Transversal`) are public in `Basic`.
  The proof of measurability of `∂̄` (twice in this group) is `measurable_dbar`. The integrability of `O(1/|z|)` densities with bounded support (twice) is `integrable_of_norm_le_div_norm`.
  Copies in other groups, not touched:
  `SeparatedByGraphs.lean` (about line 93) and `CorridorSolution.lean` (about line 262) repeat the proof of `measurable_dbar`; `JordanDomains.lean`, private `isRelClosed_sdiff_of_isOpen`
  (`IsRelClosed (O \ G) O` for `G` open), could be in `Basic`.
* **Q3 (hypotheses, imports).** `#lint` (unused arguments among its linters) reports nothing. Imports were not tested for minimality.
* **Q4 (proofs).** New helpers split `exists_preseparation`, the kernel estimate and `isBSPair_of_transversal_zero` (which was about 99 lines). All declarations are now at most 80 lines.
* **Q5 (names, docstrings).** Lists of main results added to the module docstrings of `Basic`, `SectorSolution`, `Transversal`.
* **Q6 (blueprint).** Implementation notes of M01, M02, M03, M07 updated.

## Changed public declarations
| declaration | file | change |
| --- | --- | --- |
| `IsRelClosed.union` | `Basic` | was private in `Localization` |
| `IsRelClosed.inter` | `Basic` | new |
| `IsRelClosed.diff` | `Basic` | was private in `Localization` |
| `measurable_dbar` | `Reduction` | new, replaces the private `measurable_dbar_cplx` of `SectorSolution` |
| `integrable_of_norm_le_div_norm` | `SectorSolution` | new |

`check_statements.py impl-complete .` reports 3 problems, all of them `REMOVED` private helpers (`IsRelClosed.union`, `IsRelClosed.diff` of `Localization`, moved to `Basic`;
`measurable_dbar_cplx` of `SectorSolution`, replaced by `measurable_dbar`). No statement of an existing public declaration changed.
