# Quality pass, group C
Files: `Cells.lean`, `NoSplitting.lean`, `GraphFunctions.lean`, `GraphFunctions/{Basic,Kernels}.lean`, `TangentGraphs.lean`; blueprints M08, M09, M10. No statement in `comparator/config.json` changed.

## What changed
* **Q1.** The four lemmas of `Cells.lean` on length and `μH[1]` of curves were library facts: Mathlib `IsPreconnected.edist_le_hausdorffMeasure` and Tau Ceti `ContinuousOn.eVariationOn_eq_hausdorffMeasure_image` (about 110 lines removed).
* **Q2.** `Cells`: `circleIntegral_deriv_div` (`∮ dΦ/(Φ−w) = 2πi`, three uses), `continuousOn_deriv_div`, `circleMap_mem_unitBall`, `continuous_comp_circleMap`, `infDist_frontier_pos`. `GraphFunctions`: `abs_clamp_sub_clamp_le`, `ne_of_le_abs_sub`, `truncated_eq_union`, `continuousOn_graphDeriv_div`. `TangentGraphs`: `isOpen_triangle`. All private.
* **Q3.** Unused `hx : 0 < x` of `square_subset_sector_inter_ball`. Unneeded imports removed in `Cells`, `NoSplitting`, `GraphFunctions/Basic`.
* **Q4.** `exists_lt_of_liminf_eq_zero` split off `theorem6`. No declaration is over 80 lines.
* **Q5.** "Main results" in the module docstrings.
* **Q6.** M08–M10 follow the code.

## Public declarations
| declaration | change |
|---|---|
| `SepSing.hausdorffMeasure_image_eq_eVariationOn` | removed (library: `ContinuousOn.eVariationOn_eq_hausdorffMeasure_image`); no user outside `Cells.lean` |

## Checked and kept
* `set_option linter.flexible true` in scratch copies of all six files: no warning. `#lint` of the six modules: passed.
* `differentiableOn_graphCauchy` and `tendsto_graphCauchy_cocompact` assume `x < X`; `x ≤ X` would do, but every use has `x < X`.
* The fields `disjoint`, `isCompact₂`, `tendsto₂` of `IsBadQuintuple` are unused in Lemma 2, as its docstring says (they are data of the paper).
* `check_statements.py impl-complete` reports 5 items, all intended: the four removed lemmas and the private statement of Q3.

## Not checked
* `exact?` was not run statement by statement; the search for duplicates was by name and keyword.

## Seen in files of other groups (not touched)
* `Discs/Basic.lean` has `graphPt_re`, `graphPt_im`; other files prove the same by `simp [graphPt]`. They would belong next to `graphPt`.
* `Arcs.lean` repeats inline the disjointness of two graphs (`disjoint_graphPt_image`, private in `TangentGraphs`).
* `Arcs.lean`, `isRelClosed_of_isCompact_insert`, is the argument of `TangentGraphs.isRelClosed_graph`.
