# Quality pass, group D
Files: `Arcs`, `JordanDomains`, `Discs`, `Discs/Basic`, `Discs/Cauchy`, `Poincare`, `Errata`. No theorem of the comparator was changed.

## Q1 Library duplicates
* `exists_graph_primitive`: the growth estimate is now `mul_sub_le_image_sub_of_le_deriv` of Mathlib.
* `exact?` found nothing for `exists_pos_forall_le` (proof shortened with `Finset.min'`), `exists_continuous_eqOn`, `abs_re_sub_le`;
  it timed out on `integral_inv_sq_add_sq`. `isOpen_sector` of Tau Ceti is about another set.
* Not checked with `exact?`: the other helpers. `exists_singular_part` keeps its own circle integrals (see M13).

## Q2 Project duplicates
* `isArc_of_hasDerivAt`, `isHolderFlatAtZero_of_hasDerivAt`: moved from `Errata` to `Arcs`, public; the parabolas and polynomials
  of `JordanDomains` now use them.
* New single copies of repeated arguments: `IsRelClosed.inter_isClosed` (3 copies), `IsFlatAtZero.tendsto_div` (2),
  `isOpen_sector` (4), `IsArc.re_sq_add_im_sq_unitTangent` (2), `DiscData.antitone_add_r`/`antitone_sub_r` (2),
  `SingularParts.differentiableOn_side`, `norm_sub_conj`.
* Left for other groups: the openness of a sector is proved inline in `TangentGraphs` (it could use `isOpen_sector`, which
  would have to move below both); `graphPt_re`, `graphPt_im` are public in `Discs/Basic`, while `Arcs`, `JordanDomains` and
  `GraphFunctions`/`TangentGraphs` prove the same inline: they belong in a low file next to `graphPt` (`Defs` is fixed).

## Q3 Hypotheses and imports
* Removed the unused `[l.NeBot]` of `liminf_div_one_sub_eq_zero`, and the unused `_hp` of `SingularParts.summable_bound`
  (now `DiscData.summable_bound`).
* `Errata` imports `Arcs`. Minimality of the imports was not checked.

## Q4 Proofs
* Split: `exists_graph`, `isJordanDomain_between_aux`, `theorem8`, `integral_line_eq_zero_of_decay`,
  `norm_le_of_log_growth_sector`. A dead `have` in `circleCauchy_sub_eq` removed.
* `linter.flexible` on scratch copies of all seven files: no warning.
* Kept at 70–92 lines, no natural lemma: `theorem8` (90), `exists_graph_primitive`, `exists_singular_part`,
  `exists_norm_integral_verticalLine_le`, `eq_integral_verticalLine`, `not_splitsBoundedly_of_not_isBSPair`.

## Q5 Names and docstrings
Module docstrings of `Arcs`, `JordanDomains`, `Discs`, `Discs/Cauchy`, `Errata` list the main results.

## Q6 Blueprint
Implementation notes of M11–M14 updated.

## Changed public declarations
| declaration | change |
|---|---|
| `IsRelClosed.inter_isClosed` | new (`Arcs`) |
| `isArc_of_hasDerivAt` | was private in `Errata`; public in `Arcs` |
| `isHolderFlatAtZero_of_hasDerivAt` | was private in `Errata`; public in `Arcs` |
| `IsFlatAtZero.tendsto_div` | new (`Arcs`) |
| `isOpen_sector` | new (`Discs/Cauchy`) |

`check_statements.py impl-complete .` reports 4 items, all private and intended: the statement of `liminf_div_one_sub_eq_zero`,
`SingularParts.summable_bound` renamed, and the two criteria of `Errata` made public in `Arcs`.
