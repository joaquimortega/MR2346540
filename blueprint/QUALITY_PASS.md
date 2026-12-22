# Quality pass (criteria of Tau Ceti)

Final pass (December 2026) on the finished formalization, starting at the tag `impl-complete`, on which comparator had already accepted the 47 main theorems. Four agents worked on
disjoint groups of files (guide: `GUIDE_quality.md`); the coordinator merged them, unified the duplicates between groups and repeated the checks on the whole library.

## Checks on the final tree
* `grep` finds no `sorry`, `admit`, `axiom`, `native_decide`, `set_option`, `nolint`, `maxHeartbeats`, `have _ :=` or hidden hypotheses `_h` in `SeparationOfSingularities/`.
* The axioms of the 47 main theorems are `propext`, `Classical.choice`, `Quot.sound`.
* The full build gives no warning, with the Mathlib standard linter set (`weak.linter.mathlibStandardSet`), apart from the intended `sorry`s of `SepSingChallenge.lean`.
* `#lint in SeparationOfSingularities` (14 linters): 0 errors in 732 declarations and 437 generated ones.
* `linter.flexible`, run by hand on copies of the 29 files: no warning.
* Lines have at most 100 characters; the longest file has 1082 lines (`Discs.lean`). The longest declaration is `theorem8`, 90 lines; all others have at most 84.
* No theorem of `comparator/config.json` changed. Two of them had lost a superfluous hypothesis before the pass: `lemma1` (`A ∈ K`) and `section3_2_splits_of_tangent` (`φ₁ < φ₂`).
* `NatBinders.lean` (natural or integer variables in the statements): only the indices of the discs and of their sequences.

## Q1. Library duplicates
* Replaced: the four lemmas of `Cells` on the length of curves and `μH[1]`, about 110 lines (Mathlib `IsPreconnected.edist_le_hausdorffMeasure`, Tau Ceti `ContinuousOn.eVariationOn_eq_hausdorffMeasure_image`); a growth
  estimate in `Arcs` (Mathlib `mul_sub_le_image_sub_of_le_deriv`); the continuous extension from an interval in `JordanDomains` (Tau Ceti `ContinuousOn.exists_continuous_eqOn_Icc`).
* Kept: `locallyLipschitzOn_mul_real` (Mathlib's product lemma is for seminormed groups), `differentiableOn_reflect` (Mathlib's version is pointwise), the lemmas on `IsRelClosed`, a notion of this project.
* The search was by name and keyword in Mathlib, Tau Ceti and AnalysisToolkit. `exact?` was run only on a few general lemmas (locally Lipschitz products, measurability of derivatives, extension from an interval, positive distance, the integral of
  `1/(s² + (y−η)²)`, bounds on real parts, lower bounds of sequences); two of these runs failed or timed out. A search of this kind does not prove that there are no other duplicates.

## Q2. Project duplicates
One public copy, in the lowest file:
* `Basic`: `IsRelClosed.union`, `.inter`, `.diff`, `isRelClosed_sdiff`; `graphPt_re`, `graphPt_im`, `disjoint_graphPt_image`; `isOpen_sector`. The openness of `O \ (S₁ ∪ S₂)` is `(h₁.union h₂).isOpen_diff hO` in most places.
* `Reduction`: `measurable_dbar` (4 copies). `SectorSolution`: `integrable_of_norm_le_div_norm`.
* `Corridor`: the values of the cutoff function below and above the corridor, Fubini's theorem over `ℂ`.
* `CorridorSolution/Defs`: `IsCorridorProfile.nonneg`, `.hasDerivAt`.
* `Arcs`: `isArc_of_hasDerivAt`, `isHolderFlatAtZero_of_hasDerivAt`, `IsFlatAtZero.tendsto_div`.

Private helpers replace repeated arguments inside the files, for example `circleIntegral_deriv_div` in `Cells` (`∮ dΦ/(Φ − w) = 2πi`, three uses).
Kept: `isRelClosed_graph` (`TangentGraphs`) and `isRelClosed_of_isCompact_insert` (`Arcs`) have similar short proofs, for different hypotheses.

## Q3. Hypotheses and imports
* Removed: `[l.NeBot]` in `liminf_div_one_sub_eq_zero`, `_hp` in `summable_bound`, `0 < x` in `square_subset_sector_inter_ball`; `corridorCutoff_eq_one` needs only `0 ≤ μ`.
* Kept on purpose: the fields `disjoint`, `isCompact₂`, `tendsto₂` of `IsBadQuintuple`, which are data of the paper and are not used in Lemma 2 (its docstring says so).
* Imports that arrive through `Defs` were removed in `Cells`, `NoSplitting`, `GraphFunctions/Basic`. `lake shake` found two more unneeded imports (`Reduction`, `CorridorSolution/Density`), removed; its
  other suggestions only exchange `public` imports for private ones, or the import of `Defs`, and were not applied.

## Q4. Proofs
Long proofs were split into named steps: `theorem4`, `theorem6`, `theorem8`, `exists_preseparation`, the kernel estimate of Section 1.6, the bounds of Section 1.7, `exists_graph`, the parametrization of Jordan domains, the Phragmén–Lindelöf step, and others.

## Q5. Names and docstrings
Every public declaration has a docstring. The module docstrings of the main files list the main results. No public declaration was renamed.

## Q6. Blueprint
The implementation notes of M01–M14 describe the final proofs; where the plan above them and the notes differ, the notes are right.

## Changes of public declarations
| Declaration | Change |
|---|---|
| `IsRelClosed.union`, `IsRelClosed.diff` | were private in `Localization`, now in `Basic` |
| `IsRelClosed.inter`, `isRelClosed_sdiff`, `disjoint_graphPt_image`, `isOpen_sector` | new in `Basic` |
| `graphPt_re`, `graphPt_im` | moved from `Discs/Basic` to `Basic` |
| `measurable_dbar`, `integrable_of_norm_le_div_norm` | new |
| `corridorCutoff_eq_zero`, `_eq_one`, `_eventuallyEq_zero`, `_eventuallyEq_one`, `lintegral_complex_eq_lintegral_lintegral` | public in `Corridor` |
| `IsCorridorProfile.nonneg`, `.hasDerivAt` | were private |
| `isArc_of_hasDerivAt`, `isHolderFlatAtZero_of_hasDerivAt` | were private in `Errata`, now in `Arcs` |
| `IsFlatAtZero.tendsto_div` | new in `Arcs` |
| `hausdorffMeasure_image_eq_eVariationOn` | removed, it is in the library |
