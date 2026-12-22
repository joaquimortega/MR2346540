# Formalization of Havin–Nersessian–Ortega-Cerdà, *Uniform estimates in the Poincaré–Aronszajn theorem* (2007)

A Lean 4 / Mathlib formalization of

> V. P. Havin, A. H. Nersessian, J. Ortega-Cerdà, *Uniform estimates in the Poincaré–Aronszajn theorem on the separation of singularities of analytic functions*,
> J. Anal. Math. **101** (2007), 65–93. MR2346540.

Page numbers are those of the journal. The formalization was directed by one of the authors (J. Ortega-Cerdà).

## What is proved

`(S₁, S₂)` is a *bounded separation pair* (bs-pair) in the open set `O` if every bounded analytic function in `O \ (S₁ ∪ S₂)` is a sum `f₁ + f₂` with `f_j` bounded and
analytic in `O \ S_j` (`IsBSPair`; for two open sets `G_j = O \ S_j`, `SplitsBoundedly`).

| Paper | Lean (namespace `SepSing`) |
|---|---|
| **Theorem 1** (Aronszajn), without bounds | `theorem1` |
| Section 1.1: a bounded solution of `∂̄u = f ∂̄χ` gives a splitting | `isBSPair_of_exists_bounded_solution` |
| **Theorem 2**: bounded solutions of `∂̄u = ρ` in the half-plane, by the formula of P. Jones (Section 1.5) | `theorem2`, `isWeakDbarSol_jonesSolution`, `exists_norm_jonesSolution_le` |
| **Theorems 3 and 4**, Examples 1–3: sets separated by a corridor `g(ξ) ≤ η ≤ (1+μ)g(ξ)` | `theorem3`, `theorem4`, `example1`, `example2`, `example3` |
| Section 1.6: an explicit solution for a sector | `sectorSolution_spec` |
| Section 1.7 (coefficient corrected): an explicit solution for a tangential corridor, and a linear splitting operator | `isWeakDbarSol_corridorSolution`, `exists_norm_corridorSolution_le`, `exists_linearMap_splitting` |
| Rotundity of cells, **Lemmas 1 and 2**, the scheme of Section 2.3 | `Cell.rotundity_le_one`, `Cell.rotundity_eq_one_iff`, `lemma1`, `lemma2`, `scheme_2_3_2` |
| **Theorems 5 and 6**: tangent graphs that are not bs-pairs | `theorem5`, `theorem6` |
| **Theorem 7**: all the bs-pairs of arcs of the half-plane that start at one point | `theorem7_I`, `theorem7_IIa`, `theorem7_IIb` |
| Section 3.2: intersections of Jordan domains (Figures 6–8 and the examples) | `section3_2_…`, `splitsBoundedly_of_isTransversalAt` |
| **Theorem 8**: two sequences of discs, and the note on their hyperbolic distance | `theorem8`, `DiscData.exists_pseudoHyperbolic_bounds` |
| Results that the paper quotes: localization, removal of common points, conformal invariance, sets at a positive distance, transversal pairs, the Poincaré pair [HN01]; Polyakov's splitting | `isBSPair_inter_iff`, `isBSPair_diff_inter_iff`, `isBSPair_image_iff`, `isBSPair_of_dist_pos`, `isBSPair_of_isTransversalAt`, `poincare_not_isBSPair`, `polyakov_splitsBoundedly` |
| Statements that are false as printed | `corridorSolution_printed_unbounded`, `theorem7_I_printed_false`, `section3_3_condition_printed_false`, `section3_3_inclusion_printed_false` |

The basic definitions are in [`SeparationOfSingularities/Defs.lean`](SeparationOfSingularities/Defs.lean).

**Not formalized**: the remark of the introduction that in the Poincaré situation there is no continuous linear splitting operator (Mitjagin–Henkin; the paper does not
use it), and the general results of Havin (2004) that the paper only mentions.

The proofs follow the paper. Where they differ, mostly to avoid boundary values of `H^∞` functions (Lemma 1, Theorem 8), the differences are listed in
[`blueprint/README.md`](blueprint/README.md), Section 2, and in [`NOTEBOOK.md`](NOTEBOOK.md), Section 4.

## What the formalization found

The main theorems are correct. [`NOTEBOOK.md`](NOTEBOOK.md) lists the corrections, clarifications and simplifications; the main ones:

- **Section 1.7**: the coefficient `μ/(2πi)` of the contour integral must be `1/(2πi)`; with the printed one the solution is unbounded for `f = 1`, unless `μ = 1`.
- **Theorem 7**: the arcs must have disjoint trajectories; `γ₁(t) ≠ γ₂(t)` is not enough.
- **Section 3.3**: the condition on the radii has the wrong signs, and `S₊ ⊂ A₂` must be `S₊ ⊂ A₃`.
- **Simplifications**: Theorem 8 follows from a reflection argument without (38), (42) and Phragmén–Lindelöf; Sections 2.4–2.5 can be done by an integration by parts, also for `C¹` functions.
  (These are described in the notebook; the formalized proofs are the ones of the paper.)

A corrected version of the paper is [`fixed/separation_of_singularities_fixed.pdf`](fixed/separation_of_singularities_fixed.pdf).

## Status

**No `sorry`, and no hypotheses from the literature**: the results that the paper quotes and uses are proved here or in the libraries. The 47 main theorems depend only on `propext`, `Classical.choice` and `Quot.sound`, and
[comparator](https://github.com/leanprover/comparator) accepts them against the self-contained file [`SepSingChallenge.lean`](SepSingChallenge.lean) (see [`comparator/README.md`](comparator/README.md)).
The library (about 15900 lines, 29 files) builds without warnings with the Mathlib standard linter set, and `#lint` reports no error; see [`blueprint/QUALITY_PASS.md`](blueprint/QUALITY_PASS.md).

## Building

Lean `v4.37.0-rc2`, [AnalysisToolkit](https://github.com/joaquimortega/AnalysisToolkit) `v0.2.0`, which brings Mathlib `a7bad5ae` and
[Tau Ceti](https://github.com/TauCetiProject/TauCeti) `b1f62893`.

```sh
lake exe cache get
lake build SeparationOfSingularities   # the Tau Ceti modules used are compiled on the first build (Carathéodory's theorem takes a while)
```

## Repository

| Path | Content |
|---|---|
| `SeparationOfSingularities/` | the formalization, one or more files per module (`blueprint/README.md`, Section 3) |
| `SepSingChallenge.lean`, `SepSingSolution.lean`, `comparator/` | self-contained statements of the main results and the comparator check |
| `blueprint/` | design, one detailed proof document per module, quality pass |
| `reviews/` | the independent reviews of the scaffold (rv1–rv4) |
| `NOTEBOOK.md` | mistakes, clarifications and simplifications |
| `fixed/` | the corrected paper (the TeX and the version with the changes in red are kept locally) |

Made with Claude Code: design by Claude Opus 5.6, independent reviews by Claude Opus 5.6, implementation by Claude Sonnet 5.6. License: Apache-2.0.
