# rv1: Defs, M01, M02, M03, M07

Referee report on the scaffold, 2026-12-22. Checked against the PDF, by hand, with small numerics (`scratch/rv1/num.py`) and with two Lean files (`scratch/rv1/Red2.lean` compiles without `sorry`; `Vis.lean` tests which names
are visible with the present imports; `Red.lean` is an earlier version, only its `aeDiff` is of interest).

| Part | Verdict |
|---|---|
| Defs | accept |
| M01 Basic, Aronszajn | accept; one statement with three superfluous hypotheses (1) |
| M02 Localization | accept; two hypotheses can be weakened (2, 3); library names to correct (8) |
| M03 Reduction | accept; one lemma is already in Tau Ceti (4); two steps of the proof need another route or name (9, 10) |
| M07 SectorSolution, Transversal | accept; superfluous hypotheses (2, 5, 6, 7); a missing import (11) |

**No blocker, no major.** Every statement is true as written in Lean and I found no counterexample. All the estimates were recomputed and are right. Findings 1-6 change statements, so they must be decided before the freeze.

## A. Statements: hypotheses that are not needed (all minor)
1. **`isBSPair_neg_conj_image_iff`**: `hO`, `h₁`, `h₂` are not needed. For an arbitrary set `U`, if `f` is `DifferentiableOn ℂ` on `U`, then `z ↦ conj (f (-conj z))` is so on the image of `U` (proved: `reflect` in `scratch/rv1/Red2.lean`), and
   `z ↦ -conj z` is an involution of `ℂ`, so images commute with `\` and `∪`.
   Fix: `theorem isBSPair_neg_conj_image_iff : IsBSPair (c '' O) (c '' S₁) (c '' S₂) ↔ IsBSPair O S₁ S₂` with `c = fun z ↦ -conj z` and no hypothesis; use `reflect` in the proof. (With the hypotheses kept, the statement is also right.)
2. **`isBSPair_inter_iff`, `isBSPair_of_isTransversalAt`, `splitsBoundedly_of_isTransversalAt`**: one bounded set is enough. In the written proof `k` is compact if one closure is, and a compact and a disjoint closed set are at a positive distance;
   `isBSPair_of_dist_pos` asks only for `S₁` bounded. (One is necessary: the Poincaré pair cut off near `0` has `k = ∅`, `v = ∅`.)
   Fix: delete `hb₂` in the first two; in the third keep only `hb₂ : IsBounded G₂` (`S₁ = G₂ \ G₁`). Replace "both closures are compact" in M02 by "`Clos S₁'` is compact and `Clos S₂'` closed".
3. **`exists_preseparation`**: `ContDiff ℝ ∞ κ` can be `ContDiff ℝ 1 κ`; the proof uses only that `κf` is `C¹` and `∂̄κ` continuous. Fix: put `1`; callers use `.of_le`. Optional.
4. **`ae_differentiableAt_of_locallyLipschitzOn`** duplicates `LocallyLipschitzOn.ae_differentiableAt_of_mem` of `TauCeti.Analysis.Calculus.Rademacher` (compiled in the store). Fix: delete it and cite the Tau Ceti theorem in M03 and M05, or
   keep it with the proof `(ae_restrict_iff' hO.measurableSet).2 (hu.ae_differentiableAt_of_mem hO)` (checked).
5. **`isBSPair_of_isTransversalAt`, `splitsBoundedly_of_isTransversalAt`**: `hfin` follows from the other hypotheses. If `p, q ∈ k`, `0 < |q − p| < δ_p`, take `z ∈ S₁`, `w ∈ S₂` tending to `q`: `c|q − p| ≤ 0`. So `k` is discrete, and compact because
   one set is bounded (proved: `finite_of_angle` in `Red2.lean`). Fix: delete `hfin` in both, say in the docstring that the common points are then finitely many, and use `finite_of_angle` in the proof.
6. **`sectorSolution_spec`**: `h₁` (`χ₁ = 1` near `0`) is not needed with the splitting that M06 uses: a.e. in `ℂ⁺`, `ρ = ρ₁ + ρ₂`, `ρ₁ = f χ₁ ∂̄χ₀` (supported in the sector, `≤ C/|z|`, bounded support) and `ρ₂ = f χ₀ ∂̄χ₁` (bounded, bounded support).
   Fix: delete `h₁` and replace in M07 "`ρ₁ = ρ·1_{|z|<r₀}`" by this splitting (both functions extended by `0` off `ℂ⁺`; `sectorSolution` depends only on the a.e. class of `ρ`). The remark "`χ₁ = 1` near `0`" of the paper is for (3) only.
7. **`isWeakDbarSol_sectorSolution`, `exists_norm_sectorSolution_le`**: `h0 : 0 ∉ O` can be derived. In the first, if `0 ∈ O`, taking `ζ = s(z)` in `h` (after the choice of one null set for all `ζ`) gives `ρ = 0` a.e. near `0`, and the correction is holomorphic there. In
   the second, `u(0) = 0`, since `(s/z)·ρ/(0 − s) = −ρ/z` is the integrand of `C[ρ](0)`. Fix: optional; I would drop `h0` in the second (one line) and keep it in the first, where it is natural.

## B. Proofs and references (minor)
8. **M02, names.** `exists_contDiff_tsupport_subset` (Mathlib) is only for a neighbourhood of a point, `exists_contMDiff_...` and `IsCompact.exists_infDist..` are not names. Use `IsCompact.exists_contDiff_cutoff`
   (`TauCeti.Analysis.Calculus.BumpFunction.Cutoff`, compiled): for `K` compact, `K ⊆ U` open it gives `κ` smooth, `K ⊆ interior (κ ⁻¹' {1})`, `HasCompactSupport κ`, `tsupport κ ⊆ U`. This is what is needed in `isBSPair_of_dist_pos`,
   `isBSPair_inter_iff` and in the reduction to one point of M07. `Disjoint.exists_thickenings` exists.
   In `IsBSPair.inter` write `W₁ = (O \ ((S₁ ∪ S₂) ∩ v)) \ S₂`; the printed brackets mean another set.
9. **M03, `isBSPair_of_exists_bounded_solution`.** `LocallyLipschitzOn.mul` of Mathlib is the lemma for the group operation (its additive form is the sum); there is no lemma for products of functions `ℂ → ℂ` or `ℂ → ℝ`. The product is not needed here: apply
   `isWeakDbarSol_dbar_of_locallyLipschitzOn` to `cplx χ` on `O \ S` and then `IsWeakDbarSol.mul_of_differentiableOn` (toolkit) with `H = f`; this gives `∂̄(fχ) = f ∂̄χ` weakly. The product `χ₀χ₁` in M05 and M07 does need a
   lemma: add to `Reduction.lean` one public lemma "the product of two real functions locally Lipschitz on `S` is locally Lipschitz on `S`".
10. **M03, `isWeakDbarSol_dbar_of_locallyLipschitzOn`.** The Tau Ceti lemma "locally Lipschitz with compact support is Lipschitz" is in a module that is not compiled (`Topology.MetricSpace.Lipschitz.CompactSupport`). A shorter way without the cutoff `θ`: let
    `Q = tsupport α`, `Q' = cthickening r Q ⊆ O` compact (`IsCompact.exists_cthickening_subset_open`); `u` is Lipschitz on `Q'` (`LocallyLipschitzOn.exists_lipschitzOnWith_of_compact`, Mathlib); extend `Re u`, `Im u` from `Q'` by
    `LipschitzOnWith.extend_real`; the extension agrees with `u` near every point of `Q`, so the derivatives agree there, and `LipschitzWith.integral_lineDeriv_mul_eq` applies.
11. **Imports.** `Transversal.lean` does not see `isBSPair_inter_iff`, `isBSPair_of_dist_pos`, `exists_preseparation` (tested: unknown identifiers; the import in `SectorSolution.lean` is not public). Add `import SeparationOfSingularities.Localization`.
    Also needed: `TauCeti.Analysis.Calculus.BumpFunction.Cutoff` (Localization, Transversal), `TauCeti.Analysis.Complex.Pompeiu.Pointwise` (Localization, for `continuous_cauchyTransform_of_norm_le`), `TauCeti.Analysis.Calculus.Rademacher`
    (Reduction), `AnalysisToolkit.Complex.Polar` (SectorSolution). All are compiled. Say in `GUIDE_impl.md` that non-public imports may be added.
12. **M07, one point.** The bound `|∇χ₀| ≤ 6/(c'|z|)` is right as a pointwise bound. For `norm_fderiv_le_of_lipschitzOn` one needs a Lipschitz constant on a ball: on `ball z (|z|/2)`, `|q(a) − q(b)| ≤ 2|a−b|/|a| ≤ 4|a−b|/|z|`, so `χ₀` is
    `12/(c'|z|)`-Lipschitz there. Write this. It also gives that `χ₀` is locally Lipschitz off `0`.
13. **M07, one point.** Say that `0 ∈ Clos (S₁ ∩ D_p)` stays true after the reduction (it gives `infDist z S₁ ≤ |z|` and `S₁ ≠ ∅`), and that one replaces `c` by `min c 1` in both conditions.
14. **`exists_lintegral_sector_kernel_le`**, docstring: the integral is over `ℂ`, not over `|z| < R`. Fix: delete "`_{|z| < R}`". (Constants recomputed: `2π + 4π + 2π`, so `K = 8π`; numerically the best `K` is about `9.87`.)
15. **M01, reflection.** `DifferentiableAt.conj_conj` exists and is enough for open sets; with finding 1 use `reflect`.
16. **README, section 2.** Add to the list of changes: in Section 1.6 the kernel `1/|ζ − z̄|` is replaced by `1/(c(|ζ| + |z|))` and `z̄` by a general reflected point `s(z)`, so that the same estimate gives the transversal pairs. (It is in `NOTEBOOK.md`, 3.6 and 3.8.)
17. **NOTEBOOK 2.1**: the rays `η = kζ`, `η = k₁ζ` are on p. 67, not p. 68 (the sentence on `χ` is on p. 68).

## C. What was checked
* **Defs.** `IsJordanDomain` is the interior of a Jordan curve (a bounded connected open set with boundary `J` is open and closed in `ℂ \ J`, so it is the bounded component). `IsRelClosed`, `IsBSPair`, the Carleson boxes of p. 71, `sector`,
  `upperSector`, (17) and the arcs of 3.1 agree with the paper. The condition `Hε` with `ε` large or `H < 0` does no harm. `unitTangent` never divides by `0` for an `IsArc`.
* **M01.** `isBSPair_image_iff` holds for arbitrary sets `O`, `O'`; `S_j ⊆ O` is needed (points outside `O` may be sent into `O'`). `isBSPair_diff_inter_iff` is an identity of sets. `theorem1`: the cocycle with index `Bool` satisfies
  `c_ij + c_jk + c_ki = 0`, `exists_differentiableOn_sub_eq_of_cocycle` exists with the quoted form; `f₁ = b_true`, `f₂ = −b_false`.
* **M02.** Signs `∂̄C[ρ] = ρ`, `T = κf̃ − C[ρ]`, `r = (1−κ)f̃ + C[ρ]` right; the sets are right. The bound of the Cauchy transform: `6MR` for `|w| ≤ 2R`, `MR` for `|w| > 2R`; true also for non-measurable `ρ` (the integral is `0`) and `R < 0`.
  `IsBSPair.inter`: disjointness is used where the text says and should be kept: when `S₁ ∩ S₂` is large the proof breaks at the points of `S₁ ∩ S₂ \ v`. The localization theorem is false for two unbounded sets, so a boundedness hypothesis is needed.
* **M03.** The values of `f` on `S` do not matter; `S₁ ∩ S₂ = ∅` follows from (3). The gluing of the two Weyl representatives is complete. `two_mul_norm_dbar_cplx` holds also where `χ` is not differentiable.
* **M07.** The identity before (10), I, II, III, `|ζ − z̄| ≥ (1 + 2/κ)⁻¹(|ζ| + |z|)` with `κ = k/√(1+k²)` for `ζ ∈ ℂ⁺` and `z` in the corridor; the bounds of `C[ρ₂]` and of the correction. The sign erratum of 1.6 is right. Transversal: `c' = c/(1+c)`, the reflected point `|z|e`
  (`c'' = min(1/3, 1/(1 + 2/c))`), the induction over the common points, Polyakov's half-discs (`c = 1/√2`) and the two discs (`c = 1/10`; numerically the angle constant near `i` is about `1` and the cone constant about `0.7`).
