/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module


public import SeparationOfSingularities.Basic
public import TauCeti.Analysis.Complex.Pompeiu.Basic
import AnalysisToolkit.Complex.CauchyTransform
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Complex.Pompeiu.Pointwise

/-!
# Localization of singularities

The results that the paper quotes from [HN01] and that are proved with the Vitushkin operator
`T_κ f = κ f - C[f ∂̄κ]`, where `C` is the Cauchy transform and `κ` a smooth function with compact
support:

* the *preseparation* `f = T + r`, where the singularities of `T` are in `supp κ` and those of `r`
  are off the set where `κ = 1` (Corollary 3.3 of [HN01], used in Section 3.2);
* sets at a positive distance form a bs-pair;
* the bs-property depends only on the germs of `S₁` and `S₂` at `k = Clos S₁ ∩ Clos S₂`.
-/

@[expose] public noncomputable section

open Complex Set MeasureTheory Metric Filter Topology
open scoped ENNReal Real

namespace SepSing

variable {O S S₁ S₂ v : Set ℂ}

/-- The Cauchy transform of a bounded function with bounded support is bounded in the plane. -/
theorem exists_norm_cauchyTransform_le {ρ : ℂ → ℂ} {M R : ℝ} (hM : ∀ᵐ z, ‖ρ z‖ ≤ M)
    (hR : Function.support ρ ⊆ closedBall 0 R) :
    ∃ C : ℝ, ∀ w, ‖TauCeti.cauchyTransform ρ w‖ ≤ C := sorry

/-- **Preseparation** (the Vitushkin operator; Corollary 3.3 of [HN01]). Let `f ∈ H^∞(O \ S)` and
let `κ` be a function of class `C¹` with compact support. Then `f = T + r` in `O \ S`, where `T` is
bounded and analytic in `O \ S` and off the support of `κ`, and `r` is bounded and analytic in `O \
S` and near the points of `O` in the interior of `{κ = 1}`. -/
theorem exists_preseparation (hO : IsOpen O) (hS : IsRelClosed S O) {f : ℂ → ℂ}
    (hf : IsHInf f (O \ S)) {κ : ℂ → ℝ} (hκ : ContDiff ℝ 1 κ) (hc : HasCompactSupport κ) :
    ∃ T r : ℂ → ℂ, IsHInf T ((tsupport κ)ᶜ ∪ (O \ S)) ∧
      IsHInf r (O \ (S \ interior {z | κ z = 1})) ∧ ∀ z ∈ O \ S, f z = T z + r z := sorry

/-- If `S₁`, `S₂` are relatively closed in `O`, `S₁` is bounded and `dist(S₁, S₂) > 0`, then `(S₁,
S₂)` is a bs-pair in `O`. -/
theorem isBSPair_of_dist_pos (hO : IsOpen O) (h₁ : IsRelClosed S₁ O) (h₂ : IsRelClosed S₂ O)
    (hb : Bornology.IsBounded S₁) {d : ℝ} (hd : 0 < d) (h : ∀ x ∈ S₁, ∀ y ∈ S₂, d ≤ dist x y) :
    IsBSPair O S₁ S₂ := sorry

/-- Two disjoint compact sets form a bs-pair in `ℂ`. -/
theorem isBSPair_of_isCompact (h₁ : IsCompact S₁) (h₂ : IsCompact S₂) (h : Disjoint S₁ S₂) :
    IsBSPair univ S₁ S₂ := sorry

/-- If `(S₁, S₂)` is a bs-pair in `O`, then so is `(S₁ ∩ v, S₂ ∩ v)` for every closed set `v`. -/
theorem IsBSPair.inter (hO : IsOpen O) (h₁ : IsRelClosed S₁ O) (h₂ : IsRelClosed S₂ O)
    (hd : Disjoint S₁ S₂) (hv : IsClosed v) (h : IsBSPair O S₁ S₂) :
    IsBSPair O (S₁ ∩ v) (S₂ ∩ v) := sorry

/-- **The localization theorem of [HN01].** Let `S₁`, `S₂` be disjoint and relatively closed in the
open set `O`, `S₁` bounded, and let `v` be a closed neighbourhood of `k = Clos S₁ ∩ Clos S₂`. Then
`(S₁, S₂)` is a bs-pair in `O` if and only if `(S₁ ∩ v, S₂ ∩ v)` is a bs-pair in `O`. -/
theorem isBSPair_inter_iff (hO : IsOpen O) (h₁ : IsRelClosed S₁ O) (h₂ : IsRelClosed S₂ O)
    (hb : Bornology.IsBounded S₁) (hd : Disjoint S₁ S₂)
    (hv : IsClosed v) (hk : closure S₁ ∩ closure S₂ ⊆ interior v) :
    IsBSPair O (S₁ ∩ v) (S₂ ∩ v) ↔ IsBSPair O S₁ S₂ := sorry

end SepSing
