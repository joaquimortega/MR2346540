/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Complex.CauchyTransform
public import SeparationOfSingularities.Corridor
import SeparationOfSingularities.Localization
import SeparationOfSingularities.Reduction

/-!
# An explicit solution for a tangential corridor (Section 1.7)

Here `g ≥ 0` is of class `C^{1+ε}`, `g = 0` on `(-∞, 0]` and `g > 0` on `(0, ∞)`. The function `u(ζ)
= (1/π) ∫_{ℂ⁺} f ∂̄χ / (ζ - z) dA + (c / 2πi) ∫_{γ̄₁} f(z̄) dz / (ζ - z)`, where `γ̄₁` is the
reflected graph `ξ ↦ ξ - i g(ξ)`, `0 ≤ ξ ≤ b`, solves `∂̄u = f ∂̄χ` in `ℂ⁺` for every constant `c`.
**It is bounded for `c = 1`.** The paper prints `c = μ`, for which it is in general not bounded, for
example for `f = 1`, unless `μ = 1`.
-/

@[expose] public noncomputable section

open Complex Set MeasureTheory Metric Filter Topology UpperHalfPlane AnalysisToolkit
open scoped ENNReal ComplexConjugate Real

namespace SepSing

/-- The contour integral `∫_{γ̄₁} f(z̄) dz / (ζ - z)` over the reflected graph `z = ξ - i g(ξ)`,
`0 ≤ ξ ≤ b`. -/
def reflectedIntegral (f : ℂ → ℂ) (g : ℝ → ℝ) (b : ℝ) (ζ : ℂ) : ℂ :=
  ∫ ξ in (0 : ℝ)..b, f (graphPt g ξ) * (1 - ((deriv g ξ : ℝ) : ℂ) * I) / (ζ - conj (graphPt g ξ))

/-- The function of Section 1.7, with a coefficient `c` in front of the contour integral. -/
def corridorSolution (c : ℂ) (f ρ : ℂ → ℂ) (g : ℝ → ℝ) (b : ℝ) (ζ : ℂ) : ℂ :=
  TauCeti.cauchyTransform (upperHalfPlaneSet.indicator ρ) ζ +
    c / (2 * π * I) * reflectedIntegral f g b ζ

/-- The hypotheses on `g` in Section 1.7: `g ∈ C^{1+ε}(ℝ)`, `g = 0` on `(-∞, 0]` and `g > 0` on
`(0, ∞)`. -/
structure IsCorridorProfile (g : ℝ → ℝ) (ε : ℝ) : Prop where
  /-- `ε > 0`. -/
  eps_pos : 0 < ε
  /-- `g` is of class `C¹`. -/
  contDiff : ContDiff ℝ 1 g
  /-- `g'` is Hölder continuous with exponent `ε` on the bounded intervals. -/
  holder : ∀ B : ℝ, ∃ H : ℝ, ∀ s ∈ Icc (-B) B, ∀ t ∈ Icc (-B) B,
    |deriv g s - deriv g t| ≤ H * |s - t| ^ ε
  /-- `g` vanishes on `(-∞, 0]`. -/
  eq_zero : ∀ t ≤ 0, g t = 0
  /-- `g` is positive on `(0, ∞)`. -/
  pos : ∀ t, 0 < t → 0 < g t

variable {g : ℝ → ℝ} {ε : ℝ}

/-- `|g'| ≤ C g^{ε/(1+ε)}` on `(-∞, B]` for a non-negative function of class `C^{1+ε}`. -/
theorem IsCorridorProfile.exists_abs_deriv_le (hg : IsCorridorProfile g ε) (B : ℝ) :
    ∃ C : ℝ, ∀ t ≤ B, |deriv g t| ≤ C * g t ^ (ε / (1 + ε)) := sorry

/-- The hypotheses of Section 1.7 on the cutoff function `χ = χ₀ χ₁`, the sets and `f`: `χ₁` is of
class `C¹` with compact support and is `1` on the corridor over `(0, b)`, the sets are separated by
the corridor, and `f` is bounded in `ℂ⁺` and analytic off `S₁ ∪ S₂`. -/
structure CorridorData (S₁ S₂ : Set ℂ) (f : ℂ → ℂ) (g : ℝ → ℝ) (μ b : ℝ) (χ₁ : ℂ → ℝ) : Prop where
  /-- `μ > 0`. -/
  mu_pos : 0 < μ
  /-- `b > 0`. -/
  b_pos : 0 < b
  /-- `χ₁` is of class `C¹`. -/
  contDiff : ContDiff ℝ 1 χ₁
  /-- `χ₁` has compact support. -/
  hasCompactSupport : HasCompactSupport χ₁
  /-- `χ₁ = 1` in a neighbourhood of each point of the corridor over `(0, b)`. -/
  eq_one : ∀ z : ℂ, z.re ∈ Ioo 0 b → g z.re < z.im → z.im < (1 + μ) * g z.re → χ₁ z = 1
  /-- `S₁` is relatively closed in `ℂ⁺`. -/
  relClosed₁ : IsRelClosed S₁ upperHalfPlaneSet
  /-- `S₂` is relatively closed in `ℂ⁺`. -/
  relClosed₂ : IsRelClosed S₂ upperHalfPlaneSet
  /-- `S₁` lies below the corridor. -/
  below : ∀ z ∈ S₁, z.im < g z.re
  /-- `S₂` lies above the corridor. -/
  above : ∀ z ∈ S₂, (1 + μ) * g z.re < z.im
  /-- `f` is measurable (it is `0` on `S₁ ∪ S₂` in the paper). -/
  aestronglyMeasurable : AEStronglyMeasurable f (volume.restrict upperHalfPlaneSet)
  /-- `f` is bounded in `ℂ⁺`. -/
  exists_bound : ∃ M : ℝ, ∀ z ∈ upperHalfPlaneSet, ‖f z‖ ≤ M
  /-- `f` is analytic off `S₁ ∪ S₂`. -/
  differentiableOn : DifferentiableOn ℂ f (upperHalfPlaneSet \ (S₁ ∪ S₂))

variable {S₁ S₂ : Set ℂ} {f : ℂ → ℂ} {μ b : ℝ} {χ₁ : ℂ → ℝ}

/-- For every constant `c`, the function of Section 1.7 solves `∂̄u = f ∂̄χ` in `ℂ⁺`. -/
theorem isWeakDbarSol_corridorSolution (hg : IsCorridorProfile g ε)
    (h : CorridorData S₁ S₂ f g μ b χ₁) (c : ℂ) :
    let ρ : ℂ → ℂ := fun z ↦ f z * dbar (cplx fun z ↦ corridorCutoff g μ z * χ₁ z) z
    IsWeakDbarSol upperHalfPlaneSet (corridorSolution c f ρ g b) ρ := sorry

/-- **Section 1.7, corrected.** The function of Section 1.7 with the coefficient `1 / 2πi` in front
of the contour integral (instead of `μ / 2πi`) is bounded in `ℂ⁺` by `K sup |f|`, where `K` does not
depend on `f` nor on the sets. -/
theorem exists_norm_corridorSolution_le (hg : IsCorridorProfile g ε) (μ b : ℝ) (χ₁ : ℂ → ℝ) :
    ∃ K : ℝ, ∀ (S₁ S₂ : Set ℂ) (f : ℂ → ℂ) (M : ℝ), CorridorData S₁ S₂ f g μ b χ₁ →
      (∀ z ∈ upperHalfPlaneSet, ‖f z‖ ≤ M) →
      let ρ : ℂ → ℂ := fun z ↦ f z * dbar (cplx fun z ↦ corridorCutoff g μ z * χ₁ z) z
      ∀ ζ ∈ upperHalfPlaneSet, ‖corridorSolution 1 f ρ g b ζ‖ ≤ K * M := sorry

/-- **The splitting operator of Section 1.7.** If `S₁` and `S₂` are bounded and separated by the
corridor of a function `g` as above, there are linear operators `f ↦ f₁`, `f ↦ f₂` with
`f = f₁ + f₂` and `sup |f_j| ≤ K sup |f|`. -/
theorem exists_linearMap_splitting (hg : IsCorridorProfile g ε) (hμ : 0 < μ)
    (h₁ : IsRelClosed S₁ upperHalfPlaneSet) (h₂ : IsRelClosed S₂ upperHalfPlaneSet)
    (hb₁ : Bornology.IsBounded S₁) (hb₂ : Bornology.IsBounded S₂)
    (hS₁ : ∀ z ∈ S₁, z.im < g z.re) (hS₂ : ∀ z ∈ S₂, (1 + μ) * g z.re < z.im) :
    ∃ (T₁ T₂ : hInfSubmodule (upperHalfPlaneSet \ (S₁ ∪ S₂)) →ₗ[ℂ] ℂ → ℂ) (K : ℝ),
      ∀ (f : hInfSubmodule (upperHalfPlaneSet \ (S₁ ∪ S₂))) (M : ℝ),
        (∀ z ∈ upperHalfPlaneSet \ (S₁ ∪ S₂), ‖(f : ℂ → ℂ) z‖ ≤ M) →
          IsHInf (T₁ f) (upperHalfPlaneSet \ S₁) ∧ IsHInf (T₂ f) (upperHalfPlaneSet \ S₂) ∧
          (∀ z ∈ upperHalfPlaneSet \ S₁, ‖T₁ f z‖ ≤ K * M) ∧
          (∀ z ∈ upperHalfPlaneSet \ S₂, ‖T₂ f z‖ ≤ K * M) ∧
          ∀ z ∈ upperHalfPlaneSet \ (S₁ ∪ S₂), (f : ℂ → ℂ) z = T₁ f z + T₂ f z := sorry

/-- **The formula printed in Section 1.7 is wrong unless `μ = 1`**: for `f = 1`, the function with
the coefficient `μ / 2πi` is unbounded in `ℂ⁺`. -/
theorem corridorSolution_printed_unbounded (hg : IsCorridorProfile g ε)
    (h : CorridorData S₁ S₂ 1 g μ b χ₁) (hμ : μ ≠ 1) :
    let ρ : ℂ → ℂ := fun z ↦ dbar (cplx fun z ↦ corridorCutoff g μ z * χ₁ z) z
    ¬ ∃ M : ℝ, ∀ ζ ∈ upperHalfPlaneSet, ‖corridorSolution (μ : ℂ) 1 ρ g b ζ‖ ≤ M := sorry

end SepSing
