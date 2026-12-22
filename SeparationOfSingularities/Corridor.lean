/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import SeparationOfSingularities.Defs

/-!
# The cutoff function of a corridor (Section 1.3)

For a non-negative Lipschitz function `g` on the line and `μ > 0`, the corridor is
`{ξ + iη : g(ξ) ≤ η ≤ (1 + μ) g(ξ)}`. The function `corridorCutoff g μ` is `0` below the corridor,
`1` above it, and linear in `η` across it. It is locally Lipschitz in the upper half-plane,
`|∇χ₀| ≤ C / η`, and `|∇χ₀| dA` is a Carleson measure.
-/

@[expose] public noncomputable section

open Complex Set MeasureTheory Metric Filter Topology UpperHalfPlane
open scoped ENNReal ComplexConjugate Real NNReal

namespace SepSing

/-- The function `χ₀` of Section 1.3: `0` for `η < g(ξ)`, `(η - g(ξ)) / (μ g(ξ))` in the corridor
`g(ξ) ≤ η ≤ (1 + μ) g(ξ)`, and `1` for `η > (1 + μ) g(ξ)`. -/
def corridorCutoff (g : ℝ → ℝ) (μ : ℝ) (z : ℂ) : ℝ :=
  if z.im < g z.re then 0
  else if z.im ≤ (1 + μ) * g z.re then (z.im - g z.re) / (μ * g z.re) else 1

variable {g : ℝ → ℝ} {μ : ℝ} {L : ℝ≥0}

/-- The hyperbolic width of the corridor is constant: the pseudo-hyperbolic distance in `ℂ⁺` of
`ξ + ig(ξ)` and `ξ + i(1 + μ)g(ξ)` is `μ / (2 + μ)`. -/
theorem pseudoHyperbolic_corridor {ξ η : ℝ} (hμ : 0 < μ) (hη : 0 < η) :
    ‖((ξ : ℂ) + η * I) - (ξ + ((1 + μ) * η : ℝ) * I)‖ /
      ‖((ξ : ℂ) + η * I) - conj ((ξ : ℂ) + ((1 + μ) * η : ℝ) * I)‖ = μ / (2 + μ) := sorry

/-- `0 ≤ χ₀ ≤ 1` in the upper half-plane. -/
theorem corridorCutoff_mem_Icc (hμ : 0 < μ) (hg : ∀ t, 0 ≤ g t) (z : ℂ) :
    corridorCutoff g μ z ∈ Icc (0 : ℝ) 1 := sorry

/-- `χ₀` is locally Lipschitz in the upper half-plane. -/
theorem locallyLipschitzOn_corridorCutoff (hμ : 0 < μ) (hg : ∀ t, 0 ≤ g t)
    (hL : LipschitzWith L g) : LocallyLipschitzOn upperHalfPlaneSet (corridorCutoff g μ) := sorry

/-- `∇χ₀ = 0` outside the closed corridor. -/
theorem fderiv_corridorCutoff_eq_zero (hμ : 0 < μ) (hg : ∀ t, 0 ≤ g t) (hgc : Continuous g) {z : ℂ}
    (hz : 0 < z.im) (h : z.im < g z.re ∨ (1 + μ) * g z.re < z.im) :
    fderiv ℝ (corridorCutoff g μ) z = 0 := sorry

/-- `|∇χ₀(ξ + iη)| ≤ K / g(ξ)` where `g(ξ) > 0`, with a constant `K` that depends only on `μ` and on
the Lipschitz constant of `g`. -/
theorem exists_norm_fderiv_corridorCutoff_le (hμ : 0 < μ) (hg : ∀ t, 0 ≤ g t)
    (hL : LipschitzWith L g) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z : ℂ, 0 < z.im → 0 < g z.re →
      ‖fderiv ℝ (corridorCutoff g μ) z‖ ≤ K / g z.re := sorry

/-- Condition (b) of Theorem 3 for `χ₀`: `|∇χ₀| ≤ C / η`. -/
theorem exists_norm_fderiv_corridorCutoff_mul_im_le (hμ : 0 < μ) (hg : ∀ t, 0 ≤ g t)
    (hL : LipschitzWith L g) :
    ∃ C : ℝ, ∀ z : ℂ, 0 < z.im → ‖fderiv ℝ (corridorCutoff g μ) z‖ * z.im ≤ C := sorry

/-- Condition (a) of Theorem 3 for `χ₀`: `|∇χ₀| dA` is a Carleson measure. -/
theorem isCarlesonHalfPlane_corridorCutoff (hμ : 0 < μ) (hg : ∀ t, 0 ≤ g t)
    (hL : LipschitzWith L g) :
    IsCarlesonHalfPlane ((volume.restrict upperHalfPlaneSet).withDensity
      fun z ↦ ‖fderiv ℝ (corridorCutoff g μ) z‖ₑ) := sorry

end SepSing
