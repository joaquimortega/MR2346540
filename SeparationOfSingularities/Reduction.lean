/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Complex.WeakDbar
public import SeparationOfSingularities.Basic

/-!
# Reduction to a `∂̄`-problem (Section 1.1)

* A locally Lipschitz function `u` solves `∂̄u = dbar u` in the sense of distributions, where
  `dbar u` is the pointwise derivative, which exists almost everywhere.
* If `χ` is a bounded locally Lipschitz function with `χ = 0` near `S₁` and `χ = 1` near `S₂`, and
  `∂̄u = f ∂̄χ` has a bounded solution for every `f ∈ H^∞(O \ (S₁ ∪ S₂))`, then `(S₁, S₂)` is a
  bs-pair in `O`.
-/

public section

open Complex Set MeasureTheory Metric Filter Topology AnalysisToolkit
open scoped ENNReal ComplexConjugate Real NNReal

namespace SepSing

variable {O S₁ S₂ U₁ U₂ : Set ℂ}

/-- A function that is locally Lipschitz on an open set is differentiable at almost every point. -/
theorem ae_differentiableAt_of_locallyLipschitzOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {u : ℂ → E} (hO : IsOpen O)
    (hu : LocallyLipschitzOn O u) : ∀ᵐ z ∂volume.restrict O, DifferentiableAt ℝ u z := sorry

/-- A locally Lipschitz function on an open set is a weak solution of `∂̄u = dbar u`. -/
theorem isWeakDbarSol_dbar_of_locallyLipschitzOn {u : ℂ → ℂ} (hO : IsOpen O)
    (hu : LocallyLipschitzOn O u) : IsWeakDbarSol O u (dbar u) := sorry

/-- `2 |∂̄χ| = |∇χ|` for a real function `χ` (also where `χ` is not differentiable: both sides are
`0`). -/
theorem two_mul_norm_dbar_cplx (χ : ℂ → ℝ) (z : ℂ) :
    2 * ‖dbar (cplx χ) z‖ = ‖fderiv ℝ χ z‖ := sorry

/-- **Section 1.1.** Let `χ` be bounded and locally Lipschitz in `O`, `χ = 0` near `S₁` and `χ = 1`
near `S₂`. If for every `f ∈ H^∞(O \ S)` the equation `∂̄u = f ∂̄χ` has a bounded solution in `O`,
then `(S₁, S₂)` is a bs-pair in `O`. (On `S = S₁ ∪ S₂` the values of `f` do not matter, because
`∂̄χ = 0` there.) -/
theorem isBSPair_of_exists_bounded_solution (hO : IsOpen O) (h₁ : IsRelClosed S₁ O)
    (h₂ : IsRelClosed S₂ O) {χ : ℂ → ℝ} (hχ : LocallyLipschitzOn O χ)
    (hb : ∃ C : ℝ, ∀ z ∈ O, |χ z| ≤ C) (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (hSU₁ : S₁ ⊆ U₁)
    (hSU₂ : S₂ ⊆ U₂) (hχ₁ : ∀ z ∈ O ∩ U₁, χ z = 0) (hχ₂ : ∀ z ∈ O ∩ U₂, χ z = 1)
    (h : ∀ f : ℂ → ℂ, IsHInf f (O \ (S₁ ∪ S₂)) →
      ∃ u : ℂ → ℂ, IsWeakDbarSol O u (fun z ↦ f z * dbar (cplx χ) z) ∧
        ∃ M : ℝ, ∀ᵐ z ∂volume.restrict O, ‖u z‖ ≤ M) :
    IsBSPair O S₁ S₂ := sorry

end SepSing
