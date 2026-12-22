/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Complex.WeakDbar
public import SeparationOfSingularities.Carleson
import AnalysisToolkit.Complex.CauchyTransform

/-!
# Bounded solutions of the `∂̄`-equation: the formula of Jones (Theorem 2, Section 1.5)

The kernel of the paper is written with a majorant `σ ≥ |ρ|` in the exponent, so that for a fixed
`σ` the solution is linear in `ρ`; the formula printed in the paper is the case `σ = |ρ|`. Any real
number `α > 0` gives a bounded solution.
-/

@[expose] public noncomputable section

open Complex Set MeasureTheory Metric Filter Topology UpperHalfPlane AnalysisToolkit
open scoped ENNReal ComplexConjugate Real

namespace SepSing

/-- The exponent `∫_{0 < Im w ≤ Im ζ} (-i / (z - w̄) + i / (ζ - w̄)) σ(w) dA(w)` of the kernel of
Jones. -/
def jonesExponent (σ : ℂ → ℝ) (z ζ : ℂ) : ℂ :=
  ∫ w in {w : ℂ | 0 < w.im ∧ w.im ≤ ζ.im}, (-I / (z - conj w) + I / (ζ - conj w)) * (σ w : ℂ)

/-- The kernel of Jones,
`(2i/π) (z - ζ)⁻¹ Im ζ (z - ζ̄)⁻¹ exp(α ∫_{Im w ≤ Im ζ} (-i/(z - w̄) + i/(ζ - w̄)) σ(w) dA(w))`. -/
def jonesKernel (σ : ℂ → ℝ) (α : ℝ) (z ζ : ℂ) : ℂ :=
  2 * I / π * (1 / (z - ζ)) * ((ζ.im : ℂ) / (z - conj ζ)) * exp (α * jonesExponent σ z ζ)

/-- The solution `u(z) = ∫_{Im ζ > 0} K(z, ζ) ρ(ζ) dA(ζ)` of `∂̄u = ρ`. -/
def jonesSolution (σ : ℂ → ℝ) (α : ℝ) (ρ : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∫ ζ in upperHalfPlaneSet, jonesKernel σ α z ζ * ρ ζ

/-- `∫ exp(-m(-∞, t]) dm(t) ≤ 1` for every finite measure on the line. This is the inequality of the
paper `∫₀^∞ f(r) exp(-∫₀^r f) dr ≤ 1`. -/
theorem lintegral_exp_neg_measure_Iic_le_one (m : Measure ℝ) [IsFiniteMeasure m] :
    ∫⁻ t, ENNReal.ofReal (Real.exp (-(m (Iic t)).toReal)) ∂m ≤ 1 := sorry

variable {σ : ℂ → ℝ} {α : ℝ} {ρ : ℂ → ℂ}

/-- The function of Jones solves `∂̄u = ρ` in the upper half-plane. -/
theorem isWeakDbarSol_jonesSolution (hα : 0 ≤ α) (hσ₀ : ∀ z, 0 ≤ σ z)
    (hσ : IntegrableOn σ upperHalfPlaneSet)
    (hC : IsCarlesonHalfPlane
      ((volume.restrict upperHalfPlaneSet).withDensity fun z ↦ ENNReal.ofReal (σ z)))
    (hρ : AEStronglyMeasurable ρ (volume.restrict upperHalfPlaneSet))
    (hρσ : ∀ᵐ z ∂volume.restrict upperHalfPlaneSet, ‖ρ z‖ ≤ σ z) :
    IsWeakDbarSol upperHalfPlaneSet (jonesSolution σ α ρ) ρ := sorry

/-- The function of Jones is bounded, with a bound that depends only on `σ` and `α`. -/
theorem exists_norm_jonesSolution_le (hα : 0 < α) (hσ₀ : ∀ z, 0 ≤ σ z)
    (hσ : IntegrableOn σ upperHalfPlaneSet)
    (hC : IsCarlesonHalfPlane
      ((volume.restrict upperHalfPlaneSet).withDensity fun z ↦ ENNReal.ofReal (σ z)))
    (hb : ∃ C : ℝ, ∀ᵐ z ∂volume.restrict upperHalfPlaneSet, σ z * z.im ≤ C) :
    ∃ M : ℝ, ∀ ρ : ℂ → ℂ, (∀ᵐ z ∂volume.restrict upperHalfPlaneSet, ‖ρ z‖ ≤ σ z) →
      ∀ z ∈ upperHalfPlaneSet, ‖jonesSolution σ α ρ z‖ ≤ M := sorry

/-- **Theorem 2.** Let `ρ ∈ L¹(ℂ⁺)`, let `|ρ| dA` be a Carleson measure in `ℂ⁺`, and let `ρ Im z` be
bounded in `ℂ⁺`. Then `∂̄u = ρ` has a bounded solution in `ℂ⁺`. (The paper also assumes that `ρ`
vanishes for `|z| > R`, which is not needed.) -/
theorem theorem2 (hρ : IntegrableOn ρ upperHalfPlaneSet)
    (ha : IsCarlesonHalfPlane ((volume.restrict upperHalfPlaneSet).withDensity fun z ↦ ‖ρ z‖ₑ))
    (hb : ∃ C : ℝ, ∀ᵐ z ∂volume.restrict upperHalfPlaneSet, ‖ρ z‖ * z.im ≤ C) :
    ∃ u : ℂ → ℂ, IsWeakDbarSol upperHalfPlaneSet u ρ ∧
      ∃ M : ℝ, ∀ z ∈ upperHalfPlaneSet, ‖u z‖ ≤ M := sorry

end SepSing
