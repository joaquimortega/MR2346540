/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module


public import AnalysisToolkit.Complex.CauchyTransform
public import SeparationOfSingularities.Corridor
import AnalysisToolkit.Complex.Polar
import SeparationOfSingularities.Localization

/-!
# An explicit solution for transversal sets (Section 1.6)

For `ρ = f ∂̄χ` with `χ = χ₀ χ₁`, where `χ₀` is the cutoff of the sector `kξ ≤ η ≤ (1 + μ)kξ`, the
function `u = C^ρ - a` is a bounded solution of `∂̄u = ρ` in `ℂ⁺`, where
`C^ρ(ζ) = (1/π) ∫ ρ(z) / (ζ - z) dA(z)` and `a(ζ) = (1/π) ∫ (z̄/z) ρ(z) / (ζ - z̄) dA(z)`.
(The paper prints `C^ρ = -(1/π) ρ ⋆ (1/z)`; the sign must be `+`.)

The estimates (10)–(13) are written for a general "reflected point" `s(z)` in place of `z̄`, with
`|s(z)| = |z|` and `|ζ - s(z)| ≥ c (|ζ| + |z|)`. The general form gives the transversal pairs of
[HN01] in `SeparationOfSingularities.Transversal`.
-/

@[expose] public noncomputable section

open Complex Set MeasureTheory Metric Filter Topology UpperHalfPlane AnalysisToolkit
open scoped ENNReal ComplexConjugate Real

namespace SepSing

/-- The correction `a(ζ) = (1/π) ∫ (s(z)/z) ρ(z) / (ζ - s(z)) dA(z)`. In Section 1.6 `s(z) = z̄`. -/
def sectorCorrection (s ρ : ℂ → ℂ) (ζ : ℂ) : ℂ :=
  (π : ℂ)⁻¹ * ∫ z, s z / z * (ρ z / (ζ - s z))

/-- The solution `u = C^ρ - a` of Section 1.6. -/
def sectorSolution (s ρ : ℂ → ℂ) (ζ : ℂ) : ℂ :=
  TauCeti.cauchyTransform ρ ζ - sectorCorrection s ρ ζ

variable {s ρ : ℂ → ℂ} {O : Set ℂ} {C R c : ℝ}

/-- **The estimates (10)–(13).** `∫ dA(z) / (|z| |ζ - z| (|ζ| + |z|)) ≤ K / |ζ|`. The
proof splits the plane in the sets I, II, III of the paper and uses Hölder's inequality in II. -/
theorem exists_lintegral_sector_kernel_le :
    ∃ K : ℝ, ∀ ζ : ℂ, ζ ≠ 0 →
      ∫⁻ z : ℂ, ENNReal.ofReal (1 / (‖z‖ * ‖ζ - z‖ * (‖ζ‖ + ‖z‖))) ≤ ENNReal.ofReal (K / ‖ζ‖) :=
  sorry

/-- The function `u = C^ρ - a` solves `∂̄u = ρ` in the open set `O`, if `ρ` is integrable and the
reflected points stay away from `O`. -/
theorem isWeakDbarSol_sectorSolution (hO : IsOpen O) (h0 : (0 : ℂ) ∉ O) (hs : Measurable s)
    (hsn : ∀ z, ‖s z‖ = ‖z‖) (hρ : Integrable ρ) (hc : 0 < c)
    (h : ∀ ζ ∈ O, ∀ᵐ z, ρ z ≠ 0 → c * ‖ζ‖ ≤ ‖ζ - s z‖) :
    IsWeakDbarSol O (sectorSolution s ρ) ρ := sorry

/-- **The bound of Section 1.6**, for a general reflected point: if `|ρ(z)| ≤ C / |z|` and
`|ζ - s(z)| ≥ c (|ζ| + |z|)` where `ρ(z) ≠ 0`, for `ζ ∈ O`, then `C^ρ - a` is bounded in `O`. -/
theorem exists_norm_sectorSolution_le (hs : Measurable s) (hsn : ∀ z, ‖s z‖ = ‖z‖)
    (hρ : Integrable ρ) (hC : ∀ᵐ z, ‖ρ z‖ ≤ C / ‖z‖) (hc : 0 < c)
    (h : ∀ ζ ∈ O, ∀ᵐ z, ρ z ≠ 0 → c * (‖ζ‖ + ‖z‖) ≤ ‖ζ - s z‖) :
    ∃ M : ℝ, ∀ ζ ∈ O, ‖sectorSolution s ρ ζ‖ ≤ M := sorry

/-- **Section 1.6.** Let `χ = χ₀ χ₁`, where `χ₀` is the cutoff function of the corridor given by
`g(ξ) = k max(ξ, 0)` and `χ₁` is of class `C¹` with compact support. For `f` bounded in `ℂ⁺`, the
explicit function `C^ρ - a`, `ρ = f ∂̄χ` in `ℂ⁺`, is a bounded solution of `∂̄u = f ∂̄χ` in `ℂ⁺`.
(In the paper also `χ₁ = 1` near `S₁ ∪ S₂`, which is only needed for the reduction of Section 1.1.)
-/
theorem sectorSolution_spec {k μ : ℝ} (hk : 0 < k) (hμ : 0 < μ) {χ₁ : ℂ → ℝ}
    (hχ₁ : ContDiff ℝ 1 χ₁) (hc : HasCompactSupport χ₁)
    {f : ℂ → ℂ} (hf : AEStronglyMeasurable f (volume.restrict upperHalfPlaneSet)) {M₀ : ℝ}
    (hfb : ∀ z ∈ upperHalfPlaneSet, ‖f z‖ ≤ M₀) :
    let χ : ℂ → ℝ := fun z ↦ corridorCutoff (fun t ↦ k * max t 0) μ z * χ₁ z
    let ρ : ℂ → ℂ := upperHalfPlaneSet.indicator fun z ↦ f z * dbar (cplx χ) z
    IsWeakDbarSol upperHalfPlaneSet (sectorSolution conj ρ) (fun z ↦ f z * dbar (cplx χ) z) ∧
      ∃ M : ℝ, ∀ ζ ∈ upperHalfPlaneSet, ‖sectorSolution conj ρ ζ‖ ≤ M := sorry

end SepSing
