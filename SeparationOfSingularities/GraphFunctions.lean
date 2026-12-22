/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module


public import SeparationOfSingularities.Defs

/-!
# The test functions of a pair of graphs (Sections 2.4 and 2.5)

For a real function `φ`, `graphCauchy φ x X h` is the Cauchy integral
`(1/2πi) ∫_x^X f(t) (1 + iφ'(t)) / (t + iφ(t) - ζ) dt`, where `f` is the trapezoid that is `1` on
`[x + h, X - h]`, `0` outside `[x, X]` and linear in between. In the notation of the paper,
`φ₁^x = graphCauchy φ₁ x X h` and `φ₂^x = -graphCauchy φ₂ x X h`.

The functions `φ_j` are defined on the whole line here: a function of class `C^{1+ε}` on `[0, b]`
extends to the line (`exists_isHolderC1_eqOn`), and the arcs only use the values on `[0, b]`.
-/

@[expose] public noncomputable section

open Complex Set MeasureTheory Metric Filter Topology
open scoped Interval Real

namespace SepSing

/-- `φ` is of class `C^{1+ε}` on the line, with constant `H`, and `|φ'| ≤ 1/2` (condition (18)). -/
structure IsHolderC1 (φ : ℝ → ℝ) (ε H : ℝ) : Prop where
  /-- `φ` is of class `C¹`. -/
  contDiff : ContDiff ℝ 1 φ
  /-- `φ'` is Hölder continuous. -/
  holder : ∀ s t : ℝ, |deriv φ s - deriv φ t| ≤ H * |s - t| ^ ε
  /-- `|φ'| ≤ 1/2`. -/
  abs_deriv_le : ∀ t, |deriv φ t| ≤ 1 / 2

/-- A `C^{1+ε}` function on `[0, b]` with `φ(0) = φ'(0) = 0` agrees near `0` with a `C^{1+ε}`
function on the line with `|φ'| ≤ 1/2`. -/
theorem exists_isHolderC1_eqOn {φ : ℝ → ℝ} {b : ℝ} (hb : 0 < b) (hφ : IsHolderFlatAtZero φ b) :
    ∃ (ψ : ℝ → ℝ) (b' ε H : ℝ), 0 < b' ∧ b' ≤ b ∧ 0 < ε ∧ IsHolderC1 ψ ε H ∧ deriv ψ 0 = 0 ∧
      EqOn ψ φ (Icc 0 b') := sorry

/-- The Hölder exponent can be decreased. -/
theorem IsHolderC1.mono {φ : ℝ → ℝ} {ε ε' H : ℝ} (hφ : IsHolderC1 φ ε H) (h0 : 0 < ε')
    (h : ε' ≤ ε) : IsHolderC1 φ ε' (max H 1) := sorry

/-- The piecewise linear function `f^x` of Section 2.4 (Figure 5): `0` outside `(x, X)`, `1` on
`[x + h, X - h]`, linear on `[x, x + h]` and on `[X - h, X]`. -/
def trapezoid (x X h t : ℝ) : ℝ := max 0 (min 1 (min ((t - x) / h) ((X - t) / h)))

/-- The arc `{t + iφ(t) : x ≤ t ≤ X}` of the graph of `φ` (formula (19)). -/
def graphArc (φ : ℝ → ℝ) (x X : ℝ) : Set ℂ := graphPt φ '' Icc x X

/-- The derivative `1 + iφ'(t)` of the parametrization of the graph. -/
def graphDeriv (φ : ℝ → ℝ) (t : ℝ) : ℂ := 1 + ((deriv φ t : ℝ) : ℂ) * I

/-- The Cauchy integral `(1/2πi) ∫_x^X f^x(t) (1 + iφ'(t)) / (t + iφ(t) - ζ) dt` of formula (20). -/
def graphCauchy (φ : ℝ → ℝ) (x X h : ℝ) (ζ : ℂ) : ℂ :=
  (2 * π * I)⁻¹ * ∫ t in x..X, (trapezoid x X h t : ℂ) * graphDeriv φ t / (graphPt φ t - ζ)

variable {φ φ₁ φ₂ : ℝ → ℝ} {x X h ε H : ℝ}

/-- An arc of a graph is compact. -/
theorem isCompact_graphArc (hφ : Continuous φ) (x X : ℝ) : IsCompact (graphArc φ x X) := sorry

/-- The Cauchy integral is analytic off the arc. -/
theorem differentiableOn_graphCauchy (hφ : ContDiff ℝ 1 φ) (hx : x < X) :
    DifferentiableOn ℂ (graphCauchy φ x X h) (graphArc φ x X)ᶜ := sorry

/-- The Cauchy integral vanishes at infinity. -/
theorem tendsto_graphCauchy_cocompact (hφ : ContDiff ℝ 1 φ) (hx : x < X) :
    Tendsto (graphCauchy φ x X h) (cocompact ℂ) (𝓝 0) := sorry

/-! ### The lower estimate at `A` -/

/-- The value of the Cauchy integral at the initial point `A = x + iφ(x)` is its limit at `A`. -/
theorem tendsto_graphCauchy_left (hφ : ContDiff ℝ 1 φ) (hd : ∀ t, |deriv φ t| ≤ 1 / 2)
    (hh : 0 < h) (hx : x < X) :
    Tendsto (graphCauchy φ x X h) (𝓝[(graphArc φ x X)ᶜ] (graphPt φ x))
      (𝓝 (graphCauchy φ x X h (graphPt φ x))) := sorry

/-- **The lower estimate of Section 2.4**, the sum of the integrals I, II, III:
`|φ₁(A)| ≥ (1/2π) log((X - x - 2h) / 2h) - 2`. -/
theorem le_norm_graphCauchy_left (hφ : ContDiff ℝ 1 φ) (hd : ∀ t, |deriv φ t| ≤ 1 / 2)
    (hh : 0 < h) (hx : 2 * h < X - x) :
    1 / (2 * π) * Real.log ((X - x - 2 * h) / (2 * h)) - 2 ≤
      ‖graphCauchy φ x X h (graphPt φ x)‖ := sorry

/-! ### The kernels of Section 2.5 -/

/-- `R_{t₀}(λ)(t) = λ(t) - λ(t₀) - λ'(t)(t - t₀)`. -/
def taylorRest (l : ℝ → ℝ) (t₀ t : ℝ) : ℝ := l t - l t₀ - deriv l t * (t - t₀)

/-- The kernel `K(t, z₀) = z₁'(t) / (z₁(t) - z₀) - z₂'(t) / (z₂(t) - z₀)` at `z₀ = z₁(t₀)`. -/
def pairKernel (φ₁ φ₂ : ℝ → ℝ) (t₀ t : ℝ) : ℂ :=
  graphDeriv φ₁ t / (graphPt φ₁ t - graphPt φ₁ t₀) -
    graphDeriv φ₂ t / (graphPt φ₂ t - graphPt φ₁ t₀)

/-- **The identity (22)–(23)**: `K = K₁ + K₂`, where `Δ = φ₂ - φ₁`,
`K₁ = (iR(Δ) + φ₂' R(φ₁) - φ₁' R(φ₂)) / ((z₁ - z₀)(z₂ - z₀))` and
`K₂ = iΔ(t₀) z₁' / ((z₁ - z₀)(z₂ - z₀))`. -/
theorem pairKernel_eq (hφ₁ : Differentiable ℝ φ₁) (hφ₂ : Differentiable ℝ φ₂) {t₀ t : ℝ}
    (ht : t ≠ t₀) :
    pairKernel φ₁ φ₂ t₀ t =
      (I * taylorRest (fun s ↦ φ₂ s - φ₁ s) t₀ t + deriv φ₂ t * taylorRest φ₁ t₀ t -
          deriv φ₁ t * taylorRest φ₂ t₀ t) /
        ((graphPt φ₁ t - graphPt φ₁ t₀) * (graphPt φ₂ t - graphPt φ₁ t₀)) +
      I * ((φ₂ t₀ - φ₁ t₀ : ℝ) : ℂ) * graphDeriv φ₁ t /
        ((graphPt φ₁ t - graphPt φ₁ t₀) * (graphPt φ₂ t - graphPt φ₁ t₀)) := sorry

/-- **The estimates (24)–(31)** of the principal value `J(z₀)`: the truncated integrals
`∫_{|t - t₀| > δ} f(t) K(t, z₀) dt` are bounded by a constant that depends only on `ε`, `H` and on a
bound `L` for the length `X - x`, if `0 < |φ₂ - φ₁| ≤ h` on `[x, X]` (condition (30)). -/
theorem exists_norm_truncated_pairKernel_le (hε : 0 < ε) (L : ℝ) :
    ∃ C : ℝ, ∀ (φ₁ φ₂ : ℝ → ℝ) (x X h t₀ δ : ℝ), IsHolderC1 φ₁ ε H → IsHolderC1 φ₂ ε H →
      0 < h → 2 * h < X - x → X - x ≤ L →
      (∀ t ∈ Icc x X, φ₁ t ≠ φ₂ t ∧ |φ₂ t - φ₁ t| ≤ h) → t₀ ∈ Icc x X → 0 < δ →
      ‖∫ t in Icc x X ∩ {t | δ < |t - t₀|}, (trapezoid x X h t : ℂ) * pairKernel φ₁ φ₂ t₀ t‖ ≤ C :=
  sorry

/-- **The Sokhotski–Plemelj formulas**, as an estimate. At a point `z₀ = z(t₀)` of the arc the
limits of `2πi` times the Cauchy integral from both sides are the principal value plus or minus `πi
f(t₀)`. So if the truncated integrals (with a perturbation `w` continuous at `z₀`) are bounded by
`C`, the limsup at `z₀` is at most `C + π`. -/
theorem limsup_norm_graphCauchy_le (hφ : ContDiff ℝ 1 φ) (hd : ∀ t, |deriv φ t| ≤ 1 / 2)
    (hh : 0 < h) (hx : x < X) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc x X) {w : ℂ → ℂ}
    (hw : ContinuousAt w (graphPt φ t₀)) {C : ℝ}
    (hC : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ‖(∫ t in Icc x X ∩ {t | δ < |t - t₀|}, (trapezoid x X h t : ℂ) *
      graphDeriv φ t / (graphPt φ t - graphPt φ t₀)) + w (graphPt φ t₀)‖ ≤ C) :
    ∀ η : ℝ, 0 < η → ∀ᶠ ζ in 𝓝[(graphArc φ x X)ᶜ] (graphPt φ t₀),
      ‖2 * π * I * graphCauchy φ x X h ζ + w ζ‖ ≤ C + π + η := sorry

/-- **The maximum principle** in the complement of a compact set, for a function that vanishes at
infinity. -/
theorem norm_le_of_forall_eventually_le {K : Set ℂ} (hK : IsCompact K) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F Kᶜ) (hF₀ : Tendsto F (cocompact ℂ) (𝓝 0)) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ z₀ ∈ K, ∀ η : ℝ, 0 < η → ∀ᶠ ζ in 𝓝[Kᶜ] z₀, ‖F ζ‖ ≤ C + η) :
    ∀ ζ ∈ Kᶜ, ‖F ζ‖ ≤ C := sorry

/-- **The upper estimate of Section 2.5.** If `0 < |φ₂ - φ₁| ≤ h` on `[x, X]`, the difference of the
two Cauchy integrals is bounded by a constant that depends only on `ε`, `H` and on a bound for `X -
x`. -/
theorem exists_norm_graphCauchy_sub_le (hε : 0 < ε) (L : ℝ) :
    ∃ C : ℝ, ∀ (φ₁ φ₂ : ℝ → ℝ) (x X h : ℝ), IsHolderC1 φ₁ ε H → IsHolderC1 φ₂ ε H →
      0 < h → 2 * h < X - x → X - x ≤ L →
      (∀ t ∈ Icc x X, φ₁ t ≠ φ₂ t ∧ |φ₂ t - φ₁ t| ≤ h) →
      ∀ ζ ∈ (graphArc φ₁ x X ∪ graphArc φ₂ x X)ᶜ,
        ‖graphCauchy φ₁ x X h ζ - graphCauchy φ₂ x X h ζ‖ ≤ C := sorry

end SepSing
