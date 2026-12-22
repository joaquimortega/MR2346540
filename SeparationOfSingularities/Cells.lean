/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module


public import Mathlib.MeasureTheory.Measure.Hausdorff
public import SeparationOfSingularities.Defs

/-!
# Cells and their rotundity (Sections 2.1 and 2.2)

A cell is a Jordan domain `g` with a rectifiable boundary and a centre `A ∈ g`; its rotundity is `2π
dist(A, ∂g) / l(∂g)`. The length `l(∂g)` is the one-dimensional Hausdorff measure of `∂g`, which for
a simple curve is the length of the curve.

The paper proves Lemma 1 with the angular boundary values of `h ∈ H^∞(g)`. Here the Cauchy integral
is taken over the images `Φ(|z| = r)` of circles under a Riemann map `Φ : 𝔻 → g` instead. By the
theorem of Carathéodory `Φ` is a homeomorphism of the closed disc and the closure of `g`, and the
length of `Φ(|z| = r)` is at most `l(∂g)`.
-/

@[expose] public noncomputable section

open Complex Set MeasureTheory Metric Filter Topology
open scoped ENNReal Real NNReal

namespace SepSing

/-- A cell `(g, A)`: a Jordan domain `g` with rectifiable boundary and a point `A` of `g`, its
centre. -/
structure Cell where
  /-- The domain `g`. -/
  domain : Set ℂ
  /-- The centre `A`. -/
  center : ℂ
  /-- `g` is a Jordan domain. -/
  isJordanDomain : IsJordanDomain domain
  /-- The boundary is rectifiable. -/
  length_ne_top : μH[1] (frontier domain) ≠ ∞
  /-- `A ∈ g`. -/
  center_mem : center ∈ domain

/-- **The length of a simple curve is its one-dimensional Hausdorff measure.** -/
theorem hausdorffMeasure_image_eq_eVariationOn {γ : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hγ : ContinuousOn γ (Icc a b)) (hinj : InjOn γ (Ico a b)) :
    μH[1] (γ '' Icc a b) = eVariationOn γ (Icc a b) := sorry

namespace Cell

/-- The length `l(∂g)` of the boundary. -/
def length (g : Cell) : ℝ := (μH[1] (frontier g.domain)).toReal

/-- The rotundity `ρ(g) = 2π dist(A, ∂g) / l(∂g)`. -/
def rotundity (g : Cell) : ℝ := 2 * π * infDist g.center (frontier g.domain) / g.length

/-- **Curves near the boundary.** There is a conformal map `Φ` of the unit disc onto `g` that
extends to a homeomorphism of the closures, and the curves `Φ(re^{iθ})`, `0 < r < 1`, have length at
most `l(∂g)`. -/
theorem exists_conformal_map (g : Cell) :
    ∃ Φ : ℂ → ℂ, DifferentiableOn ℂ Φ (ball 0 1) ∧ ContinuousOn Φ (closedBall 0 1) ∧
      BijOn Φ (ball 0 1) g.domain ∧ BijOn Φ (sphere 0 1) (frontier g.domain) ∧
      ∀ r ∈ Ioo (0 : ℝ) 1, ∫ θ in (0 : ℝ)..(2 * π), r * ‖deriv Φ (circleMap 0 r θ)‖ ≤ g.length :=
  sorry

/-- `l(∂g) > 0`. -/
theorem length_pos (g : Cell) : 0 < g.length := sorry

/-- `ρ(g) > 0`. -/
theorem rotundity_pos (g : Cell) : 0 < g.rotundity := sorry

/-- `ρ(g) ≤ 1`. -/
theorem rotundity_le_one (g : Cell) : g.rotundity ≤ 1 := sorry

/-- `ρ(g) = 1` if and only if `g` is a disc with centre `A`. -/
theorem rotundity_eq_one_iff (g : Cell) :
    g.rotundity = 1 ↔ ∃ r : ℝ, 0 < r ∧ g.domain = ball g.center r := sorry

end Cell

/-- **Lemma 1.** Let `K` be a compact subset of the cell `g` that contains its centre `A`, and `φ` a
function analytic in `ℂ \ K` with `φ(∞) = 0`. Then for every `h` analytic in `g`,
`sup_{g \ K} |φ - h| ≥ (ρ(g) / 2) limsup_{z → A} |φ(z)|`. -/
theorem lemma1 (g : Cell) {K : Set ℂ} (hK : IsCompact K) (hKg : K ⊆ g.domain)
    (hA : g.center ∈ K) {φ h : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ Kᶜ)
    (hφ₀ : Tendsto φ (cocompact ℂ) (𝓝 0)) (hh : DifferentiableOn ℂ h g.domain) :
    ENNReal.ofReal (g.rotundity / 2) * limsup (fun z ↦ ‖φ z‖ₑ) (𝓝[Kᶜ] g.center) ≤
      ⨆ z ∈ g.domain \ K, ‖φ z - h z‖ₑ := sorry

end SepSing
