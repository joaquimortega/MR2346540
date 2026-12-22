/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Complex.CauchyTransform
public import SeparationOfSingularities.Corridor

/-!
# Section 1.7: the function and the hypotheses

The function of Section 1.7, the hypotheses on the profile `g` and on the data, and the estimate
`|g'| ≤ C g^{ε/(1+ε)}`.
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

/-- A corridor profile is non-negative. -/
theorem IsCorridorProfile.nonneg (hg : IsCorridorProfile g ε) (t : ℝ) : 0 ≤ g t := by
  rcases le_or_gt t 0 with ht | ht
  · exact (hg.eq_zero t ht).ge
  · exact (hg.pos t ht).le

/-- A corridor profile has the derivative `deriv g`. -/
theorem IsCorridorProfile.hasDerivAt (hg : IsCorridorProfile g ε) (t : ℝ) :
    HasDerivAt g (deriv g t) t :=
  ((hg.contDiff.differentiable one_ne_zero) t).hasDerivAt

/-- If `g ≥ 0` and `g'` stays within `|g'(t)| / 2` of `g'(t)` at distance `≤ s` of `t`, then
`|g'(t)| s ≤ 2 g(t)`: move from `t` the distance `s` in the direction where `g` decreases. -/
private theorem abs_deriv_mul_le_two_mul (hd : ∀ u, HasDerivAt g (deriv g u) u)
    (h0 : ∀ u, 0 ≤ g u) {t s : ℝ} (hs : 0 ≤ s)
    (h : ∀ c, |c - t| ≤ s → |deriv g c - deriv g t| ≤ |deriv g t| / 2) :
    |deriv g t| * s ≤ 2 * g t := by
  obtain ⟨σ, hσ, hσd⟩ : ∃ σ : ℝ, |σ| = 1 ∧ σ * deriv g t = -|deriv g t| := by
    rcases le_total 0 (deriv g t) with h | h
    · exact ⟨-1, by simp, by rw [abs_of_nonneg h]; ring⟩
    · exact ⟨1, by simp, by rw [abs_of_nonpos h]; ring⟩
  set u := t + σ * s with hu
  have hut : |u - t| = s := by
    rw [hu, add_sub_cancel_left, abs_mul, hσ, one_mul, abs_of_nonneg hs]
  have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ)
    (f := fun x ↦ g x - deriv g t * x) (f' := fun x ↦ deriv g x - deriv g t)
    (s := closedBall t s) (x := t) (y := u) (C := |deriv g t| / 2)
    (fun x _ ↦ ((hd x).sub
      (by simpa using (hasDerivAt_id x).const_mul (deriv g t))).hasDerivWithinAt)
    (fun x hx ↦ h x (by rwa [mem_closedBall, Real.dist_eq] at hx)) (convex_closedBall t s)
    (mem_closedBall_self hs) (by rw [mem_closedBall, Real.dist_eq, hut])
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hut] at key
  have he : g u - deriv g t * u - (g t - deriv g t * t) = g u - g t + |deriv g t| * s := by
    rw [hu]; linear_combination (-s) * hσd
  rw [he] at key
  linarith [le_abs_self (g u - g t + |deriv g t| * s), h0 u]

/-- `|g'| ≤ C g^{ε/(1+ε)}` on `(-∞, B]` for a non-negative function of class `C^{1+ε}`. -/
theorem IsCorridorProfile.exists_abs_deriv_le (hg : IsCorridorProfile g ε) (B : ℝ) :
    ∃ C : ℝ, ∀ t ≤ B, |deriv g t| ≤ C * g t ^ (ε / (1 + ε)) := by
  have hε := hg.eps_pos
  set R : ℝ := max B 0 + 2
  obtain ⟨H, hH⟩ := hg.holder R
  obtain ⟨S, hS⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
    (hg.contDiff.continuous_deriv le_rfl).continuousOn
  set H' : ℝ := max (max H (S / 2)) 1
  have hH'1 : 1 ≤ H' := le_max_right _ _
  have hH'0 : 0 < H' := by positivity
  set α : ℝ := ε / (1 + ε) with hα
  have hα0 : 0 < α := by positivity
  refine ⟨(2 * (2 * H') ^ (1 / ε)) ^ α, fun t htB ↦ ?_⟩
  have hC : 0 ≤ (2 * (2 * H') ^ (1 / ε)) ^ α * g t ^ α :=
    mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (hg.nonneg t) _)
  rcases le_or_gt t 0 with ht | ht
  · have hmin : IsLocalMin g t :=
      Eventually.of_forall fun u ↦ (hg.eq_zero t ht).le.trans (hg.nonneg u)
    rw [hmin.deriv_eq_zero, abs_zero]
    exact hC
  set p : ℝ := |deriv g t| with hp
  rcases (abs_nonneg (deriv g t)).eq_or_lt' with h0 | h0
  · rw [hp, h0]
    exact hC
  have htR : t ∈ Icc (-R) R := by
    have := le_max_left B 0
    have := le_max_right B 0
    constructor <;> linarith
  have hpS : p ≤ 2 * H' := by
    have h1 : p ≤ S := by simpa [hp, Real.norm_eq_abs] using hS t htR
    have h2 : S / 2 ≤ H' := (le_max_right _ _).trans (le_max_left _ _)
    linarith
  set s : ℝ := (p / (2 * H')) ^ (1 / ε) with hs
  have hs0 : 0 < s := Real.rpow_pos_of_pos (div_pos h0 (by positivity)) _
  have hs1 : s ≤ 1 := Real.rpow_le_one (div_nonneg h0.le (by positivity))
    ((div_le_one (by positivity)).2 hpS) (by positivity)
  have hsε : H' * s ^ ε = p / 2 := by
    rw [hs, ← Real.rpow_mul (div_nonneg h0.le (by positivity)), one_div_mul_cancel hε.ne',
      Real.rpow_one]
    field_simp
    exact hp.symm
  have h3 : p * s ≤ 2 * g t := by
    refine abs_deriv_mul_le_two_mul hg.hasDerivAt hg.nonneg hs0.le fun c hct ↦ ?_
    have hcR : c ∈ Icc (-R) R := by
      have h1 := abs_le.1 (hct.trans hs1)
      have := le_max_left B 0
      have := le_max_right B 0
      constructor <;> linarith [h1.1, h1.2]
    refine (hH c hcR t htR).trans ?_
    rw [← hp, ← hsε]
    exact mul_le_mul ((le_max_left _ _).trans (le_max_left _ _))
      (Real.rpow_le_rpow (abs_nonneg _) hct hε.le) (Real.rpow_nonneg (abs_nonneg _) _) hH'0.le
  have h6 : p ^ (1 + 1 / ε) ≤ 2 * (2 * H') ^ (1 / ε) * g t := by
    have h7 : s = p ^ (1 / ε) / (2 * H') ^ (1 / ε) := by
      rw [hs, Real.div_rpow h0.le (by positivity)]
    rw [Real.rpow_add h0, Real.rpow_one]
    have h8 : 0 < (2 * H') ^ (1 / ε) := Real.rpow_pos_of_pos (by positivity) _
    rw [h7, mul_div_assoc', div_le_iff₀ h8] at h3
    linarith
  have h9 := Real.rpow_le_rpow (Real.rpow_nonneg h0.le _) h6 hα0.le
  have h10 : (1 + 1 / ε) * α = 1 := by
    rw [hα]; field_simp; ring
  rwa [← Real.rpow_mul h0.le, h10, Real.rpow_one,
    Real.mul_rpow (by positivity) (hg.nonneg t)] at h9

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

end SepSing
