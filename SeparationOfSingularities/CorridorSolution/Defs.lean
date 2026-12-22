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

/-- `|g'| ≤ C g^{ε/(1+ε)}` on `(-∞, B]` for a non-negative function of class `C^{1+ε}`. -/
theorem IsCorridorProfile.exists_abs_deriv_le (hg : IsCorridorProfile g ε) (B : ℝ) :
    ∃ C : ℝ, ∀ t ≤ B, |deriv g t| ≤ C * g t ^ (ε / (1 + ε)) := by
  have hε := hg.eps_pos
  have hnn : ∀ t, 0 ≤ g t := fun t ↦ by
    rcases le_or_gt t 0 with ht | ht
    · exact (hg.eq_zero t ht).ge
    · exact (hg.pos t ht).le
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
    mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (hnn t) _)
  rcases le_or_gt t 0 with ht | ht
  · have hmin : IsLocalMin g t :=
      Eventually.of_forall fun u ↦ (hg.eq_zero t ht).le.trans (hnn u)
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
  obtain ⟨σ, hσ, hσd⟩ : ∃ σ : ℝ, |σ| = 1 ∧ σ * deriv g t = -p := by
    rcases le_total 0 (deriv g t) with h | h
    · exact ⟨-1, by simp, by rw [hp, abs_of_nonneg h]; ring⟩
    · exact ⟨1, by simp, by rw [hp, abs_of_nonpos h]; ring⟩
  set u := t + σ * s with hu
  have hut : |u - t| = s := by
    rw [hu, add_sub_cancel_left, abs_mul, hσ, one_mul, abs_of_pos hs0]
  have huR : u ∈ Icc (-R) R := by
    have h1 := abs_le.1 (hut.le.trans hs1)
    have := le_max_left B 0
    have := le_max_right B 0
    constructor <;> linarith [h1.1, h1.2]
  obtain ⟨c, hc, hcd⟩ : ∃ c ∈ uIcc t u, g u - g t = deriv g c * (u - t) := by
    have hd : ∀ x, HasDerivAt g (deriv g x) x := fun x ↦
      ((hg.contDiff.differentiable one_ne_zero) x).hasDerivAt
    have hne : u ≠ t := fun h ↦ by rw [h, sub_self, abs_zero] at hut; exact hs0.ne hut
    rcases hne.lt_or_gt with h | h
    · obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope g (deriv g) h
        hg.contDiff.continuous.continuousOn fun x _ ↦ hd x
      refine ⟨c, Icc_subset_uIcc' (Ioo_subset_Icc_self hc), ?_⟩
      rw [he, div_mul_eq_mul_div, eq_div_iff (sub_ne_zero.2 h.ne')]
      ring
    · obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope g (deriv g) h
        hg.contDiff.continuous.continuousOn fun x _ ↦ hd x
      refine ⟨c, Icc_subset_uIcc (Ioo_subset_Icc_self hc), ?_⟩
      rw [he, div_mul_cancel₀ _ (sub_ne_zero.2 h.ne')]
  have hcR : c ∈ Icc (-R) R := (convex_Icc (-R) R).ordConnected.uIcc_subset htR huR hc
  have hct : |c - t| ≤ s := (abs_sub_left_of_mem_uIcc hc).trans hut.le
  have hdc : |deriv g c - deriv g t| ≤ p / 2 := by
    refine (hH c hcR t htR).trans ?_
    rw [← hsε]
    exact mul_le_mul ((le_max_left _ _).trans (le_max_left _ _))
      (Real.rpow_le_rpow (abs_nonneg _) hct hε.le) (Real.rpow_nonneg (abs_nonneg _) _) hH'0.le
  have h1 : deriv g c * σ ≤ -p / 2 := by
    have h2 : (deriv g c - deriv g t) * σ ≤ p / 2 := by
      refine (le_abs_self _).trans ?_
      rwa [abs_mul, hσ, mul_one]
    nlinarith
  have h3 : p * s ≤ 2 * g t := by
    have h4 : g u - g t = deriv g c * σ * s := by rw [hcd, hu]; ring
    have h5 := mul_le_mul_of_nonneg_right h1 hs0.le
    nlinarith only [hnn u, h4, h5]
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
    Real.mul_rpow (by positivity) (hnn t)] at h9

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

end SepSing
