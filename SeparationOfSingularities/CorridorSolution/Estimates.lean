/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import SeparationOfSingularities.CorridorSolution.Slices
import all SeparationOfSingularities.CorridorSolution.Density
import all SeparationOfSingularities.CorridorSolution.Slices

/-!
# Section 1.7: the estimates

The bound of the sum of the Cauchy transform of `ρ₀` and of the reflected contour integral in the
upper half-plane.
-/

public noncomputable section

open Complex Set MeasureTheory Metric Filter Topology UpperHalfPlane AnalysisToolkit
open scoped ENNReal ComplexConjugate Real

namespace SepSing

variable {g : ℝ → ℝ} {ε : ℝ}

variable {S₁ S₂ : Set ℂ} {f : ℂ → ℂ} {μ b : ℝ} {χ₁ : ℂ → ℝ}

/-- The difference of the integrands over `Z_1` and over the reflected graph. -/
private theorem norm_slice_sub_reflected_integrand_le (hg : IsCorridorProfile g ε) {b c M ξ : ℝ}
    (hf : ∀ z ∈ upperHalfPlaneSet, ‖f z‖ ≤ M) {ζ : ℂ} (hζ : 0 < ζ.im) (hc : 0 < c)
    (hξ : ξ ∈ Ioc 0 b) (hsZ : |ξ - ζ.re| + ζ.im ≤ c * ‖ζ - liftPt g 1 ξ‖) :
    ‖sliceIntegrand f g ζ 1 ξ - f (graphPt g ξ) * (1 - ((deriv g ξ : ℝ) : ℂ) * I) /
        (ζ - conj (graphPt g ξ))‖ ≤
      4 * M * c * (|deriv g ξ| * (|ξ - ζ.re| + ζ.im)⁻¹ +
        g ξ * ((|ξ - ζ.re| + ζ.im) ^ 2)⁻¹) := by
  have hM0 : 0 ≤ M := nonneg_of_norm_le hf
  set s := |ξ - ζ.re| + ζ.im
  have hs0 : 0 < s := add_pos_of_nonneg_of_pos (abs_nonneg _) hζ
  have hZ0 : 0 < ‖ζ - liftPt g 1 ξ‖ := pos_of_mul_pos_right (hs0.trans_le hsZ) hc.le
  have hW : s / 2 ≤ ‖ζ - conj (graphPt g ξ)‖ := by
    have := dist_conj_graphPt_ge hg ζ ξ
    rwa [abs_sub_comm] at this
  have hW0 : 0 < ‖ζ - conj (graphPt g ξ)‖ := (half_pos hs0).trans_le hW
  have hζξ : ‖ζ - ξ‖ ≤ c * ‖ζ - liftPt g 1 ξ‖ := by
    refine le_trans ((norm_le_abs_re_add_abs_im _).trans_eq ?_) hsZ
    rw [sub_re, sub_im, ofReal_re, ofReal_im, sub_zero, abs_sub_comm, abs_of_pos hζ]
  have hdiff : sliceIntegrand f g ζ 1 ξ - f (graphPt g ξ) *
      (1 - ((deriv g ξ : ℝ) : ℂ) * I) / (ζ - conj (graphPt g ξ)) =
      f (graphPt g ξ) * (2 * I * ((deriv g ξ : ℝ) * (ζ - ξ) + (g ξ : ℝ))) /
        ((ζ - liftPt g 1 ξ) * (ζ - conj (graphPt g ξ))) := by
    have h1 := norm_pos_iff.1 hZ0
    have h2 := norm_pos_iff.1 hW0
    have h3 : liftPt g 1 ξ = (ξ : ℂ) + (g ξ : ℝ) * I := by simp [liftPt]
    have h4 : conj (graphPt g ξ) = (ξ : ℂ) - (g ξ : ℝ) * I := by
      simp [graphPt, ← sub_eq_add_neg]
    have h5 : graphPt g ξ = (ξ : ℂ) + (g ξ : ℝ) * I := rfl
    rw [h3] at h1
    rw [h4] at h2
    rw [sliceIntegrand, h3, h4, h5, ofReal_one, mul_one, div_sub_div _ _ h1 h2]
    congr 1
    linear_combination (2 * f (ξ + (g ξ : ℝ) * I) * (g ξ : ℝ) * (deriv g ξ : ℝ) * I -
      2 * f (ξ + (g ξ : ℝ) * I) * (g ξ : ℝ) * (deriv g ξ : ℝ) * I) * I_sq
  have hnum : ‖f (graphPt g ξ) * (2 * I * ((deriv g ξ : ℝ) * (ζ - ξ) + (g ξ : ℝ)))‖ ≤
      M * (2 * (|deriv g ξ| * (c * ‖ζ - liftPt g 1 ξ‖) + g ξ)) := by
    rw [norm_mul]
    refine mul_le_mul (norm_comp_graphPt_le hg hf hξ.1) ?_ (norm_nonneg _) hM0
    rw [norm_mul, norm_mul, norm_I, mul_one, RCLike.norm_ofNat]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ?_ ?_)) zero_le_two
    · rw [norm_mul, norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left hζξ (abs_nonneg _)
    · rw [norm_real, Real.norm_of_nonneg (hg.nonneg _)]
  have hg0 := hg.nonneg ξ
  rw [hdiff, norm_div, norm_mul (ζ - liftPt g 1 ξ)]
  refine (div_le_div₀ (by positivity) hnum (by positivity)
    (mul_le_mul_of_nonneg_left hW hZ0.le)).trans ?_
  have h1 : g ξ / ‖ζ - liftPt g 1 ξ‖ ≤ c * g ξ / s := by
    rw [div_le_div_iff₀ hZ0 hs0]
    nlinarith [mul_le_mul_of_nonneg_left hsZ hg0]
  have h2 : M * (2 * (|deriv g ξ| * (c * ‖ζ - liftPt g 1 ξ‖) + g ξ)) /
      (‖ζ - liftPt g 1 ξ‖ * (s / 2)) =
      4 * M / s * (|deriv g ξ| * c + g ξ / ‖ζ - liftPt g 1 ξ‖) := by
    field_simp
    ring
  have h3 : 4 * M * c * (|deriv g ξ| * s⁻¹ + g ξ * (s ^ 2)⁻¹) =
      4 * M / s * (|deriv g ξ| * c + c * g ξ / s) := by
    field_simp
  rw [h2, h3]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl h1) (by positivity)

/-- The bound of `|g'(ξ)|/s + g(ξ)/s²` by the values of `g` and `g'` at `x`. -/
private theorem profile_le_of_holder (hg : IsCorridorProfile g ε) {x ξ y H : ℝ} (hy : 0 < y)
    (hH0 : 0 ≤ H) (hH : ∀ u ∈ uIcc x ξ, |deriv g u - deriv g x| ≤ H * |u - x| ^ ε) :
    |deriv g ξ| * (|ξ - x| + y)⁻¹ + g ξ * ((|ξ - x| + y) ^ 2)⁻¹ ≤
      2 * |deriv g x| * (|ξ - x| + y)⁻¹ + 2 * H * |ξ - x| ^ (ε - 1) +
        g x * ((|ξ - x| + y) ^ 2)⁻¹ := by
  have hε := hg.eps_pos
  set p := |deriv g x| with hp
  set a := |ξ - x| with ha
  have ha0 : 0 ≤ a := abs_nonneg _
  set s := a + y with hs
  have hs0 : 0 < s := add_pos_of_nonneg_of_pos ha0 hy
  have h1 : |deriv g ξ| ≤ p + H * a ^ ε := by
    have h2 := hH ξ right_mem_uIcc
    have h3 := abs_sub_abs_le_abs_sub (deriv g ξ) (deriv g x)
    linarith
  have h4 : g ξ ≤ g x + p * a + H * a ^ ε * a := by
    have h5 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ)
      (f := fun u ↦ g u - deriv g x * u) (s := uIcc x ξ) (x := x) (y := ξ) (C := H * a ^ ε)
      (fun u _ ↦ ((hg.hasDerivAt u).sub
        ((hasDerivAt_id u).const_mul (deriv g x))).hasDerivWithinAt)
      (fun u hu ↦ by
        rw [mul_one, Real.norm_eq_abs]
        refine (hH u hu).trans (mul_le_mul_of_nonneg_left ?_ hH0)
        exact Real.rpow_le_rpow (abs_nonneg _) (abs_sub_left_of_mem_uIcc hu) hε.le)
      (convex_uIcc x ξ) left_mem_uIcc right_mem_uIcc
    rw [Real.norm_eq_abs, Real.norm_eq_abs, ← ha] at h5
    have h6 := (le_abs_self _).trans h5
    have h7 : deriv g x * (ξ - x) ≤ p * a := by
      rw [hp, ha, ← abs_mul]
      exact le_abs_self _
    linarith
  have haε : a ^ ε * s⁻¹ ≤ a ^ (ε - 1) := by
    rcases ha0.eq_or_lt' with h0 | h0
    · rw [h0, Real.zero_rpow hε.ne', zero_mul]
      exact Real.rpow_nonneg le_rfl _
    · rw [Real.rpow_sub_one h0.ne', div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ h0 (le_add_of_nonneg_right hy.le))
        (Real.rpow_nonneg ha0 _)
  have has : a * (s ^ 2)⁻¹ ≤ s⁻¹ := by
    refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hy.le : a ≤ s)
      (by positivity)).trans_eq ?_
    field_simp
    exact hs.symm
  calc |deriv g ξ| * s⁻¹ + g ξ * (s ^ 2)⁻¹
      ≤ (p + H * a ^ ε) * s⁻¹ + (g x + p * a + H * a ^ ε * a) * (s ^ 2)⁻¹ := by gcongr
    _ = p * s⁻¹ + H * (a ^ ε * s⁻¹) + g x * (s ^ 2)⁻¹ + p * (a * (s ^ 2)⁻¹) +
          H * a ^ ε * (a * (s ^ 2)⁻¹) := by ring
    _ ≤ p * s⁻¹ + H * (a ^ ε * s⁻¹) + g x * (s ^ 2)⁻¹ + p * s⁻¹ + H * a ^ ε * s⁻¹ := by
          gcongr
    _ = 2 * p * s⁻¹ + 2 * H * (a ^ ε * s⁻¹) + g x * (s ^ 2)⁻¹ := by ring
    _ ≤ 2 * p * s⁻¹ + 2 * H * a ^ (ε - 1) + g x * (s ^ 2)⁻¹ := by gcongr

/-- `|g'(x)| log (1 + 2b/y)` is bounded for `y ≥ g(x)`. -/
private theorem abs_deriv_mul_log_le (hg : IsCorridorProfile g ε) {b C x y : ℝ} (hb : 0 < b)
    (hC : 0 ≤ C) (hD : |deriv g x| ≤ C * g x ^ (ε / (1 + ε))) (hy : 0 < y) (hgy : g x ≤ y) :
    |deriv g x| * Real.log (1 + 2 * b / y) ≤ C * ((2 * b) ^ (ε / (1 + ε)) / (ε / (1 + ε))) := by
  have hε := hg.eps_pos
  have hα0 : 0 < ε / (1 + ε) := by positivity
  have hα1 : ε / (1 + ε) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have hlog0 : 0 ≤ Real.log (1 + 2 * b / y) :=
    Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  rcases (hg.nonneg x).eq_or_lt' with h0 | h0
  · rw [h0, Real.zero_rpow hα0.ne', mul_zero] at hD
    rw [le_antisymm hD (abs_nonneg _), zero_mul]
    positivity
  have h2 : Real.log (1 + 2 * b / y) ≤ Real.log (1 + 2 * b / g x) := by
    refine Real.log_le_log (by positivity) (add_le_add le_rfl ?_)
    exact div_le_div_of_nonneg_left (by positivity) h0 hgy
  refine (mul_le_mul hD h2 hlog0 (mul_nonneg hC (Real.rpow_nonneg h0.le _))).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (rpow_mul_log_le h0 (by positivity) hα0 hα1) hC

/-- **B2.** The contour integral over `Z_1` differs from the reflected one by a bounded amount. -/
private theorem exists_norm_slice_sub_reflected_le (hg : IsCorridorProfile g ε) {μ b c : ℝ}
    (hb : 0 < b) (hc : 0 < c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S₁ S₂ : Set ℂ) (f : ℂ → ℂ) (χ₁ : ℂ → ℝ) (M : ℝ),
      CorridorData S₁ S₂ f g μ b χ₁ → (∀ z ∈ upperHalfPlaneSet, ‖f z‖ ≤ M) → ∀ ζ : ℂ, 0 < ζ.im →
      |ζ.re| ≤ b → g ζ.re ≤ ζ.im →
      (∀ ξ ∈ Icc 0 b, |ζ.re - ξ| + ζ.im ≤ c * ‖ζ - liftPt g 1 ξ‖) →
      ‖(∫ ξ in (0 : ℝ)..b, sliceIntegrand f g ζ 1 ξ) - reflectedIntegral f g b ζ‖ ≤ C * M := by
  have hε := hg.eps_pos
  set α := ε / (1 + ε)
  obtain ⟨C₀, hC₀⟩ := hg.exists_abs_deriv_le b
  obtain ⟨H₀, hH₀⟩ := hg.holder b
  set H := max H₀ 0
  have hH0 : 0 ≤ H := le_max_right _ _
  set C₁ := max C₀ 0
  have hC₁0 : 0 ≤ C₁ := le_max_right _ _
  set P := C₁ * ((2 * b) ^ α / α)
  set Q := (2 * b) ^ ε / ε with hQ
  have hP0 : 0 ≤ P := by positivity
  refine ⟨4 * c * (8 * P + 4 * H * Q + 2), by positivity, ?_⟩
  intro S₁ S₂ f χ₁ M h hf ζ hζ hx hy hdist
  have hμ := h.mu_pos
  have hM0 : 0 ≤ M := nonneg_of_norm_le hf
  set x := ζ.re
  set y := ζ.im
  set p := |deriv g x|
  have hxmem : x ∈ Icc (-b) b := abs_le.1 hx
  have hsmem : ∀ ξ ∈ Ioc 0 b, ξ ∈ Icc (-b) b := fun ξ hξ ↦ ⟨by linarith [hξ.1], hξ.2⟩
  have hHol : ∀ s ∈ Icc (-b) b, |deriv g s - deriv g x| ≤ H * |s - x| ^ ε := fun s hs ↦
    (hH₀ s hs x hxmem).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg (abs_nonneg _) _))
  have hpt : ∀ ξ ∈ Ioc 0 b, ‖sliceIntegrand f g ζ 1 ξ - f (graphPt g ξ) *
      (1 - ((deriv g ξ : ℝ) : ℂ) * I) / (ζ - conj (graphPt g ξ))‖ ≤
      4 * M * c * (2 * p * (|ξ - x| + y)⁻¹ + 2 * H * |ξ - x| ^ (ε - 1) +
        g x * ((|ξ - x| + y) ^ 2)⁻¹) := by
    intro ξ hξ
    have hsZ : |ξ - x| + y ≤ c * ‖ζ - liftPt g 1 ξ‖ := by
      have := hdist ξ (Ioc_subset_Icc_self hξ)
      rwa [abs_sub_comm] at this
    refine (norm_slice_sub_reflected_integrand_le hg hf hζ hc hξ hsZ).trans
      (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact profile_le_of_holder hg hζ hH0 fun u hu ↦ hHol u
      ((convex_Icc (-b) b).ordConnected.uIcc_subset hxmem (hsmem ξ hξ) hu)
  -- integration
  obtain ⟨i1, b1⟩ := integral_inv_abs_sub_le hb.le hx hζ
  obtain ⟨i2, b2⟩ := integral_rpow_abs_sub_le hb.le hx hε
  obtain ⟨i3, b3⟩ := integral_inv_sq_abs_sub_le hb.le hx hζ
  obtain ⟨L, -, hL, -⟩ := hg.exists_lipschitz b
  have hFi := (norm_and_intervalIntegrable_slice hg h hf
    (fun ξ hξ ↦ hL ξ ⟨by linarith [hξ.1], hξ.2⟩) (t := 1) ⟨le_rfl, by linarith⟩ hζ hc hdist).2
  unfold reflectedIntegral
  rw [← intervalIntegral.integral_sub hFi (intervalIntegrable_reflected hg h hζ)]
  have hsum := ((i1.const_mul (2 * p)).add (i2.const_mul (2 * H))).add (i3.const_mul (g x))
  refine (intervalIntegral.norm_integral_le_of_norm_le hb.le (ae_of_all _ hpt)
    (hsum.const_mul (4 * M * c))).trans ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
    ((i1.const_mul _).add (i2.const_mul _)) (i3.const_mul _),
    intervalIntegral.integral_add (i1.const_mul _) (i2.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  have hlog : p * Real.log (1 + 2 * b / y) ≤ P :=
    abs_deriv_mul_log_le hg hb hC₁0 ((hC₀ x hxmem.2).trans (mul_le_mul_of_nonneg_right
      (le_max_left _ _) (Real.rpow_nonneg (hg.nonneg _) _))) hζ hy
  have hgy : g x * (2 / y) ≤ 2 := by
    rw [mul_div_assoc', div_le_iff₀ hζ]
    linarith
  have h4 : 4 * c * (8 * P + 4 * H * Q + 2) * M =
      4 * M * c * (2 * p * 0 + (8 * P + 4 * H * Q + 2)) := by ring
  rw [h4, mul_zero, zero_add]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h5 := mul_le_mul_of_nonneg_left b1 (by positivity : 0 ≤ 2 * p)
  have h6 := mul_le_mul_of_nonneg_left b2 (by positivity : 0 ≤ 2 * H)
  have h7 := (mul_le_mul_of_nonneg_left b3 (hg.nonneg x)).trans hgy
  rw [← hQ] at h6
  nlinarith

/-- **Case B** (high points): `y ≥ 4 (1 + μ)(1 + L) g(x)`. -/
private theorem exists_norm_main_high_le (hg : IsCorridorProfile g ε) {μ b L : ℝ} (hμ : 0 < μ)
    (hb : 0 < b) (hL0 : 0 ≤ L)
    (hlip : ∀ s ∈ Icc (-b) b, ∀ t ∈ Icc (-b) b, |g s - g t| ≤ L * |s - t|) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S₁ S₂ : Set ℂ) (f : ℂ → ℂ) (χ₁ : ℂ → ℝ) (M : ℝ),
      CorridorData S₁ S₂ f g μ b χ₁ → (∀ z ∈ upperHalfPlaneSet, ‖f z‖ ≤ M) → ∀ ζ : ℂ, 0 < ζ.im →
      -(b / 4) ≤ ζ.re → ζ.re ≤ 3 * b / 4 → 4 * (1 + μ) * (1 + L) * g ζ.re ≤ ζ.im →
      ‖TauCeti.cauchyTransform (mainDensity f g μ b) ζ +
        (2 * π * I)⁻¹ * reflectedIntegral f g b ζ‖ ≤ C * M := by
  set c := 1 + 4 * (1 + μ) * (1 + L)
  have hc0 : 0 < c := by positivity
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_norm_slice_sub_reflected_le hg (μ := μ) hb hc0
  have hgb := hg.nonneg b
  set E := C₂ + μ * (g b * c * (4 / b)) with hE
  have hE0 : 0 ≤ E := by positivity
  refine ⟨E, hE0, ?_⟩
  intro S₁ S₂ f χ₁ M h hf ζ hζ hx1 hx2 hy
  have hM0 : 0 ≤ M := nonneg_of_norm_le hf
  have hx : |ζ.re| ≤ b := abs_le.2 ⟨by linarith, by linarith⟩
  have hdist : ∀ t ∈ Icc 1 (1 + μ), ∀ ξ ∈ Icc 0 b,
      |ζ.re - ξ| + ζ.im ≤ c * ‖ζ - liftPt g t ξ‖ := fun t ht ξ hξ ↦
    dist_liftPt_ge hg hμ hL0 hζ
      (hlip ξ ⟨by linarith [hξ.1], hξ.2⟩ ζ.re (abs_le.1 hx)) hy ht.2
  have hyg : g ζ.re ≤ ζ.im := by
    refine le_trans (le_mul_of_one_le_left (hg.nonneg _) ?_) hy
    nlinarith [mul_nonneg hμ.le hL0]
  have hd : ∀ t ∈ Icc 1 (1 + μ), ∀ ξ ∈ Ioo 0 b, ζ.im / c ≤ ‖ζ - liftPt g t ξ‖ := by
    intro t ht ξ hξ
    rw [div_le_iff₀' hc0]
    exact le_trans (le_add_of_nonneg_left (abs_nonneg _))
      (hdist t ht ξ (Ioo_subset_Icc_self hξ))
  obtain ⟨hV, hFi⟩ := cauchyTransform_mainDensity_eq hg h hζ (div_pos hζ hc0) hd
  set F : ℝ → ℂ := fun t ↦ ∫ ξ in (0 : ℝ)..b, sliceIntegrand f g ζ t ξ
  set W := reflectedIntegral f g b ζ
  have hxb : b / 4 ≤ |ζ.re - b| := by
    rw [abs_sub_comm]
    exact le_trans (by linarith) (le_abs_self _)
  have hdiff : ∀ t ∈ Icc 1 (1 + μ), ‖W - F t‖ ≤ E * M := by
    intro t ht
    have h1 := hC₂ S₁ S₂ f χ₁ M h hf ζ hζ hx hyg (hdist 1 ⟨le_rfl, by linarith⟩)
    obtain ⟨L', -, hL', -⟩ := hg.exists_lipschitz b
    have h2 := norm_slice_sub_slice_le hg h hf
      (fun ξ hξ ↦ hL' ξ ⟨by linarith [hξ.1], hξ.2⟩) ht hζ hxb hc0 hdist
    rw [norm_sub_rev]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (F 1) _).trans ?_
    refine (add_le_add h2 h1).trans_eq ?_
    rw [hE]
    ring
  have hkey : TauCeti.cauchyTransform (mainDensity f g μ b) ζ + (2 * π * I)⁻¹ * W =
      (2 * π * I * μ)⁻¹ * ∫ t in (1 : ℝ)..(1 + μ), (W - F t) := by
    have hμ0 : (μ : ℂ) ≠ 0 := ofReal_ne_zero.2 hμ.ne'
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    rw [hV, intervalIntegral.integral_sub intervalIntegrable_const hFi,
      intervalIntegral.integral_const, add_sub_cancel_left, Complex.real_smul]
    field_simp
    rw [I_sq]
    ring
  rw [hkey, norm_mul]
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 1) (b := 1 + μ)
    (f := fun t ↦ W - F t) (C := E * M) fun t ht ↦ by
      rw [uIoc_of_le (by linarith)] at ht
      exact hdiff t (Ioc_subset_Icc_self ht)
  rw [add_sub_cancel_left, abs_of_pos hμ] at h1
  have h2 : ‖(2 * π * I * μ : ℂ)⁻¹‖ = (2 * π * μ)⁻¹ := by
    rw [norm_inv, norm_mul, norm_mul, norm_mul, norm_I, mul_one, norm_real, norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Real.norm_of_nonneg hμ.le, RCLike.norm_ofNat]
  rw [h2]
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
  have h3 : (2 * π * μ)⁻¹ * (E * M * μ) = E * M / (2 * π) := by field_simp
  rw [h3]
  exact div_le_self (mul_nonneg hE0 hM0) (by linarith [Real.pi_gt_three])

/-! ### Low points and points away from the corner -/

private theorem dist_conj_graphPt_low {L ξ : ℝ} (hL : 0 ≤ L)
    {w : ℂ} (hw : 0 ≤ w.im) (hlip : |g ξ - g w.re| ≤ L * |ξ - w.re|) :
    |ξ - w.re| + g w.re ≤ (4 + 2 * L) * ‖w - conj (graphPt g ξ)‖ := by
  set n := ‖w - conj (graphPt g ξ)‖
  have hn0 : 0 ≤ n := norm_nonneg _
  have hre : |ξ - w.re| ≤ n := by
    have h1 : (w - conj (graphPt g ξ)).re = w.re - ξ := by simp [graphPt]
    rw [abs_sub_comm, ← h1]
    exact abs_re_le_norm _
  have him : g ξ ≤ n :=
    le_trans (le_add_of_nonneg_left hw) (im_add_le_norm_sub_conj g w ξ)
  rcases le_or_gt |ξ - w.re| (g w.re / (2 * (1 + L))) with h | h
  · have h1 : g w.re ≤ 2 * g ξ := by
      rw [le_div_iff₀ (by positivity)] at h
      have h2 := (neg_le_abs _).trans hlip
      nlinarith [abs_nonneg (ξ - w.re)]
    nlinarith [mul_nonneg hL hn0]
  · rw [div_lt_iff₀ (by positivity)] at h
    nlinarith [mul_le_mul_of_nonneg_left hre (show 0 ≤ 3 + 2 * L by linarith)]

/-- The reflected integrals at two points at a distance `≤ A g(x)`, one above the other. -/
theorem exists_norm_reflected_sub_le (hg : IsCorridorProfile g ε) {μ b L A : ℝ}
    (hb : 0 < b) (hL0 : 0 ≤ L) (hA : 0 ≤ A) (hL : ∀ t ∈ Icc (-b) b, |deriv g t| ≤ L)
    (hlip : ∀ s ∈ Icc (-b) b, ∀ t ∈ Icc (-b) b, |g s - g t| ≤ L * |s - t|) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S₁ S₂ : Set ℂ) (f : ℂ → ℂ) (χ₁ : ℂ → ℝ) (M : ℝ),
      CorridorData S₁ S₂ f g μ b χ₁ → (∀ z ∈ upperHalfPlaneSet, ‖f z‖ ≤ M) → ∀ ζ ζ' : ℂ,
      0 < ζ.im → 0 < ζ'.im → ζ'.re = ζ.re → |ζ.re| ≤ b → 0 < g ζ.re → ‖ζ' - ζ‖ ≤ A * g ζ.re →
      ‖reflectedIntegral f g b ζ - reflectedIntegral f g b ζ'‖ ≤ C * M := by
  refine ⟨(1 + L) * A * (4 + 2 * L) ^ 2 * 2, by positivity, ?_⟩
  intro S₁ S₂ f χ₁ M h hf ζ ζ' hζ hζ' hre hx hr hdist
  have hM0 : 0 ≤ M := nonneg_of_norm_le hf
  set x := ζ.re
  set r := g x with hrdef
  obtain ⟨i3, b3⟩ := integral_inv_sq_abs_sub_le hb.le hx hr
  have hpt : ∀ ξ ∈ Ioc 0 b, ‖f (graphPt g ξ) * (1 - ((deriv g ξ : ℝ) : ℂ) * I) /
        (ζ - conj (graphPt g ξ)) - f (graphPt g ξ) * (1 - ((deriv g ξ : ℝ) : ℂ) * I) /
        (ζ' - conj (graphPt g ξ))‖ ≤
      M * (1 + L) * (A * r) * (4 + 2 * L) ^ 2 * ((|ξ - x| + r) ^ 2)⁻¹ := by
    intro ξ hξ
    have hξ' : ξ ∈ Icc (-b) b := ⟨by linarith [hξ.1], hξ.2⟩
    set s := |ξ - x| + r with hs
    have hs0 : 0 < s := add_pos_of_nonneg_of_pos (abs_nonneg _) hr
    have key : ∀ w : ℂ, w.re = x → 0 ≤ w.im → s / (4 + 2 * L) ≤ ‖w - conj (graphPt g ξ)‖ := by
      intro w hw hw0
      rw [div_le_iff₀' (by positivity), hs, hrdef, ← hw]
      refine dist_conj_graphPt_low (g := g) hL0 hw0 ?_
      rw [hw]
      exact hlip ξ hξ' x (abs_le.1 hx)
    have h1 := key ζ rfl hζ.le
    have h2 := key ζ' hre hζ'.le
    have hs' : 0 < s / (4 + 2 * L) := div_pos hs0 (by positivity)
    have h3 := norm_pos_iff.1 (hs'.trans_le h1)
    have h4 := norm_pos_iff.1 (hs'.trans_le h2)
    set N := f (graphPt g ξ) * (1 - ((deriv g ξ : ℝ) : ℂ) * I) with hN
    have h5 : N / (ζ - conj (graphPt g ξ)) - N / (ζ' - conj (graphPt g ξ)) =
        N * (ζ' - ζ) / ((ζ - conj (graphPt g ξ)) * (ζ' - conj (graphPt g ξ))) := by
      rw [div_sub_div _ _ h3 h4]
      congr 1
      ring
    have h6 := norm_reflected_numerator_le hg hf hξ.1 (hL ξ hξ')
    rw [← hN] at h6
    rw [h5, norm_div, norm_mul, norm_mul (ζ - _)]
    refine (div_le_div₀ (by positivity) (mul_le_mul h6 hdist (norm_nonneg _) (by positivity))
      (mul_pos hs' hs') (mul_le_mul h1 h2 hs'.le (norm_nonneg _))).trans_eq ?_
    field_simp
  unfold reflectedIntegral
  rw [← intervalIntegral.integral_sub (intervalIntegrable_reflected hg h hζ)
    (intervalIntegrable_reflected hg h hζ')]
  refine (intervalIntegral.norm_integral_le_of_norm_le hb.le (ae_of_all _ hpt)
    (i3.const_mul _)).trans ?_
  rw [intervalIntegral.integral_const_mul]
  refine (mul_le_mul_of_nonneg_left b3 (by positivity)).trans_eq ?_
  field_simp

/-- Near `re ζ = x` the density is `≤ 2 M K / g(x)`. -/
private theorem norm_mainDensity_le_near (hg : IsCorridorProfile g ε) {μ b L M x : ℝ}
    (hμ : 0 < μ) (hL0 : 0 ≤ L) (hLb : ∀ t ∈ Icc 0 b, |deriv g t| ≤ L)
    (hf : ∀ z ∈ upperHalfPlaneSet, ‖f z‖ ≤ M) (hM0 : 0 ≤ M) {z : ℂ} (hz : z ∈ corridorSet g μ b)
    (h : |g z.re - g x| ≤ g x / 2) (hr : 0 < g x) :
    ‖mainDensity f g μ b z‖ ≤ 2 * M * ((1 + (1 + μ) * L) / (2 * μ)) / g x := by
  have hK0 : 0 ≤ (1 + (1 + μ) * L) / (2 * μ) := by positivity
  have hgξ := hg.pos _ hz.1.1
  have h8 : g x ≤ 2 * g z.re := by linarith [(abs_le.1 h).1]
  refine (norm_mainDensity_le hg hμ hLb hf hz).trans ?_
  rw [div_le_div_iff₀ hgξ hr]
  nlinarith only [mul_le_mul_of_nonneg_left h8 (mul_nonneg hM0 hK0)]

/-- The points of the corridor near `re ζ` lie in a disc of centre `ζ` and radius `C g(re ζ)`. -/
private theorem norm_sub_le_near (hg : IsCorridorProfile g ε) {μ b δ M₁ : ℝ} (hμ : 0 < μ)
    {ζ z : ℂ} (hr : 0 < g ζ.re) (hz : z ∈ corridorSet g μ b) (hcase : |z.re - ζ.re| ≤ δ)
    (hδ : δ ≤ g ζ.re / 2) (h : |g z.re - g ζ.re| ≤ g ζ.re / 2) (hζ : 0 < ζ.im)
    (hy : ζ.im ≤ M₁ * g ζ.re) : ‖z - ζ‖ ≤ (M₁ + 2 * (1 + μ) + 1) * g ζ.re := by
  refine (norm_le_abs_re_add_abs_im _).trans ?_
  have h9 : |(z - ζ).re| ≤ g ζ.re / 2 := by
    rw [sub_re]
    exact hcase.trans hδ
  have h10 : |(z - ζ).im| ≤ z.im + ζ.im := by
    rw [sub_im]
    have := hz.2.1
    have := hg.nonneg z.re
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have h11 := hz.2.2
  have h12 := mul_le_mul_of_nonneg_left (show g z.re ≤ 3 * g ζ.re / 2 by
    linarith [(abs_le.1 h).2]) (show 0 ≤ 1 + μ by linarith)
  nlinarith only [h9, h10, h11, h12, hy, mul_pos hμ hr, hr]

/-- The bound of the product of the two kernels far from `re ζ`. -/
private theorem norm_div_kernels_le {c a δ : ℝ} (hc : 0 < c) (ha : 0 < a) (hδ : 0 < δ)
    (hcase : δ ≤ a) {v w : ℂ} (hv : a ≤ ‖v‖) (hw : a / c ≤ ‖w‖) (ρ : ℂ) :
    ‖ρ‖ / (‖v‖ * ‖w‖) ≤ c * (4 * ((a + δ) ^ 2)⁻¹ * ‖ρ‖) := by
  have hv0 : 0 < ‖v‖ := ha.trans_le hv
  refine (div_le_div₀ (norm_nonneg _) le_rfl (mul_pos ha (div_pos ha hc))
    (mul_le_mul hv hw (div_pos ha hc).le hv0.le)).trans ?_
  have h10 : (a * (a / c))⁻¹ ≤ c * (4 * ((a + δ) ^ 2)⁻¹) := by
    have h11 : (a * (a / c))⁻¹ = c * (a ^ 2)⁻¹ := by field_simp
    rw [h11]
    refine mul_le_mul_of_nonneg_left ?_ hc.le
    rw [← div_eq_mul_inv, inv_eq_one_div,
      div_le_div_iff₀ (pow_pos ha 2) (pow_pos (add_pos ha hδ) 2)]
    have h12 : a + δ ≤ 2 * a := by linarith only [hcase]
    have h13 := pow_le_pow_left₀ (add_pos ha hδ).le h12 2
    linear_combination h13
  rw [div_eq_inv_mul, ← mul_assoc c]
  exact mul_le_mul_of_nonneg_right h10 (norm_nonneg _)

/-- The distance from a high point to the points of the corridor. -/
private theorem dist_corridor_ge (hg : IsCorridorProfile g ε) {μ b L : ℝ} (hμ : 0 < μ)
    (hL : 0 ≤ L) {z w : ℂ} (hz : z ∈ corridorSet g μ b) (hw : 0 < w.im)
    (hlip : |g z.re - g w.re| ≤ L * |z.re - w.re|)
    (hhigh : w.im = 4 * (1 + μ) * (1 + L) * g w.re) :
    |w.re - z.re| + g w.re ≤ (1 + 4 * (1 + μ) * (1 + L)) * ‖w - z‖ := by
  have hgz := hg.pos z.re hz.1.1
  have ht : z.im / g z.re ≤ 1 + μ := (div_le_iff₀ hgz).2 hz.2.2.le
  have h3 := dist_liftPt_ge hg hμ hL hw hlip hhigh.ge ht
  have h4 : liftPt g (z.im / g z.re) z.re = z := by
    apply Complex.ext
    · rw [liftPt_re]
    · rw [liftPt_im, div_mul_cancel₀ _ hgz.ne']
  rw [h4] at h3
  refine le_trans (add_le_add le_rfl ?_) h3
  rw [hhigh]
  refine le_mul_of_one_le_left (hg.nonneg _) ?_
  nlinarith [mul_nonneg hμ.le hL]

/-- The points `z` of the corridor with `re z` near `re ζ` lie in a disc of centre `ζ`, and there
the product of the density and the two kernels is `≤ C r⁻² |z - ζ|⁻¹`, `r = g(re ζ)`. -/
private theorem norm_mainDensity_div_le_near (hg : IsCorridorProfile g ε) {μ b L M : ℝ}
    (hμ : 0 < μ) (hL0 : 0 ≤ L) (hLb : ∀ t ∈ Icc 0 b, |deriv g t| ≤ L)
    (hf : ∀ z ∈ upperHalfPlaneSet, ‖f z‖ ≤ M) {ζ ζ' z : ℂ} (hζ : 0 < ζ.im) (hr : 0 < g ζ.re)
    (hz : z ∈ corridorSet g μ b) (hlip : |g z.re - g ζ.re| ≤ L * |z.re - ζ.re|)
    (hcase : |z.re - ζ.re| ≤ g ζ.re / (2 * (1 + L)))
    (hy : ζ.im ≤ 4 * (1 + μ) * (1 + L) * g ζ.re) (h5 : 0 < ‖ζ - z‖)
    (h9 : g ζ.re / (1 + 4 * (1 + μ) * (1 + L)) ≤ ‖ζ' - z‖) :
    z ∈ closedBall ζ ((4 * (1 + μ) * (1 + L) + 2 * (1 + μ) + 1) * g ζ.re) ∧
      ‖mainDensity f g μ b z‖ / (‖ζ - z‖ * ‖ζ' - z‖) ≤
        2 * M * ((1 + (1 + μ) * L) / (2 * μ)) / g ζ.re *
          ((1 + 4 * (1 + μ) * (1 + L)) / g ζ.re) * ‖z - ζ‖⁻¹ := by
  have hM0 := nonneg_of_norm_le hf
  have hhalf : L * |z.re - ζ.re| ≤ g ζ.re / 2 := by
    rw [le_div_iff₀ (by positivity)] at hcase
    nlinarith [abs_nonneg (z.re - ζ.re)]
  have hρ := norm_mainDensity_le_near hg hμ hL0 hLb hf hM0 hz (hlip.trans hhalf) hr
  refine ⟨?_, ?_⟩
  · rw [mem_closedBall, dist_eq_norm]
    exact norm_sub_le_near hg hμ hr hz hcase (div_le_div_of_nonneg_left hr.le two_pos
      (by linarith)) (hlip.trans hhalf) hζ hy
  rw [norm_sub_rev z]
  refine (div_le_div₀ (by positivity) hρ (mul_pos h5 (div_pos hr (by positivity)))
    (mul_le_mul_of_nonneg_left h9 h5.le)).trans_eq ?_
  field_simp

/-- The distance from a point to a point above it is at most the height of the latter. -/
private theorem norm_sub_le_im_of_re_eq {ζ ζ' : ℂ} (hre : ζ'.re = ζ.re) (h0 : 0 ≤ ζ.im)
    (h : ζ.im ≤ ζ'.im) : ‖ζ' - ζ‖ ≤ ζ'.im := by
  have h1 : ζ' - ζ = ((ζ'.im - ζ.im : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp [hre]
  rw [h1, norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg (sub_nonneg.2 h)]
  linarith

/-- The pointwise bound of `ρ₀(z) ((ζ - z)⁻¹ - (ζ' - z)⁻¹)`: near `re ζ` the density is `≤ C/r`
and `z` lies in a disc of radius `C r`; far from `re ζ` the kernels are small. -/
private theorem norm_kernel_sub_kernel_mul_le (hg : IsCorridorProfile g ε) {μ b L M : ℝ}
    (hμ : 0 < μ) (hL0 : 0 ≤ L) (hLb : ∀ t ∈ Icc 0 b, |deriv g t| ≤ L)
    (hlip : ∀ s ∈ Icc (-b) b, ∀ t ∈ Icc (-b) b, |g s - g t| ≤ L * |s - t|)
    (hf : ∀ z ∈ upperHalfPlaneSet, ‖f z‖ ≤ M) (hM0 : 0 ≤ M) {ζ ζ' z : ℂ} (hζ : 0 < ζ.im)
    (hre : ζ'.re = ζ.re) (him : ζ'.im = 4 * (1 + μ) * (1 + L) * g ζ.re) (hx : |ζ.re| ≤ b)
    (hr : 0 < g ζ.re) (hy : ζ.im ≤ ζ'.im) (hz : z ≠ ζ) :
    ‖(ζ - z)⁻¹ * mainDensity f g μ b z - (ζ' - z)⁻¹ * mainDensity f g μ b z‖ ≤
      4 * (1 + μ) * (1 + L) * g ζ.re *
        ((closedBall ζ ((4 * (1 + μ) * (1 + L) + 2 * (1 + μ) + 1) * g ζ.re)).indicator
            (fun z ↦ 2 * M * ((1 + (1 + μ) * L) / (2 * μ)) / g ζ.re *
              ((1 + 4 * (1 + μ) * (1 + L)) / g ζ.re) * ‖z - ζ‖⁻¹) z +
          (1 + 4 * (1 + μ) * (1 + L)) *
            (4 * ((|z.re - ζ.re| + g ζ.re / (2 * (1 + L))) ^ 2)⁻¹ *
              ‖mainDensity f g μ b z‖)) := by
  set M₁ := 4 * (1 + μ) * (1 + L)
  set c := 1 + M₁
  have hc0 : 0 < c := by positivity
  set K := (1 + (1 + μ) * L) / (2 * μ)
  set A := M₁ + 2 * (1 + μ) + 1
  set x := ζ.re
  set r := g x
  have hζ' : 0 < ζ'.im := hζ.trans_le hy
  have hxmem : x ∈ Icc (-b) b := abs_le.1 hx
  set ρ₀ := mainDensity f g μ b
  set δ := r / (2 * (1 + L))
  have hδ0 : 0 < δ := div_pos hr (by positivity)
  have hdist : ‖ζ' - ζ‖ ≤ M₁ * r := him ▸ norm_sub_le_im_of_re_eq hre hζ.le hy
  set D := 2 * M * K / r * (c / r)
  set near : ℂ → ℝ := (closedBall ζ (A * r)).indicator fun z ↦ D * ‖z - ζ‖⁻¹ with hnear
  set k : ℝ → ℝ := fun ξ ↦ 4 * ((|ξ - x| + δ) ^ 2)⁻¹ with hk
  have hk0 : ∀ ξ, 0 ≤ k ξ := fun ξ ↦ by positivity
  have hnear0 : ∀ z, 0 ≤ near z := fun z ↦ indicator_nonneg (fun _ _ ↦ by positivity) _
  change _ ≤ M₁ * r * (near z + c * (k z.re * ‖ρ₀ z‖))
  have hrhs : 0 ≤ near z + c * (k z.re * ‖ρ₀ z‖) :=
    add_nonneg (hnear0 z) (mul_nonneg hc0.le (mul_nonneg (hk0 _) (norm_nonneg _)))
  by_cases hzR : z ∈ corridorSet g μ b
  swap
  · have h0 : ρ₀ z = 0 := indicator_of_notMem hzR _
    rw [h0, mul_zero, mul_zero, sub_zero, norm_zero]
    rw [h0, norm_zero] at hrhs
    exact mul_nonneg (by positivity) hrhs
  set ξ := z.re
  have hξ : ξ ∈ Icc (-b) b := ⟨by linarith [hzR.1.1, hzR.1.2], hzR.1.2.le⟩
  have hlipξ := hlip ξ hξ x hxmem
  have h1 : |x - ξ| ≤ ‖ζ - z‖ := by simpa using abs_re_le_norm (ζ - z)
  have h2 : |x - ξ| + r ≤ c * ‖ζ' - z‖ := by
    have h3 := dist_corridor_ge hg hμ hL0 hzR hζ' (w := ζ') (by rwa [hre])
      (by rw [him, hre])
    rwa [hre] at h3
  have h5 : 0 < ‖ζ - z‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hz))
  have h6 : 0 < ‖ζ' - z‖ :=
    pos_of_mul_pos_right ((add_pos_of_nonneg_of_pos (abs_nonneg _) hr).trans_le h2) hc0.le
  have h7 : (ζ - z)⁻¹ * ρ₀ z - (ζ' - z)⁻¹ * ρ₀ z =
      (ζ' - ζ) * (ρ₀ z / ((ζ - z) * (ζ' - z))) := by
    rw [← sub_mul, inv_sub_inv (norm_pos_iff.1 h5) (norm_pos_iff.1 h6)]
    ring
  rw [h7, norm_mul, norm_div, norm_mul (ζ - z)]
  refine mul_le_mul hdist ?_ (by positivity) (by positivity)
  rcases le_or_gt |ξ - x| δ with hcase | hcase
  · have h9 : r / c ≤ ‖ζ' - z‖ := by
      rw [div_le_iff₀' hc0]
      exact le_trans (le_add_of_nonneg_left (abs_nonneg _)) h2
    obtain ⟨hball, hle⟩ := norm_mainDensity_div_le_near hg hμ hL0 hLb hf hζ hr hzR hlipξ hcase
      (him ▸ hy) h5 h9
    refine le_add_of_le_of_nonneg ?_
      (mul_nonneg hc0.le (mul_nonneg (hk0 _) (norm_nonneg _)))
    rw [hnear, indicator_of_mem hball]
    exact hle
  · refine le_add_of_nonneg_of_le (hnear0 z) ?_
    set a := |ξ - x| with ha
    have ha0 : 0 < a := hδ0.trans hcase
    have h8 : a ≤ ‖ζ - z‖ := by rwa [ha, abs_sub_comm]
    have h9 : a / c ≤ ‖ζ' - z‖ := by
      rw [div_le_iff₀' hc0, ha, abs_sub_comm]
      exact le_trans (le_add_of_nonneg_right hr.le) h2
    refine (norm_div_kernels_le hc0 ha0 hδ0 hcase.le h8 h9 (ρ₀ z)).trans_eq ?_
    rw [hk]

/-- The Cauchy transforms of `ρ₀` at a low point and at the high point above it. -/
private theorem exists_norm_cauchyTransform_sub_le (hg : IsCorridorProfile g ε) {μ b L : ℝ}
    (hμ : 0 < μ) (hb : 0 < b) (hL0 : 0 ≤ L) (hL : ∀ t ∈ Icc (-b) b, |deriv g t| ≤ L)
    (hlip : ∀ s ∈ Icc (-b) b, ∀ t ∈ Icc (-b) b, |g s - g t| ≤ L * |s - t|) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S₁ S₂ : Set ℂ) (f : ℂ → ℂ) (χ₁ : ℂ → ℝ) (M : ℝ),
      CorridorData S₁ S₂ f g μ b χ₁ → (∀ z ∈ upperHalfPlaneSet, ‖f z‖ ≤ M) → ∀ ζ ζ' : ℂ,
      0 < ζ.im → ζ'.re = ζ.re → ζ'.im = 4 * (1 + μ) * (1 + L) * g ζ.re → |ζ.re| ≤ b →
      0 < g ζ.re → ζ.im ≤ ζ'.im →
      ‖TauCeti.cauchyTransform (mainDensity f g μ b) ζ -
        TauCeti.cauchyTransform (mainDensity f g μ b) ζ'‖ ≤ C * M := by
  set M₁ := 4 * (1 + μ) * (1 + L)
  have hM₁0 : 0 < M₁ := by positivity
  set c := 1 + M₁
  have hc0 : 0 < c := by positivity
  set K := (1 + (1 + μ) * L) / (2 * μ)
  set A := M₁ + 2 * (1 + μ) + 1
  refine ⟨M₁ * K * c * (8 * π * A + 16 * μ * (1 + L)) / π, by positivity, ?_⟩
  intro S₁ S₂ f χ₁ M h hf ζ ζ' hζ hre him hx hr hy
  have hM0 : 0 ≤ M := nonneg_of_norm_le hf
  set x := ζ.re
  set r := g x
  have hζ' : 0 < ζ'.im := hζ.trans_le hy
  have hLb : ∀ t ∈ Icc 0 b, |deriv g t| ≤ L := fun t ht ↦ hL t ⟨by linarith [ht.1], ht.2⟩
  set ρ₀ := mainDensity f g μ b
  set δ := r / (2 * (1 + L)) with hδ
  have hδ0 : 0 < δ := div_pos hr (by positivity)
  set D := 2 * M * K / r * (c / r) with hD
  have hD0 : 0 ≤ D := by positivity
  set near : ℂ → ℝ := (closedBall ζ (A * r)).indicator fun z ↦ D * ‖z - ζ‖⁻¹ with hnear
  set k : ℝ → ℝ := fun ξ ↦ 4 * ((|ξ - x| + δ) ^ 2)⁻¹ with hk
  have hkc : Continuous k := by
    refine continuous_const.mul (Continuous.inv₀ (by fun_prop) fun ξ ↦ ?_)
    exact pow_ne_zero 2 (add_pos_of_nonneg_of_pos (abs_nonneg _) hδ0).ne'
  have hk0 : ∀ ξ, 0 ≤ k ξ := fun ξ ↦ by positivity
  obtain ⟨hfari, hfarle⟩ := integral_mul_mainDensity_le hg hμ hb.le hLb hL0
    h.aestronglyMeasurable hf hM0 hkc hk0
  have hneari : Integrable near := by
    refine (integrable_indicator_iff measurableSet_closedBall).2 ?_
    have h1 := ((Complex.locallyIntegrable_sub_inv ζ).integrableOn_isCompact
      (isCompact_closedBall ζ (A * r))).norm
    refine IntegrableOn.congr_fun (h1.const_mul D) (fun z _ ↦ ?_) measurableSet_closedBall
    simp only [norm_inv, norm_sub_rev]
  have hpt : ∀ᵐ z, ‖(ζ - z)⁻¹ * ρ₀ z - (ζ' - z)⁻¹ * ρ₀ z‖ ≤
      M₁ * r * (near z + c * (k z.re * ‖ρ₀ z‖)) := by
    filter_upwards [volume.ae_ne ζ] with z hz using
      norm_kernel_sub_kernel_mul_le hg hμ hL0 hLb hlip hf hM0 hζ hre him hx hr hy hz
  have hint : ∀ w : ℂ, 0 < w.im → Integrable fun z ↦ (w - z)⁻¹ * ρ₀ z := fun w hw ↦
    integrable_sub_inv_mul_mainDensity hg hμ hb.le hLb hL0 h.aestronglyMeasurable hf hM0 hw
  have hGi : Integrable fun z ↦ M₁ * r * (near z + c * (k z.re * ‖ρ₀ z‖)) :=
    (hneari.add (hfari.const_mul c)).const_mul _
  have hnearle : ∫ z, near z ≤ D * (4 * π * (A * r)) := by
    have hAr : 0 ≤ A * r := by positivity
    have h1 := TauCeti.integral_norm_sub_inv_closedBall_le_add (c := ζ) (w := ζ) hAr
      (mem_closedBall_self hAr)
    rw [hnear, integral_indicator measurableSet_closedBall, integral_const_mul]
    refine mul_le_mul_of_nonneg_left (h1.trans_eq ?_) hD0
    ring
  have hkle : ∫ ξ in (0 : ℝ)..b, k ξ ≤ 4 * (2 / δ) := by
    rw [hk, intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (integral_inv_sq_abs_sub_le hb.le hx hδ0).2 (by norm_num)
  rw [TauCeti.cauchyTransform_apply, TauCeti.cauchyTransform_apply]
  simp only [smul_eq_mul]
  rw [← mul_sub, ← integral_sub (hint ζ hζ) (hint ζ' hζ'), norm_mul, norm_inv, norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]
  have h1 := norm_integral_le_of_norm_le hGi hpt
  rw [integral_const_mul, integral_add hneari (hfari.const_mul c), integral_const_mul] at h1
  have h2 : ∫ z, k z.re * ‖ρ₀ z‖ ≤ M * K * μ * (4 * (2 / δ)) :=
    hfarle.trans (mul_le_mul_of_nonneg_left hkle (by positivity))
  have h3 := h1.trans (mul_le_mul_of_nonneg_left (add_le_add hnearle
    (mul_le_mul_of_nonneg_left h2 hc0.le)) (by positivity : 0 ≤ M₁ * r))
  refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq ?_
  rw [hD, hδ]
  field_simp
  ring

/-- The reflected integral at a point at distance `≥ d` of the reflected graph. -/
private theorem norm_reflectedIntegral_le (hg : IsCorridorProfile g ε) {b d L M : ℝ} (hb : 0 < b)
    (hd : 0 < d) (hf : ∀ z ∈ upperHalfPlaneSet, ‖f z‖ ≤ M) (hL : ∀ t ∈ Icc (-b) b, |deriv g t| ≤ L)
    {ζ : ℂ} (hdist : ∀ ξ ∈ Ioc 0 b, d ≤ ‖ζ - conj (graphPt g ξ)‖) :
    ‖reflectedIntegral f g b ζ‖ ≤ M * (1 + L) / d * b := by
  have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := b)
    (f := fun ξ ↦ f (graphPt g ξ) * (1 - ((deriv g ξ : ℝ) : ℂ) * I) /
      (ζ - conj (graphPt g ξ))) (C := M * (1 + L) / d) fun ξ hξ ↦ by
      rw [uIoc_of_le hb.le] at hξ
      have h3 := norm_reflected_numerator_le hg hf hξ.1 (hL ξ ⟨by linarith [hξ.1], hξ.2⟩)
      rw [norm_div]
      exact div_le_div₀ ((norm_nonneg _).trans h3) h3 hd (hdist ξ hξ)
  rwa [sub_zero, abs_of_pos hb] at h2

/-- The pointwise bound of `ρ₀(z) (ζ - z)⁻¹` when `re ζ` is away from `b`: for `re z < b / 2` the
kernel is bounded, and for `re z ≥ b / 2` the density is bounded. -/
private theorem norm_sub_inv_mul_mainDensity_le (hg : IsCorridorProfile g ε) {μ b L M m : ℝ}
    (hμ : 0 < μ) (hb : 0 < b) (hL0 : 0 ≤ L)
    (hlip : ∀ s ∈ Icc (-b) b, ∀ t ∈ Icc (-b) b, |g s - g t| ≤ L * |s - t|)
    (hLb : ∀ t ∈ Icc 0 b, |deriv g t| ≤ L) (hf : ∀ z ∈ upperHalfPlaneSet, ‖f z‖ ≤ M)
    (hm0 : 0 < m) (hm : ∀ ξ ∈ Icc (b / 2) b, m ≤ g ξ) {ζ : ℂ}
    (hfar : ∀ ξ ∈ Ioo 0 (b / 2), b / 4 ≤ |ζ.re - ξ|) (z : ℂ) :
    ‖(ζ - z)⁻¹ * mainDensity f g μ b z‖ ≤ 4 / b * ‖mainDensity f g μ b z‖ +
      (closedBall (0 : ℂ) (b + (1 + μ) * (L * b))).indicator
        (fun z ↦ M * ((1 + (1 + μ) * L) / (2 * μ)) / m * ‖(ζ - z)⁻¹‖) z := by
  have hM0 := nonneg_of_norm_le hf
  set K := (1 + (1 + μ) * L) / (2 * μ)
  have hK0 : 0 ≤ K := by positivity
  set R := b + (1 + μ) * (L * b)
  have h0 : 0 ≤ (closedBall (0 : ℂ) R).indicator (fun z ↦ M * K / m * ‖(ζ - z)⁻¹‖) z :=
    indicator_nonneg (fun _ _ ↦ by positivity) _
  have h1 : 0 ≤ 4 / b * ‖mainDensity f g μ b z‖ := by positivity
  by_cases hzR : z ∈ corridorSet g μ b
  swap
  · rw [mainDensity, indicator_of_notMem hzR, mul_zero, norm_zero]
    exact add_nonneg (by positivity) h0
  rw [norm_mul]
  rcases lt_or_ge z.re (b / 2) with hz | hz
  · refine le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) h0
    have h2 : b / 4 ≤ ‖ζ - z‖ := (hfar _ ⟨hzR.1.1, hz⟩).trans
      (by simpa using abs_re_le_norm (ζ - z))
    rw [norm_inv, ← inv_div b 4]
    exact inv_anti₀ (by positivity) h2
  · refine le_add_of_nonneg_of_le h1 ?_
    have hzb : z ∈ closedBall (0 : ℂ) R :=
      mem_closedBall_zero_iff.2 (norm_le_of_mem_corridorSet hg hμ.le hL0 hlip hzR)
    rw [indicator_of_mem hzb, mul_comm (M * K / m)]
    refine mul_le_mul_of_nonneg_left ((norm_mainDensity_le hg hμ hLb hf hzR).trans ?_)
      (norm_nonneg _)
    exact div_le_div_of_nonneg_left (mul_nonneg hM0 hK0) hm0 (hm _ ⟨hz, hzR.1.2.le⟩)

/-- **Case A**: away from the point `b` the two terms are separately bounded. -/
private theorem exists_norm_main_away_le (hg : IsCorridorProfile g ε) {μ b : ℝ} (hμ : 0 < μ)
    (hb : 0 < b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S₁ S₂ : Set ℂ) (f : ℂ → ℂ) (χ₁ : ℂ → ℝ) (M : ℝ),
      CorridorData S₁ S₂ f g μ b χ₁ → (∀ z ∈ upperHalfPlaneSet, ‖f z‖ ≤ M) → ∀ ζ : ℂ, 0 < ζ.im →
      ¬(-(b / 4) < ζ.re ∧ ζ.re < 3 * b / 4) →
      ‖TauCeti.cauchyTransform (mainDensity f g μ b) ζ +
        (2 * π * I)⁻¹ * reflectedIntegral f g b ζ‖ ≤ C * M := by
  obtain ⟨L, hL0, hL, hlip⟩ := hg.exists_lipschitz b
  have hLb : ∀ t ∈ Icc 0 b, |deriv g t| ≤ L := fun t ht ↦ hL t ⟨by linarith [ht.1], ht.2⟩
  have hb2 : (b / 2) ∈ Icc (b / 2) b := ⟨le_rfl, by linarith⟩
  obtain ⟨t₀, ht₀, hmin⟩ := (isCompact_Icc (a := b / 2) (b := b)).exists_isMinOn ⟨_, hb2⟩
    hg.contDiff.continuous.continuousOn
  set m := g t₀
  have hm0 : 0 < m := hg.pos _ (by linarith [ht₀.1])
  set K := (1 + (1 + μ) * L) / (2 * μ)
  set R := b + (1 + μ) * (L * b)
  set V := 2 * π + (volume (closedBall (0 : ℂ) R)).toReal
  set d := min (b / 4) m
  have hd0 : 0 < d := lt_min (by positivity) hm0
  set Ca := π⁻¹ * (4 / b * (K * μ * b) + K / m * V) + (2 * π)⁻¹ * ((1 + L) / d * b) with hCa
  have hCa0 : 0 ≤ Ca := by positivity
  refine ⟨Ca, hCa0, fun S₁ S₂ f χ₁ M h hf ζ hζ hcase ↦ ?_⟩
  have hM0 : 0 ≤ M := nonneg_of_norm_le hf
  set x := ζ.re with hxdef
  have hfar : ∀ ξ ∈ Ioo 0 (b / 2), b / 4 ≤ |x - ξ| := fun ξ hξ ↦ by
    rcases not_and_or.1 hcase with h1 | h1
    · rw [abs_sub_comm]
      exact le_trans (by linarith [hξ.1, not_lt.1 h1]) (le_abs_self _)
    · exact le_trans (by linarith [hξ.2, not_lt.1 h1]) (le_abs_self _)
  have hmle : ∀ ξ ∈ Icc (b / 2) b, m ≤ g ξ := fun ξ hξ ↦ hmin hξ
  obtain ⟨hρi, hρle⟩ :=
    integrable_mainDensity hg hμ hb.le hLb hL0 h.aestronglyMeasurable hf hM0
  set ρ₀ := mainDensity f g μ b
  have hpt : ∀ z, ‖(ζ - z)⁻¹ * ρ₀ z‖ ≤ 4 / b * ‖ρ₀ z‖ +
      (closedBall (0 : ℂ) R).indicator (fun z ↦ M * K / m * ‖(ζ - z)⁻¹‖) z := fun z ↦
    norm_sub_inv_mul_mainDensity_le hg hμ hb hL0 hlip hLb hf hm0 hmle hfar z
  have hind : Integrable ((closedBall (0 : ℂ) R).indicator fun z ↦ M * K / m * ‖(ζ - z)⁻¹‖) :=
    (integrable_indicator_iff measurableSet_closedBall).2
      ((integrableOn_norm_sub_inv_closedBall ζ R).const_mul _)
  have h1 := norm_integral_le_of_norm_le ((hρi.norm.const_mul (4 / b)).add hind) (ae_of_all _ hpt)
  simp only [Pi.add_apply] at h1
  rw [integral_add (hρi.norm.const_mul (4 / b)) hind, integral_const_mul,
    integral_indicator measurableSet_closedBall, integral_const_mul] at h1
  have hVle : ‖TauCeti.cauchyTransform ρ₀ ζ‖ ≤
      π⁻¹ * (4 / b * (M * K * μ * b) + M * K / m * V) := by
    rw [TauCeti.cauchyTransform_apply]
    simp only [smul_eq_mul]
    rw [norm_mul, norm_inv, norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    refine mul_le_mul_of_nonneg_left (h1.trans (add_le_add ?_ ?_)) (by positivity)
    · exact mul_le_mul_of_nonneg_left hρle (by positivity)
    · exact mul_le_mul_of_nonneg_left (integral_norm_sub_inv_closedBall_le' ζ R)
        (by positivity)
  have hWle : ‖reflectedIntegral f g b ζ‖ ≤ M * (1 + L) / d * b := by
    refine norm_reflectedIntegral_le hg hb hd0 hf hL fun ξ hξ ↦ ?_
    rcases lt_or_ge ξ (b / 2) with hz | hz
    · refine (min_le_left _ _).trans ((hfar ξ ⟨hξ.1, hz⟩).trans ?_)
      simpa [graphPt, ← hxdef] using abs_re_le_norm (ζ - conj (graphPt g ξ))
    · refine (min_le_right _ _).trans ((hmle ξ ⟨hz, hξ.2⟩).trans ?_)
      exact le_trans (le_add_of_nonneg_left hζ.le) (im_add_le_norm_sub_conj g ζ ξ)
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_inv_two_pi_I]
  refine (add_le_add hVle (mul_le_mul_of_nonneg_left hWle (by positivity))).trans_eq ?_
  rw [hCa]
  ring

/-- The bound of `C[ρ₀] + (2πi)⁻¹ ∫_{γ̄₁}` in `ℂ⁺`. -/
private theorem exists_norm_main_le (hg : IsCorridorProfile g ε) {μ b : ℝ} (hμ : 0 < μ)
    (hb : 0 < b) :
    ∃ C : ℝ, ∀ (S₁ S₂ : Set ℂ) (f : ℂ → ℂ) (χ₁ : ℂ → ℝ) (M : ℝ),
      CorridorData S₁ S₂ f g μ b χ₁ → (∀ z ∈ upperHalfPlaneSet, ‖f z‖ ≤ M) → ∀ ζ : ℂ, 0 < ζ.im →
      ‖TauCeti.cauchyTransform (mainDensity f g μ b) ζ +
        (2 * π * I)⁻¹ * reflectedIntegral f g b ζ‖ ≤ C * M := by
  obtain ⟨L, hL0, hL, hlip⟩ := hg.exists_lipschitz b
  set M₁ := 4 * (1 + μ) * (1 + L)
  have hM₁0 : 0 < M₁ := by positivity
  obtain ⟨Ch, hCh0, hCh⟩ := exists_norm_main_high_le hg hμ hb hL0 hlip
  obtain ⟨Cv, hCv0, hCv⟩ := exists_norm_cauchyTransform_sub_le hg hμ hb hL0 hL hlip
  obtain ⟨Cw, hCw0, hCw⟩ := exists_norm_reflected_sub_le hg (μ := μ) (A := M₁) hb hL0 hM₁0.le
    hL hlip
  obtain ⟨Ca, hCa0, hCa⟩ := exists_norm_main_away_le hg hμ hb
  refine ⟨Ca + Ch + (Cv + (2 * π)⁻¹ * Cw), ?_⟩
  intro S₁ S₂ f χ₁ M h hf ζ hζ
  have hM0 : 0 ≤ M := nonneg_of_norm_le hf
  have hsum : (Ca + Ch + (Cv + (2 * π)⁻¹ * Cw)) * M =
      Ca * M + Ch * M + (Cv * M + (2 * π)⁻¹ * (Cw * M)) := by ring
  have hCaM : 0 ≤ Ca * M := mul_nonneg hCa0 hM0
  have hChM : 0 ≤ Ch * M := mul_nonneg hCh0 hM0
  have hrest : 0 ≤ Cv * M + (2 * π)⁻¹ * (Cw * M) := by positivity
  rw [hsum]
  set x := ζ.re
  by_cases hcase : -(b / 4) < x ∧ x < 3 * b / 4
  swap
  · refine le_add_of_le_of_nonneg (le_add_of_le_of_nonneg ?_ hChM) hrest
    exact hCa S₁ S₂ f χ₁ M h hf ζ hζ hcase
  · have hx1 := hcase.1.le
    have hx2 := hcase.2.le
    have hx : |x| ≤ b := abs_le.2 ⟨by linarith, by linarith⟩
    rcases le_or_gt (M₁ * g x) ζ.im with hy | hy
    · exact le_add_of_le_of_nonneg (le_add_of_nonneg_of_le hCaM
        (hCh S₁ S₂ f χ₁ M h hf ζ hζ hx1 hx2 hy)) hrest
    rw [add_assoc]
    refine le_add_of_nonneg_of_le hCaM ?_
    have hr : 0 < g x :=
      pos_of_mul_pos_right (hζ.trans hy) hM₁0.le
    set ζ' : ℂ := ⟨x, M₁ * g x⟩
    have hζ'0 : 0 < ζ'.im := mul_pos hM₁0 hr
    have hhigh := hCh S₁ S₂ f χ₁ M h hf ζ' hζ'0 hx1 hx2 le_rfl
    have hVd := hCv S₁ S₂ f χ₁ M h hf ζ ζ' hζ rfl rfl hx hr hy.le
    have hdist : ‖ζ' - ζ‖ ≤ M₁ * g x := norm_sub_le_im_of_re_eq rfl hζ.le hy.le
    have hWd := hCw S₁ S₂ f χ₁ M h hf ζ ζ' hζ hζ'0 rfl hx hr hdist
    have hhigh' : ‖TauCeti.cauchyTransform (mainDensity f g μ b) ζ' +
        (2 * π * I)⁻¹ * reflectedIntegral f g b ζ'‖ ≤ Ch * M := hhigh
    set V₁ := TauCeti.cauchyTransform (mainDensity f g μ b) ζ
    set V₂ := TauCeti.cauchyTransform (mainDensity f g μ b) ζ'
    set W₁ := reflectedIntegral f g b ζ
    set W₂ := reflectedIntegral f g b ζ'
    have h1 : V₁ + (2 * π * I)⁻¹ * W₁ = (V₂ + (2 * π * I)⁻¹ * W₂) +
        ((V₁ - V₂) + (2 * π * I)⁻¹ * (W₁ - W₂)) := by ring
    rw [h1]
    refine (norm_add_le _ _).trans (add_le_add hhigh' ((norm_add_le _ _).trans
      (add_le_add hVd ?_)))
    rw [norm_mul, norm_inv_two_pi_I]
    exact mul_le_mul_of_nonneg_left hWd (by positivity)

end SepSing
