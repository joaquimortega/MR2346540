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

## Main results

* `locallyLipschitzOn_corridorCutoff`
* `exists_norm_fderiv_corridorCutoff_mul_im_le`: condition (b) of Theorem 3.
* `isCarlesonHalfPlane_corridorCutoff`: condition (a) of Theorem 3.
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

/-- `χ₀ = 0` below the corridor. -/
theorem corridorCutoff_eq_zero {w : ℂ} (h : w.im < g w.re) : corridorCutoff g μ w = 0 :=
  ite_eq_left h

/-- `χ₀ = 1` above the corridor. -/
theorem corridorCutoff_eq_one (hμ : 0 ≤ μ) (hg : ∀ t, 0 ≤ g t) {w : ℂ}
    (h : (1 + μ) * g w.re < w.im) : corridorCutoff g μ w = 1 := by
  have h' : ¬w.im < g w.re := by nlinarith [hg w.re]
  rw [corridorCutoff, ite_eq_right h', ite_eq_right (not_le.2 h)]

/-- `χ₀ = 0` near the points below the corridor. -/
theorem corridorCutoff_eventuallyEq_zero (hg : Continuous g) (μ : ℝ) {z : ℂ} (h : z.im < g z.re) :
    corridorCutoff g μ =ᶠ[𝓝 z] fun _ ↦ 0 := by
  filter_upwards [(isOpen_lt Complex.continuous_im (hg.comp Complex.continuous_re)).mem_nhds h]
    with w hw using corridorCutoff_eq_zero hw

/-- `χ₀ = 1` near the points above the corridor. -/
theorem corridorCutoff_eventuallyEq_one (hμ : 0 ≤ μ) (hg : ∀ t, 0 ≤ g t) (hgc : Continuous g)
    {z : ℂ} (h : (1 + μ) * g z.re < z.im) : corridorCutoff g μ =ᶠ[𝓝 z] fun _ ↦ 1 := by
  have ho : IsOpen {w : ℂ | (1 + μ) * g w.re < w.im} :=
    isOpen_lt (continuous_const.mul (hgc.comp Complex.continuous_re)) Complex.continuous_im
  filter_upwards [ho.mem_nhds h] with w hw using corridorCutoff_eq_one hμ hg hw

private theorem corridorCutoff_eq_clamp (hμ : 0 < μ) {w : ℂ} (h : 0 < g w.re) :
    corridorCutoff g μ w = max 0 (min 1 ((w.im - g w.re) / (μ * g w.re))) := by
  have hd : 0 < μ * g w.re := mul_pos hμ h
  unfold corridorCutoff
  split_ifs with h1 h2
  · have : (w.im - g w.re) / (μ * g w.re) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le
    rw [min_eq_right (this.trans zero_le_one), max_eq_left this]
  · have h3 : (w.im - g w.re) / (μ * g w.re) ≤ 1 := (div_le_one hd).2 (by linarith)
    have h4 : 0 ≤ (w.im - g w.re) / (μ * g w.re) := div_nonneg (by linarith) hd.le
    rw [min_eq_right h3, max_eq_right h4]
  · have : 1 ≤ (w.im - g w.re) / (μ * g w.re) := (one_le_div hd).2 (by linarith)
    rw [min_eq_left this, max_eq_right zero_le_one]

/-- Near a point where `g > 0` the cutoff is Lipschitz, with an explicit constant. -/
private theorem exists_lipschitzOnWith_corridorCutoff (hμ : 0 < μ) (hL : LipschitzWith L g)
    {z : ℂ} (ha : 0 < g z.re) {r : ℝ} (hr : r ≤ g z.re / (2 * (L + 1))) (hr0 : 0 < r) :
    ∃ t ∈ 𝓝 z, LipschitzOnWith
      (Real.toNNReal ((2 / g z.re + 4 * (|z.im| + r) * L / g z.re ^ 2) / μ))
      (corridorCutoff g μ) t := by
  set a := g z.re with ha_def
  set B := |z.im| + r
  have hB : 0 ≤ B := by positivity
  refine ⟨ball z r, ball_mem_nhds z hr0, LipschitzOnWith.of_dist_le_mul fun v hv w hw ↦ ?_⟩
  have hlow : ∀ u ∈ ball z r, a / 2 ≤ g u.re := fun u hu ↦ by
    have h1 : |u.re - z.re| ≤ r := by
      rw [← sub_re]
      exact (abs_re_le_norm _).trans (mem_ball_iff_norm.1 hu).le
    have h2 : |g u.re - a| ≤ L * r := by
      have h3 := hL.dist_le_mul u.re z.re
      rw [Real.dist_eq, Real.dist_eq] at h3
      exact h3.trans (mul_le_mul_of_nonneg_left h1 L.coe_nonneg)
    have h4 : L * r ≤ a / 2 := by
      rw [le_div_iff₀ (by positivity)] at hr
      nlinarith
    linarith [(abs_le.1 (h2.trans h4)).1]
  have him : |w.im| ≤ B := by
    have h1 : |w.im - z.im| ≤ r := by
      rw [← sub_im]
      exact (abs_im_le_norm _).trans (mem_ball_iff_norm.1 hw).le
    linarith [abs_sub_abs_le_abs_sub w.im z.im]
  have hgv : 0 < g v.re := lt_of_lt_of_le (half_pos ha) (hlow v hv)
  have hgw : 0 < g w.re := lt_of_lt_of_le (half_pos ha) (hlow w hw)
  have hclamp : LipschitzWith 1 fun x : ℝ ↦ max 0 (min 1 x) :=
    (LipschitzWith.id.const_min 1).const_max 0
  rw [corridorCutoff_eq_clamp hμ hgv, corridorCutoff_eq_clamp hμ hgw,
    Real.coe_toNNReal _ (by positivity)]
  refine (hclamp.dist_le_mul _ _).trans ?_
  have heq : (v.im - g v.re) / (μ * g v.re) - (w.im - g w.re) / (μ * g w.re) =
      ((v.im - w.im) / g v.re + w.im * (g w.re - g v.re) / (g v.re * g w.re)) / μ := by
    field_simp
    ring
  rw [NNReal.coe_one, one_mul, Real.dist_eq, heq, abs_div, abs_of_pos hμ, div_mul_eq_mul_div]
  gcongr
  have h1 : |v.im - w.im| ≤ dist v w := by
    rw [← sub_im, dist_eq_norm]; exact abs_im_le_norm _
  have h2 : |g w.re - g v.re| ≤ L * dist v w := by
    rw [← Real.dist_eq, dist_comm v w]
    refine (hL.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ L.coe_nonneg)
    rw [Real.dist_eq, ← sub_re, dist_eq_norm]; exact abs_re_le_norm _
  refine (abs_add_le _ _).trans ?_
  rw [abs_div, abs_div, abs_mul, abs_of_pos hgv, abs_of_pos (mul_pos hgv hgw)]
  calc |v.im - w.im| / g v.re + |w.im| * |g w.re - g v.re| / (g v.re * g w.re)
      ≤ dist v w / (a / 2) + B * (L * dist v w) / (a / 2 * (a / 2)) := by
        gcongr
        exacts [hlow v hv, hlow v hv, hlow w hw]
    _ = (2 / a + 4 * B * L / a ^ 2) * dist v w := by field_simp; ring

/-- The integral over `ℂ` is the iterated integral over the real and the imaginary part. -/
theorem lintegral_complex_eq_lintegral_lintegral {F : ℂ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z, F z = ∫⁻ x : ℝ, ∫⁻ y : ℝ, F ⟨x, y⟩ := by
  rw [← volume_preserving_equiv_real_prod.symm.lintegral_comp hF]
  exact lintegral_prod _ (hF.comp measurableEquivRealProd.symm.measurable).aemeasurable

/-- `∫⁻` over a vertical strip, bounded by a bound of the integrals over the vertical lines. -/
private theorem setLIntegral_re_le {F : ℂ → ℝ≥0∞} (hF : Measurable F) {s : Set ℝ}
    (hs : MeasurableSet s) {M : ℝ≥0∞} (h : ∀ x : ℝ, ∫⁻ y : ℝ, F ⟨x, y⟩ ≤ M) :
    ∫⁻ z in Complex.re ⁻¹' s, F z ≤ M * volume s := by
  rw [← lintegral_indicator (measurable_re hs),
    lintegral_complex_eq_lintegral_lintegral (hF.indicator (measurable_re hs)),
    ← lintegral_indicator_const hs]
  refine lintegral_mono fun x ↦ ?_
  by_cases hx : x ∈ s
  · simpa [indicator_apply, hx] using h x
  · simp [hx]

/-- The integral of `C / y` across the corridor. -/
private theorem setLIntegral_const_div_le (hμ : 0 < μ) {c C : ℝ} (hc : 0 ≤ c) (hC : 0 ≤ C) :
    ∫⁻ y in Icc c ((1 + μ) * c), ENNReal.ofReal (C / y) ≤
      ENNReal.ofReal (C * Real.log (1 + μ)) := by
  rcases hc.eq_or_lt with h0 | h0
  · rw [← h0, mul_zero, Icc_self, setLIntegral_measure_zero _ _ Real.volume_singleton]
    exact zero_le
  have hle : c ≤ (1 + μ) * c := by nlinarith
  have hint : IntegrableOn (fun y ↦ C / y) (Icc c ((1 + μ) * c)) :=
    (continuousOn_const.div continuousOn_id fun y (hy : y ∈ Icc c ((1 + μ) * c)) ↦
      (h0.trans_le hy.1).ne').integrableOn_compact isCompact_Icc
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ fun y hy ↦
      div_nonneg hC (h0.le.trans hy.1))),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle]
  simp_rw [div_eq_mul_inv]
  rw [intervalIntegral.integral_const_mul, integral_inv_of_pos h0 (h0.trans_le hle),
    mul_div_cancel_right₀ _ h0.ne']

/-- The hyperbolic width of the corridor is constant: the pseudo-hyperbolic distance in `ℂ⁺` of
`ξ + ig(ξ)` and `ξ + i(1 + μ)g(ξ)` is `μ / (2 + μ)`. -/
theorem pseudoHyperbolic_corridor {ξ η : ℝ} (hμ : 0 < μ) (hη : 0 < η) :
    ‖((ξ : ℂ) + η * I) - (ξ + ((1 + μ) * η : ℝ) * I)‖ /
      ‖((ξ : ℂ) + η * I) - conj ((ξ : ℂ) + ((1 + μ) * η : ℝ) * I)‖ = μ / (2 + μ) := by
  have h1 : ((ξ : ℂ) + η * I) - (ξ + ((1 + μ) * η : ℝ) * I) = ((-(μ * η) : ℝ) : ℂ) * I := by
    push_cast; ring
  have h2 : ((ξ : ℂ) + η * I) - conj ((ξ : ℂ) + ((1 + μ) * η : ℝ) * I)
      = (((2 + μ) * η : ℝ) : ℂ) * I := by
    rw [map_add, map_mul, conj_ofReal, conj_ofReal, conj_I]; push_cast; ring
  rw [h1, h2, norm_mul, norm_mul, norm_I, mul_one, mul_one, norm_real, norm_real, norm_neg,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    mul_div_mul_right _ _ hη.ne']

/-- `0 ≤ χ₀ ≤ 1` in the upper half-plane. -/
theorem corridorCutoff_mem_Icc (hμ : 0 < μ) (hg : ∀ t, 0 ≤ g t) (z : ℂ) :
    corridorCutoff g μ z ∈ Icc (0 : ℝ) 1 := by
  unfold corridorCutoff
  split_ifs with h1 h2
  · simp
  · rcases (hg z.re).eq_or_lt with h0 | h0
    · simp [← h0]
    · have hd : 0 < μ * g z.re := mul_pos hμ h0
      refine ⟨div_nonneg (by linarith) hd.le, (div_le_one hd).2 ?_⟩
      linarith
  · simp

/-- `χ₀` is locally Lipschitz in the upper half-plane. -/
theorem locallyLipschitzOn_corridorCutoff (hμ : 0 < μ) (hg : ∀ t, 0 ≤ g t)
    (hL : LipschitzWith L g) : LocallyLipschitzOn upperHalfPlaneSet (corridorCutoff g μ) := by
  intro z₀ (hz₀ : 0 < z₀.im)
  have hgc : Continuous fun w : ℂ ↦ g w.re := hL.continuous.comp Complex.continuous_re
  rcases (hg z₀.re).eq_or_lt with h0 | h0
  · have h1 : ∀ᶠ w in 𝓝 z₀, (1 + μ) * g w.re < w.im :=
      (isOpen_lt (continuous_const.mul hgc) Complex.continuous_im).mem_nhds
        (show (1 + μ) * g z₀.re < z₀.im by rw [← h0, mul_zero]; exact hz₀)
    refine ⟨0, _, mem_nhdsWithin_of_mem_nhds h1, LipschitzOnWith.of_dist_le_mul fun v hv w hw ↦ ?_⟩
    rw [corridorCutoff_eq_one hμ.le hg hv, corridorCutoff_eq_one hμ.le hg hw]
    simp
  · obtain ⟨t, ht, hlip⟩ := exists_lipschitzOnWith_corridorCutoff hμ hL h0
      (r := g z₀.re / (2 * (L + 1))) le_rfl (div_pos h0 (by positivity))
    exact ⟨_, t, mem_nhdsWithin_of_mem_nhds ht, hlip⟩

/-- `∇χ₀ = 0` outside the closed corridor. -/
theorem fderiv_corridorCutoff_eq_zero (hμ : 0 < μ) (hg : ∀ t, 0 ≤ g t) (hgc : Continuous g) {z : ℂ}
    (h : z.im < g z.re ∨ (1 + μ) * g z.re < z.im) :
    fderiv ℝ (corridorCutoff g μ) z = 0 := by
  rcases h with h | h
  · rw [(corridorCutoff_eventuallyEq_zero hgc μ h).fderiv_eq]; simp
  · rw [(corridorCutoff_eventuallyEq_one hμ.le hg hgc h).fderiv_eq]; simp

/-- `|∇χ₀(ξ + iη)| ≤ K / g(ξ)` where `g(ξ) > 0`, with a constant `K` that does not depend on the
point. -/
theorem exists_norm_fderiv_corridorCutoff_le (hμ : 0 < μ) (hg : ∀ t, 0 ≤ g t)
    (hL : LipschitzWith L g) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z : ℂ, 0 < z.im → 0 < g z.re →
      ‖fderiv ℝ (corridorCutoff g μ) z‖ ≤ K / g z.re := by
  refine ⟨(2 + 4 * (2 + μ) * L) / μ, by positivity, fun z _ ha ↦ ?_⟩
  by_cases h : z.im < g z.re ∨ (1 + μ) * g z.re < z.im
  · rw [fderiv_corridorCutoff_eq_zero hμ hg hL.continuous h, norm_zero]
    positivity
  rw [not_or, not_lt, not_lt] at h
  set a := g z.re with ha_def
  have hr : 0 < a / (2 * (L + 1)) := div_pos ha (by positivity)
  have hra : a / (2 * (L + 1)) ≤ a :=
    div_le_self ha.le (by have := L.coe_nonneg; linarith)
  obtain ⟨t, ht, hlip⟩ := exists_lipschitzOnWith_corridorCutoff hμ hL ha le_rfl hr
  refine (norm_fderiv_le_of_lipschitzOn ℝ ht hlip).trans ?_
  have hz0 : 0 ≤ z.im := ha.le.trans h.1
  rw [Real.coe_toNNReal _ (by positivity), ← ha_def]
  have hB : |z.im| + a / (2 * (L + 1)) ≤ (2 + μ) * a := by
    rw [abs_of_nonneg hz0]; linarith [h.2]
  calc (2 / a + 4 * (|z.im| + a / (2 * (L + 1))) * L / a ^ 2) / μ
      ≤ (2 / a + 4 * ((2 + μ) * a) * L / a ^ 2) / μ := by gcongr
    _ = (2 + 4 * (2 + μ) * L) / μ / a := by field_simp

/-- Condition (b) of Theorem 3 for `χ₀`: `|∇χ₀| ≤ C / η`. -/
theorem exists_norm_fderiv_corridorCutoff_mul_im_le (hμ : 0 < μ) (hg : ∀ t, 0 ≤ g t)
    (hL : LipschitzWith L g) :
    ∃ C : ℝ, ∀ z : ℂ, 0 < z.im → ‖fderiv ℝ (corridorCutoff g μ) z‖ * z.im ≤ C := by
  obtain ⟨K, hK, h⟩ := exists_norm_fderiv_corridorCutoff_le hμ hg hL
  refine ⟨K * (1 + μ), fun z hz ↦ ?_⟩
  by_cases hout : z.im < g z.re ∨ (1 + μ) * g z.re < z.im
  · rw [fderiv_corridorCutoff_eq_zero hμ hg hL.continuous hout, norm_zero, zero_mul]
    positivity
  rw [not_or, not_lt, not_lt] at hout
  have ha : 0 < g z.re := by
    refine (hg z.re).lt_of_ne fun h0 ↦ ?_
    rw [← h0, mul_zero] at hout
    linarith [hout.2]
  calc ‖fderiv ℝ (corridorCutoff g μ) z‖ * z.im
      ≤ K / g z.re * ((1 + μ) * g z.re) := by
        gcongr
        · exact h z hz ha
        · exact hout.2
    _ = K * (1 + μ) := by field_simp

/-- Condition (a) of Theorem 3 for `χ₀`: `|∇χ₀| dA` is a Carleson measure. -/
theorem isCarlesonHalfPlane_corridorCutoff (hμ : 0 < μ) (hg : ∀ t, 0 ≤ g t)
    (hL : LipschitzWith L g) :
    IsCarlesonHalfPlane ((volume.restrict upperHalfPlaneSet).withDensity
      fun z ↦ ‖fderiv ℝ (corridorCutoff g μ) z‖ₑ) := by
  obtain ⟨C, hC⟩ := exists_norm_fderiv_corridorCutoff_mul_im_le hμ hg hL
  set C' := max C 0
  have hC0 : 0 ≤ C' := le_max_right _ _
  set T : Set ℂ := {z | g z.re ≤ z.im ∧ z.im ≤ (1 + μ) * g z.re}
  set F : ℂ → ℝ≥0∞ := T.indicator fun z ↦ ENNReal.ofReal (C' / z.im) with hF
  have hgc : Continuous fun w : ℂ ↦ g w.re := hL.continuous.comp Complex.continuous_re
  have hT : MeasurableSet T :=
    ((isClosed_le hgc Complex.continuous_im).inter
      (isClosed_le Complex.continuous_im (continuous_const.mul hgc))).measurableSet
  have hFm : Measurable F :=
    (measurable_const.div Complex.measurable_im).ennreal_ofReal.indicator hT
  refine ⟨C' * Real.log (1 + μ), fun a b _ ↦ ?_⟩
  set B : Set ℂ := Ioo a b ×ℂ Ioo 0 (b - a)
  have hB : MeasurableSet B := (isOpen_Ioo.reProdIm isOpen_Ioo).measurableSet
  have hBH : B ⊆ upperHalfPlaneSet := fun z hz ↦ hz.2.1
  rw [withDensity_apply _ hB, Measure.restrict_restrict_of_subset hBH]
  calc ∫⁻ z in B, ‖fderiv ℝ (corridorCutoff g μ) z‖ₑ
      ≤ ∫⁻ z in Complex.re ⁻¹' Ioo a b, F z := by
        refine (setLIntegral_mono hFm fun z hz ↦ ?_).trans
          (lintegral_mono_set fun z hz ↦ hz.1)
        have hz0 : 0 < z.im := hz.2.1
        by_cases h : z ∈ T
        · rw [hF, indicator_of_mem h, ← ofReal_norm]
          refine ENNReal.ofReal_le_ofReal ((le_div_iff₀ hz0).2 ?_)
          exact (hC z hz0).trans (le_max_left _ _)
        · have hout : z.im < g z.re ∨ (1 + μ) * g z.re < z.im := by
            rcases lt_or_ge z.im (g z.re) with h1 | h1
            · exact Or.inl h1
            · exact Or.inr (lt_of_not_ge fun h2 ↦ h ⟨h1, h2⟩)
          rw [fderiv_corridorCutoff_eq_zero hμ hg hL.continuous hout, ← ofReal_norm, norm_zero,
            ENNReal.ofReal_zero]
          exact zero_le
    _ ≤ ENNReal.ofReal (C' * Real.log (1 + μ)) * volume (Ioo a b) :=
        setLIntegral_re_le hFm measurableSet_Ioo fun x ↦ by
          have hsec : ∀ y : ℝ, F ⟨x, y⟩ =
              (Icc (g x) ((1 + μ) * g x)).indicator (fun y ↦ ENNReal.ofReal (C' / y)) y :=
            fun y ↦ rfl
          simp_rw [hsec]
          rw [lintegral_indicator measurableSet_Icc]
          exact setLIntegral_const_div_le hμ (hg x) hC0
    _ = ENNReal.ofReal (C' * Real.log (1 + μ) * (b - a)) := by
        rw [Real.volume_Ioo, ← ENNReal.ofReal_mul]
        exact mul_nonneg hC0 (Real.log_nonneg (by linarith))

end SepSing
