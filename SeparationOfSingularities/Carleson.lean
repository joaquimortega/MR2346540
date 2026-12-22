/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import SeparationOfSingularities.Defs
import AnalysisToolkit.Sequences.CarlesonLine

/-!
# Carleson measures in the upper half-plane

Elementary properties of `SepSing.IsCarlesonHalfPlane`, and the Poisson type bound
`∫_{0 < Im w ≤ Im z} Im z / |w - z̄|² dν(w) ≤ K`, which is what the formula of Jones uses.

## Main results

* `IsCarlesonHalfPlane.mono`, `.add`, `.smul`, `isCarlesonHalfPlane_withDensity_of_le`.
* `IsCarlesonHalfPlane.measure_inter_ball_lt_top`
* `IsCarlesonHalfPlane.exists_lintegral_le`: the Poisson type bound.
-/

public section

open Complex Set MeasureTheory Metric Filter Topology UpperHalfPlane
open scoped ENNReal ComplexConjugate Real

namespace SepSing

variable {ν ν' : Measure ℂ}

/-- The constant in the Carleson condition may be taken nonnegative. -/
private theorem IsCarlesonHalfPlane.exists_nonneg (h : IsCarlesonHalfPlane ν) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ a b : ℝ, a < b → ν (Ioo a b ×ℂ Ioo 0 (b - a)) ≤ ENNReal.ofReal (C * (b - a)) := by
  obtain ⟨C, hC⟩ := h
  refine ⟨max C 0, le_max_right _ _, fun a b hab ↦ (hC a b hab).trans
    (ENNReal.ofReal_le_ofReal ?_)⟩
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (sub_nonneg.2 hab.le)

/-- A measure below a Carleson measure is a Carleson measure. -/
theorem IsCarlesonHalfPlane.mono (h : IsCarlesonHalfPlane ν) (hle : ν' ≤ ν) :
    IsCarlesonHalfPlane ν' := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, fun a b hab ↦ (hle _).trans (hC a b hab)⟩

/-- The sum of two Carleson measures. -/
theorem IsCarlesonHalfPlane.add (h : IsCarlesonHalfPlane ν) (h' : IsCarlesonHalfPlane ν') :
    IsCarlesonHalfPlane (ν + ν') := by
  obtain ⟨C, hC0, hC⟩ := h.exists_nonneg
  obtain ⟨D, hD0, hD⟩ := h'.exists_nonneg
  refine ⟨C + D, fun a b hab ↦ ?_⟩
  have hab' : 0 ≤ b - a := sub_nonneg.2 hab.le
  rw [add_apply, add_mul, ENNReal.ofReal_add (mul_nonneg hC0 hab') (mul_nonneg hD0 hab')]
  exact add_le_add (hC a b hab) (hD a b hab)

/-- A multiple of a Carleson measure. -/
theorem IsCarlesonHalfPlane.smul (h : IsCarlesonHalfPlane ν) {c : ℝ≥0∞} (hc : c ≠ ∞) :
    IsCarlesonHalfPlane (c • ν) := by
  obtain ⟨C, -, hC⟩ := h.exists_nonneg
  refine ⟨c.toReal * C, fun a b hab ↦ ?_⟩
  rw [smul_apply, smul_eq_mul, mul_assoc, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hc]
  exact mul_le_mul_right (hC a b hab) c

/-- A bounded density that vanishes above some height gives a Carleson measure. -/
theorem isCarlesonHalfPlane_withDensity_of_le {w : ℂ → ℝ≥0∞} {M R : ℝ}
    (hM : ∀ᵐ z ∂volume.restrict upperHalfPlaneSet, w z ≤ ENNReal.ofReal M)
    (hR : ∀ᵐ z ∂volume.restrict upperHalfPlaneSet, R < z.im → w z = 0) :
    IsCarlesonHalfPlane ((volume.restrict upperHalfPlaneSet).withDensity w) := by
  refine ⟨max M 0 * max R 0, fun a b _ ↦ ?_⟩
  set B : Set ℂ := Ioo a b ×ℂ Ioo 0 (b - a)
  set T : Set ℂ := Ioo a b ×ℂ Ioc 0 (max R 0)
  have hT : MeasurableSet T :=
    (measurable_re measurableSet_Ioo).inter (measurable_im measurableSet_Ioc)
  have hB : MeasurableSet B :=
    (measurable_re measurableSet_Ioo).inter (measurable_im measurableSet_Ioo)
  have hle : ∀ᵐ z ∂volume.restrict upperHalfPlaneSet,
      B.indicator w z ≤ T.indicator (fun _ ↦ ENNReal.ofReal (max M 0)) z := by
    filter_upwards [hM, hR] with z hzM hzR
    by_cases hz : z ∈ B
    · rw [indicator_of_mem hz]
      by_cases hzR' : R < z.im
      · simp [hzR hzR']
      · have hzT : z ∈ T := ⟨hz.1, hz.2.1, (not_lt.1 hzR').trans (le_max_left _ _)⟩
        rw [indicator_of_mem hzT]
        exact hzM.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    · simp [indicator_of_notMem hz]
  have hvol : volume T = ENNReal.ofReal (b - a) * ENNReal.ofReal (max R 0) := by
    have h := volume_preserving_equiv_real_prod.measure_preimage
      (s := Ioo a b ×ˢ Ioc 0 (max R 0))
      (measurableSet_Ioo.prod measurableSet_Ioc).nullMeasurableSet
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioc,
      sub_zero] at h
    exact h
  calc (volume.restrict upperHalfPlaneSet).withDensity w B
      = ∫⁻ z in upperHalfPlaneSet, B.indicator w z := by
        rw [withDensity_apply _ hB, lintegral_indicator hB]
    _ ≤ ∫⁻ z in upperHalfPlaneSet, T.indicator (fun _ ↦ ENNReal.ofReal (max M 0)) z :=
        lintegral_mono_ae hle
    _ ≤ ∫⁻ z, T.indicator (fun _ ↦ ENNReal.ofReal (max M 0)) z := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (max M 0 * max R 0 * (b - a)) := by
        rw [lintegral_indicator_const hT, hvol,
          ENNReal.ofReal_mul (mul_nonneg (le_max_right _ _) (le_max_right _ _)),
          ENNReal.ofReal_mul (le_max_right _ _)]
        ring

/-- A Carleson measure is finite on the bounded subsets of the half-plane. -/
theorem IsCarlesonHalfPlane.measure_inter_ball_lt_top (h : IsCarlesonHalfPlane ν) (R : ℝ) :
    ν (upperHalfPlaneSet ∩ ball 0 R) < ∞ := by
  rcases le_or_gt R 0 with hR | hR
  · simp [ball_eq_empty.2 hR]
  obtain ⟨C, hC⟩ := h
  have hsub : upperHalfPlaneSet ∩ ball 0 R ⊆ Ioo (-R) R ×ℂ Ioo 0 (R - -R) := by
    rintro z ⟨hz, hzR⟩
    rw [mem_ball_zero_iff] at hzR
    have h1 := abs_lt.1 ((abs_re_le_norm z).trans_lt hzR)
    have h2 := abs_lt.1 ((abs_im_le_norm z).trans_lt hzR)
    exact ⟨⟨h1.1, h1.2⟩, hz, by linarith [h2.2]⟩
  exact ((measure_mono hsub).trans (hC (-R) R (by linarith))).trans_lt ENNReal.ofReal_lt_top

/-- **Poisson type bound.** For a Carleson measure `ν`, the integrals
`∫_{0 < Im w ≤ Im z} Im z / |w - z̄|² dν(w)` are bounded uniformly in `z`. -/
theorem IsCarlesonHalfPlane.exists_lintegral_le (h : IsCarlesonHalfPlane ν) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z : ℂ, 0 < z.im →
      ∫⁻ w in {w : ℂ | 0 < w.im ∧ w.im ≤ z.im}, ENNReal.ofReal (z.im / ‖w - conj z‖ ^ 2) ∂ν ≤
        ENNReal.ofReal K := by
  obtain ⟨C, hC0, hC⟩ := h.exists_nonneg
  have hH : MeasurableSet upperHalfPlaneSet := isOpen_upperHalfPlaneSet.measurableSet
  have hcar : AnalysisToolkit.IsCarlesonWith (range ofReal) 0 (ν.restrict upperHalfPlaneSet)
      (2 * C).toNNReal := by
    rintro _ ⟨x, rfl⟩ r hr -
    have hsub : ball (x : ℂ) r ∩ upperHalfPlaneSet ⊆
        Ioo (x - r) (x + r) ×ℂ Ioo 0 (x + r - (x - r)) := by
      rintro z ⟨hzr, hz⟩
      rw [mem_ball, dist_eq_norm] at hzr
      have h1 := abs_lt.1 ((abs_re_le_norm _).trans_lt hzr)
      have h2 := abs_lt.1 ((abs_im_le_norm _).trans_lt hzr)
      simp only [sub_re, ofReal_re, sub_im, ofReal_im, sub_zero] at h1 h2
      exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, hz, by linarith [h2.2]⟩
    rw [Measure.restrict_apply' hH]
    refine ((measure_mono hsub).trans (hC _ _ (by linarith))).trans_eq ?_
    change _ = ENNReal.ofReal (2 * C) * ENNReal.ofReal r
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  refine ⟨4 * C, by positivity, fun z hz ↦ ?_⟩
  have hpt : ∀ w ∈ upperHalfPlaneSet, ENNReal.ofReal (z.im / ‖w - conj z‖ ^ 2) ≤
      ENNReal.ofReal (z.im / (‖w - (z.re : ℂ)‖ ^ 2 + z.im ^ 2)) := by
    intro w hw
    have hw : 0 < w.im := hw
    refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left hz.le (by positivity) ?_)
    simp only [Complex.sq_norm, normSq_apply, sub_re, sub_im, conj_re, conj_im, ofReal_re,
      ofReal_im]
    nlinarith [mul_pos hw hz]
  calc ∫⁻ w in {w : ℂ | 0 < w.im ∧ w.im ≤ z.im}, ENNReal.ofReal (z.im / ‖w - conj z‖ ^ 2) ∂ν
      ≤ ∫⁻ w in upperHalfPlaneSet, ENNReal.ofReal (z.im / ‖w - conj z‖ ^ 2) ∂ν :=
        lintegral_mono_set fun w hw ↦ hw.1
    _ ≤ ∫⁻ w in upperHalfPlaneSet,
          ENNReal.ofReal (z.im / (‖w - (z.re : ℂ)‖ ^ 2 + z.im ^ 2)) ∂ν :=
        setLIntegral_mono' hH hpt
    _ ≤ 2 * ((2 * C).toNNReal : ℝ≥0∞) := hcar.lintegral_poisson_le_two_mul z.re hz
    _ = ENNReal.ofReal (4 * C) := by
        change 2 * ENNReal.ofReal (2 * C) = _
        rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring

end SepSing
