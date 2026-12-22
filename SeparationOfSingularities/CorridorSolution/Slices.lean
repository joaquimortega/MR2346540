/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import SeparationOfSingularities.CorridorSolution.Density
import all SeparationOfSingularities.CorridorSolution.Density
import SeparationOfSingularities.Basic

/-!
# Section 1.7: the slices of the corridor

The integral over the corridor is a mean of contour integrals over the graphs of `t g`,
`1 ≤ t ≤ 1 + μ`, and these differ from each other by a bounded amount (Cauchy's theorem).
-/

public noncomputable section

open Complex Set MeasureTheory Metric Filter Topology UpperHalfPlane AnalysisToolkit
open scoped ENNReal ComplexConjugate Real

namespace SepSing

variable {g : ℝ → ℝ} {ε : ℝ}

variable {S₁ S₂ : Set ℂ} {f : ℂ → ℂ} {μ b : ℝ} {χ₁ : ℂ → ℝ}

/-! ### The slices of the corridor -/

/-- The point `Z_t(ξ) = ξ + i t g(ξ)`. -/
private def liftPt (g : ℝ → ℝ) (t ξ : ℝ) : ℂ := (ξ : ℂ) + ((t * g ξ : ℝ) : ℂ) * I

/-- The integrand of `F_t(ζ)`. -/
private def sliceIntegrand (f : ℂ → ℂ) (g : ℝ → ℝ) (ζ : ℂ) (t ξ : ℝ) : ℂ :=
  f (liftPt g t ξ) * (1 + I * t * (deriv g ξ : ℝ)) / (ζ - liftPt g t ξ)

@[simp] private theorem liftPt_re (g : ℝ → ℝ) (t ξ : ℝ) : (liftPt g t ξ).re = ξ := by
  simp [liftPt]

@[simp] private theorem liftPt_im (g : ℝ → ℝ) (t ξ : ℝ) : (liftPt g t ξ).im = t * g ξ := by
  simp [liftPt]

private theorem liftPt_one (g : ℝ → ℝ) (ξ : ℝ) : liftPt g 1 ξ = graphPt g ξ := by
  simp [liftPt, graphPt]

/-- The distance from a high point to the slices. -/
private theorem dist_liftPt_ge (hg : IsCorridorProfile g ε) {μ L ξ t : ℝ} (hμ : 0 < μ)
    (hL : 0 ≤ L) {ζ : ℂ} (hζ : 0 < ζ.im) (hlip : |g ξ - g ζ.re| ≤ L * |ξ - ζ.re|)
    (hy : 4 * (1 + μ) * (1 + L) * g ζ.re ≤ ζ.im) (ht : t ≤ 1 + μ) :
    |ζ.re - ξ| + ζ.im ≤ (1 + 4 * (1 + μ) * (1 + L)) * ‖ζ - liftPt g t ξ‖ := by
  set M₁ := 4 * (1 + μ) * (1 + L) with hM₁
  have hM4 : 4 ≤ M₁ := by nlinarith [mul_nonneg hμ.le hL]
  have hM0 : 0 < M₁ := by linarith
  have hre : |ζ.re - ξ| ≤ ‖ζ - liftPt g t ξ‖ := by
    simpa using abs_re_le_norm (ζ - liftPt g t ξ)
  have him : ζ.im - t * g ξ ≤ ‖ζ - liftPt g t ξ‖ := by
    simpa using im_le_norm (ζ - liftPt g t ξ)
  rcases le_or_gt |ξ - ζ.re| (ζ.im / M₁) with h | h
  · have h1 : g ξ ≤ (1 + L) * (ζ.im / M₁) := by
      have h2 : g ζ.re ≤ ζ.im / M₁ := by
        rw [le_div_iff₀ hM0, mul_comm]
        exact hy
      have h3 := (le_abs_self _).trans (hlip.trans (mul_le_mul_of_nonneg_left h hL))
      linarith
    have h4 : t * g ξ ≤ ζ.im / 4 := by
      refine (mul_le_mul ht h1 (hg.nonneg _) (by linarith)).trans_eq ?_
      rw [hM₁]
      field_simp
    have h5 : |ζ.re - ξ| ≤ ζ.im / 4 := by
      rw [abs_sub_comm]
      exact h.trans (div_le_div_of_nonneg_left hζ.le (by norm_num) hM4)
    have h6 : 3 * ζ.im / 4 ≤ ‖ζ - liftPt g t ξ‖ := by linarith
    have h7 := mul_le_mul_of_nonneg_right hM4 (norm_nonneg (ζ - liftPt g t ξ))
    linarith only [h5, h6, h7, hζ.le, norm_nonneg (ζ - liftPt g t ξ)]
  · rw [abs_sub_comm, div_lt_iff₀ hM0] at h
    nlinarith [mul_le_mul_of_nonneg_left hre (show 0 ≤ 1 + M₁ by linarith)]

private theorem dist_conj_graphPt_ge (hg : IsCorridorProfile g ε) (ζ : ℂ) (ξ : ℝ) :
    (|ζ.re - ξ| + ζ.im) / 2 ≤ ‖ζ - conj (graphPt g ξ)‖ := by
  have hre : |ζ.re - ξ| ≤ ‖ζ - conj (graphPt g ξ)‖ := by
    simpa [graphPt] using abs_re_le_norm (ζ - conj (graphPt g ξ))
  have him : ζ.im + g ξ ≤ ‖ζ - conj (graphPt g ξ)‖ := by
    simpa [graphPt] using im_le_norm (ζ - conj (graphPt g ξ))
  have := hg.nonneg ξ
  linarith

private theorem im_add_le_norm_sub_conj (g : ℝ → ℝ) (ζ : ℂ) (ξ : ℝ) :
    ζ.im + g ξ ≤ ‖ζ - conj (graphPt g ξ)‖ := by
  simpa [graphPt] using im_le_norm (ζ - conj (graphPt g ξ))

/-! ### Three integrals -/

private theorem integral_comp_abs_sub_le {h : ℝ → ℝ} {b x : ℝ} (hb : 0 ≤ b) (hx : |x| ≤ b)
    (h0 : ∀ u, 0 ≤ u → 0 ≤ h u) (hi : IntervalIntegrable h volume 0 (2 * b)) :
    IntervalIntegrable (fun ξ ↦ h |ξ - x|) volume 0 b ∧
      ∫ ξ in (0 : ℝ)..b, h |ξ - x| ≤ 2 * ∫ u in (0 : ℝ)..(2 * b), h u := by
  have hx' := abs_le.1 hx
  have h1 : IntervalIntegrable (fun u ↦ h |u|) volume 0 (2 * b) := by
    refine hi.congr fun u hu ↦ ?_
    rw [uIoc_of_le (by linarith)] at hu
    rw [abs_of_pos hu.1]
  have h2 : IntervalIntegrable (fun u ↦ h |u|) volume (-(2 * b)) 0 := by
    have h3 := h1.comp_sub_left 0
    simp only [zero_sub, abs_neg, sub_zero] at h3
    exact h3.symm
  have h4 := h2.trans h1
  have h5 : IntervalIntegrable (fun ξ ↦ h |ξ - x|) volume (x - 2 * b) (x + 2 * b) := by
    have h6 := h4.comp_sub_right x
    rwa [neg_add_eq_sub, add_comm (2 * b)] at h6
  have hsub : uIcc 0 b ⊆ uIcc (x - 2 * b) (x + 2 * b) := by
    rw [uIcc_of_le hb, uIcc_of_le (by linarith)]
    exact Icc_subset_Icc (by linarith) (by linarith)
  refine ⟨h5.mono_set hsub, ?_⟩
  refine (intervalIntegral.integral_mono_interval (by linarith) hb (by linarith)
    (ae_of_all _ fun u ↦ h0 _ (abs_nonneg _)) h5).trans_eq ?_
  rw [intervalIntegral.integral_comp_sub_right (fun u ↦ h |u|) x,
    show x - 2 * b - x = -(2 * b) by ring, show x + 2 * b - x = 2 * b by ring,
    ← intervalIntegral.integral_add_adjacent_intervals h2 h1]
  have h7 : ∫ u in (-(2 * b))..0, h |u| = ∫ u in (0 : ℝ)..(2 * b), h |u| := by
    have h8 := intervalIntegral.integral_comp_neg (a := 0) (b := 2 * b) (fun u ↦ h |u|)
    simpa only [abs_neg, neg_zero] using h8.symm
  have h9 : ∫ u in (0 : ℝ)..(2 * b), h |u| = ∫ u in (0 : ℝ)..(2 * b), h u := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le (by linarith)] at hu
    simp only [abs_of_nonneg hu.1]
  rw [h7, h9]
  ring

private theorem integral_rpow_abs_sub_le {b x e : ℝ} (hb : 0 ≤ b) (hx : |x| ≤ b) (he : 0 < e) :
    IntervalIntegrable (fun ξ ↦ |ξ - x| ^ (e - 1)) volume 0 b ∧
      ∫ ξ in (0 : ℝ)..b, |ξ - x| ^ (e - 1) ≤ 2 * ((2 * b) ^ e / e) := by
  have h := integral_comp_abs_sub_le (h := fun u ↦ u ^ (e - 1)) hb hx
    (fun u hu ↦ Real.rpow_nonneg hu _) (intervalIntegral.intervalIntegrable_rpow' (by linarith))
  rwa [integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow he.ne', sub_zero] at h

private theorem integral_inv_abs_sub_le {b x y : ℝ} (hb : 0 ≤ b) (hx : |x| ≤ b) (hy : 0 < y) :
    IntervalIntegrable (fun ξ ↦ (|ξ - x| + y)⁻¹) volume 0 b ∧
      ∫ ξ in (0 : ℝ)..b, (|ξ - x| + y)⁻¹ ≤ 2 * Real.log (1 + 2 * b / y) := by
  have hi : IntervalIntegrable (fun u ↦ (u + y)⁻¹) volume 0 (2 * b) := by
    refine ContinuousOn.intervalIntegrable (ContinuousOn.inv₀ (by fun_prop) fun u hu ↦ ?_)
    rw [uIcc_of_le (by linarith)] at hu
    exact (add_pos_of_nonneg_of_pos hu.1 hy).ne'
  have h := integral_comp_abs_sub_le (h := fun u ↦ (u + y)⁻¹) hb hx
    (fun u hu ↦ by positivity) hi
  rwa [intervalIntegral.integral_comp_add_right (fun u ↦ u⁻¹) y, zero_add,
    integral_inv_of_pos hy (by positivity), add_div, div_self hy.ne', add_comm (2 * b / y)] at h

private theorem integral_inv_sq_abs_sub_le {b x y : ℝ} (hb : 0 ≤ b) (hx : |x| ≤ b) (hy : 0 < y) :
    IntervalIntegrable (fun ξ ↦ ((|ξ - x| + y) ^ 2)⁻¹) volume 0 b ∧
      ∫ ξ in (0 : ℝ)..b, ((|ξ - x| + y) ^ 2)⁻¹ ≤ 2 / y := by
  have h2b : 0 ≤ 2 * b := by linarith
  have hne : ∀ u ∈ uIcc 0 (2 * b), u + y ≠ 0 := fun u hu ↦ by
    rw [uIcc_of_le h2b] at hu
    exact (add_pos_of_nonneg_of_pos hu.1 hy).ne'
  have hi : IntervalIntegrable (fun u ↦ ((u + y) ^ 2)⁻¹) volume 0 (2 * b) :=
    ContinuousOn.intervalIntegrable (ContinuousOn.inv₀ (by fun_prop) fun u hu ↦
      pow_ne_zero 2 (hne u hu))
  have h := integral_comp_abs_sub_le (h := fun u ↦ ((u + y) ^ 2)⁻¹) hb hx
    (fun u _ ↦ by positivity) hi
  refine ⟨h.1, h.2.trans ?_⟩
  have h1 : ∫ u in (0 : ℝ)..(2 * b), ((u + y) ^ 2)⁻¹ = y⁻¹ - (2 * b + y)⁻¹ := by
    have h3 : ∀ u ∈ uIcc 0 (2 * b),
        HasDerivAt (fun u ↦ -(u + y)⁻¹) ((u + y) ^ 2)⁻¹ u := fun u hu ↦ by
      have h4 := (((hasDerivAt_id u).add_const y).inv (hne u hu)).neg
      simp only [id_eq, neg_div, neg_neg, one_div] at h4
      exact h4
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h3 hi, zero_add]
    ring
  rw [h1, div_eq_mul_inv]
  have : 0 ≤ (2 * b + y)⁻¹ := by positivity
  linarith

/-- `r^α log (1 + A/r) ≤ A^α/α`. -/
theorem rpow_mul_log_le {r A α : ℝ} (hr : 0 < r) (hA : 0 ≤ A) (hα : 0 < α)
    (hα1 : α ≤ 1) : r ^ α * Real.log (1 + A / r) ≤ A ^ α / α := by
  have hu : 0 ≤ A / r := div_nonneg hA hr.le
  have h1 : α * Real.log (1 + A / r) ≤ (A / r) ^ α := by
    rw [← Real.log_rpow (by linarith)]
    refine (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by linarith) _)).trans ?_
    have := Real.rpow_add_le_add_rpow zero_le_one hu hα.le hα1
    rw [Real.one_rpow] at this
    linarith
  rw [Real.div_rpow hA hr.le, le_div_iff₀ (Real.rpow_pos_of_pos hr _)] at h1
  rw [le_div_iff₀ hα]
  linarith

/-! ### The contour integral -/

private theorem graphPt_mem_diff (hg : IsCorridorProfile g ε) (h : CorridorData S₁ S₂ f g μ b χ₁)
    {t ξ : ℝ} (hξ : 0 < ξ) (ht : t ∈ Icc 1 (1 + μ)) :
    liftPt g t ξ ∈ upperHalfPlaneSet \ (S₁ ∪ S₂) := by
  have h0 := hg.pos ξ hξ
  refine ⟨?_, fun hc ↦ ?_⟩
  · change 0 < (liftPt g t ξ).im
    rw [liftPt_im]
    exact mul_pos (by linarith [ht.1]) h0
  rcases hc with hc | hc
  · have := h.below _ hc
    rw [liftPt_re, liftPt_im] at this
    exact this.not_ge (le_mul_of_one_le_left h0.le ht.1)
  · have := h.above _ hc
    rw [liftPt_re, liftPt_im] at this
    exact this.not_ge (mul_le_mul_of_nonneg_right ht.2 h0.le)

private theorem isOpen_upperHalfPlane_diff (h₁ : IsRelClosed S₁ upperHalfPlaneSet)
    (h₂ : IsRelClosed S₂ upperHalfPlaneSet) : IsOpen (upperHalfPlaneSet \ (S₁ ∪ S₂)) := by
  rw [← sdiff_inter_sdiff]
  exact (h₁.isOpen_diff isOpen_upperHalfPlaneSet).inter (h₂.isOpen_diff isOpen_upperHalfPlaneSet)

private theorem continuous_liftPt (hg : IsCorridorProfile g ε) :
    Continuous fun p : ℝ × ℝ ↦ liftPt g p.1 p.2 := by
  have := hg.contDiff.continuous
  unfold liftPt
  fun_prop

private theorem continuousOn_comp_liftPt (hg : IsCorridorProfile g ε)
    (h : CorridorData S₁ S₂ f g μ b χ₁) :
    ContinuousOn (fun p : ℝ × ℝ ↦ f (liftPt g p.1 p.2)) (Icc 1 (1 + μ) ×ˢ Ioi 0) :=
  h.differentiableOn.continuousOn.comp (continuous_liftPt hg).continuousOn fun _ hp ↦
    graphPt_mem_diff hg h hp.2 hp.1

private theorem continuousOn_comp_graphPt (hg : IsCorridorProfile g ε)
    (h : CorridorData S₁ S₂ f g μ b χ₁) : ContinuousOn (fun ξ ↦ f (graphPt g ξ)) (Ioi 0) := by
  have h1 := (continuousOn_comp_liftPt hg h).comp (f := fun ξ : ℝ ↦ ((1 : ℝ), ξ))
    (s := Ioi 0) (by fun_prop) fun ξ hξ ↦ ⟨⟨le_rfl, by linarith [h.mu_pos]⟩, hξ⟩
  simpa only [Function.comp_def, liftPt_one] using h1

private theorem norm_comp_graphPt_le (hg : IsCorridorProfile g ε) {M : ℝ}
    (hf : ∀ z ∈ upperHalfPlaneSet, ‖f z‖ ≤ M) {ξ : ℝ} (hξ : 0 < ξ) : ‖f (graphPt g ξ)‖ ≤ M :=
  hf _ (show 0 < (graphPt g ξ).im by simpa [graphPt] using hg.pos ξ hξ)

private theorem norm_reflected_numerator_le (hg : IsCorridorProfile g ε) {M L ξ : ℝ}
    (hf : ∀ z ∈ upperHalfPlaneSet, ‖f z‖ ≤ M) (hξ : 0 < ξ) (hL : |deriv g ξ| ≤ L) :
    ‖f (graphPt g ξ) * (1 - ((deriv g ξ : ℝ) : ℂ) * I)‖ ≤ M * (1 + L) := by
  have h1 := norm_comp_graphPt_le hg hf hξ
  rw [norm_mul]
  refine mul_le_mul h1 ((norm_sub_le _ _).trans ?_) (norm_nonneg _) ((norm_nonneg _).trans h1)
  rw [norm_one, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs]
  linarith

private theorem intervalIntegrable_reflected (hg : IsCorridorProfile g ε)
    (h : CorridorData S₁ S₂ f g μ b χ₁) {ζ : ℂ} (hζ : 0 < ζ.im) :
    IntervalIntegrable (fun ξ ↦ f (graphPt g ξ) * (1 - ((deriv g ξ : ℝ) : ℂ) * I) /
      (ζ - conj (graphPt g ξ))) volume 0 b := by
  obtain ⟨M, hM⟩ := h.exists_bound
  obtain ⟨L, -, hL, -⟩ := hg.exists_lipschitz b
  have hb := h.b_pos
  have hcg := hg.contDiff.continuous
  have hcd := hg.continuous_deriv
  have hne : ∀ ξ, ζ - conj (graphPt g ξ) ≠ 0 := fun ξ hc ↦ by
    have h1 := im_add_le_norm_sub_conj g ζ ξ
    rw [hc, norm_zero] at h1
    linarith [hg.nonneg ξ]
  have hcont : ContinuousOn (fun ξ ↦ f (graphPt g ξ) * (1 - ((deriv g ξ : ℝ) : ℂ) * I) /
      (ζ - conj (graphPt g ξ))) (Ioc 0 b) := by
    refine ContinuousOn.div (((continuousOn_comp_graphPt hg h).mono Ioc_subset_Ioi_self).mul
      (by fun_prop)) (Continuous.continuousOn ?_) fun ξ _ ↦ hne ξ
    unfold graphPt
    fun_prop
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le]
  refine IntegrableOn.of_bound measure_Ioc_lt_top
    (hcont.aestronglyMeasurable measurableSet_Ioc) (M * (1 + L) / ζ.im)
    ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun ξ hξ ↦ ?_))
  have h1 := norm_reflected_numerator_le hg hM hξ.1 (hL ξ ⟨by linarith [hξ.1], hξ.2⟩)
  rw [norm_div]
  exact div_le_div₀ ((norm_nonneg _).trans h1) h1 hζ
    (le_trans (le_add_of_nonneg_right (hg.nonneg ξ)) (im_add_le_norm_sub_conj g ζ ξ))

/-! ### The integral over the corridor as a mean of contour integrals -/

private theorem continuousOn_sliceIntegrand (hg : IsCorridorProfile g ε)
    (h : CorridorData S₁ S₂ f g μ b χ₁) {ζ : ℂ} {s : Set (ℝ × ℝ)}
    (hs : s ⊆ Icc 1 (1 + μ) ×ˢ Ioi 0) (hne : ∀ p ∈ s, ζ - liftPt g p.1 p.2 ≠ 0) :
    ContinuousOn (fun p : ℝ × ℝ ↦ sliceIntegrand f g ζ p.1 p.2) s := by
  have hcd := hg.continuous_deriv
  have hZ := continuous_liftPt hg
  unfold sliceIntegrand
  exact (((continuousOn_comp_liftPt hg h).mono hs).mul
    (Continuous.continuousOn (by fun_prop))).div
    (Continuous.continuousOn (by fun_prop)) hne

private theorem norm_sliceIntegrand_le (hg : IsCorridorProfile g ε)
    (h : CorridorData S₁ S₂ f g μ b χ₁) {M L d t ξ : ℝ}
    (hf : ∀ z ∈ upperHalfPlaneSet, ‖f z‖ ≤ M) (hξ : 0 < ξ) (hL : |deriv g ξ| ≤ L)
    (ht : t ∈ Icc 1 (1 + μ)) {ζ : ℂ} (hd : 0 < d) (hdist : d ≤ ‖ζ - liftPt g t ξ‖) :
    ‖sliceIntegrand f g ζ t ξ‖ ≤ M * (1 + (1 + μ) * L) / d := by
  have h1 := hf _ (graphPt_mem_diff hg h hξ ht).1
  have ht0 : 0 ≤ t := by linarith [ht.1]
  have h2 : ‖1 + I * t * (deriv g ξ : ℝ)‖ ≤ 1 + (1 + μ) * L := by
    refine (norm_add_le _ _).trans (add_le_add norm_one.le ?_)
    rw [norm_mul, norm_mul, norm_I, one_mul, norm_real, norm_real, Real.norm_of_nonneg ht0,
      Real.norm_eq_abs]
    exact mul_le_mul ht.2 hL (abs_nonneg _) (by linarith [h.mu_pos])
  have h3 : ‖f (liftPt g t ξ) * (1 + I * t * (deriv g ξ : ℝ))‖ ≤ M * (1 + (1 + μ) * L) := by
    rw [norm_mul]
    exact mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
  rw [sliceIntegrand, norm_div]
  exact div_le_div₀ ((norm_nonneg _).trans h3) h3 hd hdist

private theorem integrable_slice_prod (hg : IsCorridorProfile g ε)
    (h : CorridorData S₁ S₂ f g μ b χ₁) {ζ : ℂ} {d : ℝ} (hd : 0 < d)
    (hdist : ∀ t ∈ Icc 1 (1 + μ), ∀ ξ ∈ Ioo 0 b, d ≤ ‖ζ - liftPt g t ξ‖) :
    Integrable (fun p : ℝ × ℝ ↦ sliceIntegrand f g ζ p.2 p.1)
      ((volume.restrict (Ioo 0 b)).prod (volume.restrict (Ioc 1 (1 + μ)))) := by
  obtain ⟨M, hM⟩ := h.exists_bound
  obtain ⟨L, -, hL, -⟩ := hg.exists_lipschitz b
  have hb := h.b_pos
  have hsw : ContinuousOn (fun p : ℝ × ℝ ↦ sliceIntegrand f g ζ p.2 p.1)
      (Ioo 0 b ×ˢ Ioc 1 (1 + μ)) := by
    have h1 := continuousOn_sliceIntegrand hg h (ζ := ζ)
      (s := Icc 1 (1 + μ) ×ˢ Ioo 0 b) (prod_mono le_rfl Ioo_subset_Ioi_self) fun p hp hc ↦ by
        have := hdist p.1 hp.1 p.2 hp.2
        rw [hc, norm_zero] at this
        linarith
    exact h1.comp (f := Prod.swap) continuous_swap.continuousOn fun p hp ↦
      ⟨Ioc_subset_Icc_self hp.2, hp.1⟩
  rw [Measure.prod_restrict]
  refine IntegrableOn.of_bound ?_ (hsw.aestronglyMeasurable
    (measurableSet_Ioo.prod measurableSet_Ioc)) (M * (1 + (1 + μ) * L) / d)
    ((ae_restrict_iff' (measurableSet_Ioo.prod measurableSet_Ioc)).2 (ae_of_all _ fun p hp ↦ ?_))
  · rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_Ioo_lt_top measure_Ioc_lt_top
  · exact norm_sliceIntegrand_le hg h hM hp.1.1
      (hL _ ⟨by linarith [hp.1.1], hp.1.2.le⟩) (Ioc_subset_Icc_self hp.2) hd
      (hdist _ (Ioc_subset_Icc_self hp.2) _ hp.1)

/-- The integral over the slice `re z = ξ` of the corridor, after the substitution `η = t g(ξ)`. -/
private theorem integral_fibre (hg : IsCorridorProfile g ε) (hμ : 0 < μ) (ζ : ℂ) {ξ : ℝ}
    (hξ : ξ ∈ Ioo 0 b) :
    ∫ η : ℝ, (ζ - ⟨ξ, η⟩)⁻¹ * mainDensity f g μ b ⟨ξ, η⟩ =
      I / (2 * μ) * ∫ t in Ioc 1 (1 + μ), sliceIntegrand f g ζ t ξ := by
  have h0 := hg.pos ξ hξ.1
  set ψ : ℝ → ℂ := fun η ↦ (ζ - ⟨ξ, η⟩)⁻¹ * (f ⟨ξ, η⟩ * dbarCorridor g μ ⟨ξ, η⟩) with hψ
  have h1 : (fun η : ℝ ↦ (ζ - ⟨ξ, η⟩)⁻¹ * mainDensity f g μ b ⟨ξ, η⟩) =
      (Ioo (g ξ) ((1 + μ) * g ξ)).indicator ψ := by
    funext η
    have : (⟨ξ, η⟩ : ℂ) ∈ corridorSet g μ b ↔ η ∈ Ioo (g ξ) ((1 + μ) * g ξ) :=
      ⟨fun hc ↦ hc.2, fun hc ↦ ⟨hξ, hc⟩⟩
    by_cases hη : η ∈ Ioo (g ξ) ((1 + μ) * g ξ)
    · rw [indicator_of_mem hη, mainDensity, indicator_of_mem (this.2 hη)]
    · rw [indicator_of_notMem hη, mainDensity, indicator_of_notMem (mt this.1 hη), mul_zero]
  have hle : g ξ ≤ (1 + μ) * g ξ := le_mul_of_one_le_left h0.le (by linarith)
  have h2 := intervalIntegral.integral_comp_mul_right (a := 1) (b := 1 + μ) ψ h0.ne'
  rw [one_mul] at h2
  have h3 : ∫ η in (g ξ)..((1 + μ) * g ξ), ψ η =
      ∫ t in (1 : ℝ)..(1 + μ), (g ξ : ℂ) * ψ (t * g ξ) := by
    rw [intervalIntegral.integral_const_mul, h2, Complex.real_smul, ofReal_inv,
      mul_inv_cancel_left₀ (ofReal_ne_zero.2 h0.ne')]
  rw [h1, integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hle, h3,
    intervalIntegral.integral_of_le (by linarith), ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  have h4 : (⟨ξ, t * g ξ⟩ : ℂ) = liftPt g t ξ := by apply Complex.ext <;> simp
  have hg0 : (g ξ : ℂ) ≠ 0 := ofReal_ne_zero.2 h0.ne'
  have hμ0 : (μ : ℂ) ≠ 0 := ofReal_ne_zero.2 hμ.ne'
  simp only [hψ, h4, sliceIntegrand, dbarCorridor, mul_div_cancel_right₀ t h0.ne']
  field_simp

/-- `V = (i / 2πμ) ∫ F_t dt`. -/
private theorem cauchyTransform_mainDensity_eq (hg : IsCorridorProfile g ε)
    (h : CorridorData S₁ S₂ f g μ b χ₁) {ζ : ℂ} (hζ : 0 < ζ.im) {d : ℝ} (hd : 0 < d)
    (hdist : ∀ t ∈ Icc 1 (1 + μ), ∀ ξ ∈ Ioo 0 b, d ≤ ‖ζ - liftPt g t ξ‖) :
    TauCeti.cauchyTransform (mainDensity f g μ b) ζ =
        (π : ℂ)⁻¹ * (I / (2 * μ) *
          ∫ t in (1 : ℝ)..(1 + μ), ∫ ξ in (0 : ℝ)..b, sliceIntegrand f g ζ t ξ) ∧
      IntervalIntegrable (fun t ↦ ∫ ξ in (0 : ℝ)..b, sliceIntegrand f g ζ t ξ)
        volume 1 (1 + μ) := by
  have hμ := h.mu_pos
  have hb := h.b_pos
  obtain ⟨M, hM⟩ := h.exists_bound
  have hM0 : 0 ≤ M := nonneg_of_norm_le hM
  obtain ⟨L, hL0, hL, -⟩ := hg.exists_lipschitz b
  have hLb : ∀ t ∈ Icc 0 b, |deriv g t| ≤ L := fun t ht ↦ hL t ⟨by linarith [ht.1], ht.2⟩
  have hprod := integrable_slice_prod hg h hd hdist
  have hF : ∀ t, ∫ ξ in (0 : ℝ)..b, sliceIntegrand f g ζ t ξ =
      ∫ ξ in Ioo 0 b, sliceIntegrand f g ζ t ξ := fun t ↦ by
    rw [intervalIntegral.integral_of_le hb.le, integral_Ioc_eq_integral_Ioo]
  simp_rw [hF]
  refine ⟨?_, ?_⟩
  swap
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    exact hprod.integral_prod_right
  set Φ : ℂ → ℂ := fun z ↦ (ζ - z)⁻¹ * mainDensity f g μ b z with hΦ
  have hΦi : Integrable Φ :=
    integrable_sub_inv_mul_mainDensity hg hμ hb.le hLb hL0 h.aestronglyMeasurable hM hM0 hζ
  have hmp := Complex.volume_preserving_equiv_real_prod.symm
  have hΦp : Integrable fun p : ℝ × ℝ ↦ Φ ⟨p.1, p.2⟩ :=
    (hmp.integrable_comp_emb
      Complex.measurableEquivRealProd.symm.measurableEmbedding).2 hΦi
  have h1 : ∫ z, Φ z = ∫ ξ : ℝ, ∫ η : ℝ, Φ ⟨ξ, η⟩ := by
    rw [← hmp.integral_comp' Φ]
    exact integral_prod _ hΦp
  have h2 : (fun ξ : ℝ ↦ ∫ η : ℝ, Φ ⟨ξ, η⟩) = (Ioo 0 b).indicator fun ξ ↦
      I / (2 * μ) * ∫ t in Ioc 1 (1 + μ), sliceIntegrand f g ζ t ξ := by
    funext ξ
    by_cases hξ : ξ ∈ Ioo 0 b
    · rw [indicator_of_mem hξ]
      exact integral_fibre hg hμ ζ hξ
    · rw [indicator_of_notMem hξ]
      have h0 : ∀ η : ℝ, Φ ⟨ξ, η⟩ = 0 := fun η ↦ by
        have : (⟨ξ, η⟩ : ℂ) ∉ corridorSet g μ b := fun hc ↦ hξ hc.1
        simp only [hΦ, mainDensity, indicator_of_notMem this, mul_zero]
      simp only [h0, integral_zero]
  rw [TauCeti.cauchyTransform_apply]
  simp only [smul_eq_mul]
  change (π : ℂ)⁻¹ * ∫ z, Φ z = _
  rw [h1, h2, integral_indicator measurableSet_Ioo, integral_const_mul,
    integral_integral_swap hprod, intervalIntegral.integral_of_le (by linarith)]

/-! ### High points: the homotopy and the difference of the kernels -/

/-- The slices are integrable up to `ξ = 0` at a point away from the corridor. -/
private theorem norm_and_intervalIntegrable_slice (hg : IsCorridorProfile g ε)
    (h : CorridorData S₁ S₂ f g μ b χ₁) {M L c t : ℝ}
    (hf : ∀ z ∈ upperHalfPlaneSet, ‖f z‖ ≤ M) (hL : ∀ ξ ∈ Icc 0 b, |deriv g ξ| ≤ L)
    (ht : t ∈ Icc 1 (1 + μ)) {ζ : ℂ} (hζ : 0 < ζ.im) (hc : 0 < c)
    (hdist : ∀ ξ ∈ Icc 0 b, |ζ.re - ξ| + ζ.im ≤ c * ‖ζ - liftPt g t ξ‖) :
    (∀ ξ ∈ Ioc 0 b, ‖sliceIntegrand f g ζ t ξ‖ ≤ M * (1 + (1 + μ) * L) / (ζ.im / c)) ∧
      IntervalIntegrable (sliceIntegrand f g ζ t) volume 0 b := by
  have hb := h.b_pos
  have hle : ∀ ξ ∈ Ioc 0 b, ζ.im / c ≤ ‖ζ - liftPt g t ξ‖ := fun ξ hξ ↦ by
    rw [div_le_iff₀' hc]
    exact le_trans (le_add_of_nonneg_left (abs_nonneg _)) (hdist ξ (Ioc_subset_Icc_self hξ))
  have hbound : ∀ ξ ∈ Ioc 0 b,
      ‖sliceIntegrand f g ζ t ξ‖ ≤ M * (1 + (1 + μ) * L) / (ζ.im / c) := fun ξ hξ ↦
    norm_sliceIntegrand_le hg h hf hξ.1 (hL ξ (Ioc_subset_Icc_self hξ)) ht (div_pos hζ hc)
      (hle ξ hξ)
  have hcont : ContinuousOn (sliceIntegrand f g ζ t) (Ioc 0 b) := by
    have h1 := continuousOn_sliceIntegrand hg h (ζ := ζ) (s := {t} ×ˢ Ioc 0 b)
      (prod_mono (singleton_subset_iff.2 ht) Ioc_subset_Ioi_self) fun p hp hc' ↦ by
        rw [mem_singleton_iff.1 hp.1] at hc'
        have := hle p.2 hp.2
        rw [hc', norm_zero] at this
        exact (div_pos hζ hc).not_ge this
    exact h1.comp (f := fun ξ : ℝ ↦ (t, ξ)) (by fun_prop) fun ξ hξ ↦ ⟨rfl, hξ⟩
  refine ⟨hbound, ?_⟩
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le]
  exact IntegrableOn.of_bound measure_Ioc_lt_top (hcont.aestronglyMeasurable measurableSet_Ioc)
    _ ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ hbound))

/-- The common value of `∂_t (G(Z_t) Z_t')` and `∂_ξ (G(Z_t) i g)`. -/
private def sliceDeriv (G : ℂ → ℂ) (g : ℝ → ℝ) (s ξ : ℝ) : ℂ :=
  deriv G (liftPt g s ξ) * ((g ξ : ℝ) * I) * (1 + I * s * (deriv g ξ : ℝ)) +
    G (liftPt g s ξ) * (I * (deriv g ξ : ℝ))

private theorem hasDerivAt_slice_param {G : ℂ → ℂ} {s ξ : ℝ}
    (hG : DifferentiableAt ℂ G (liftPt g s ξ)) :
    HasDerivAt (fun s : ℝ ↦ G (liftPt g s ξ) * (1 + I * s * (deriv g ξ : ℝ)))
      (sliceDeriv G g s ξ) s := by
  have h1 : HasDerivAt (fun s : ℝ ↦ liftPt g s ξ) ((g ξ : ℝ) * I) s := by
    have := (((hasDerivAt_id s).mul_const (g ξ)).ofReal_comp.mul_const I).const_add (ξ : ℂ)
    rw [one_mul] at this
    exact this
  have h2 : HasDerivAt (fun s : ℝ ↦ 1 + I * s * (deriv g ξ : ℝ)) (I * (deriv g ξ : ℝ)) s := by
    have := (((hasDerivAt_id s).ofReal_comp.const_mul I).mul_const
      ((deriv g ξ : ℝ) : ℂ)).const_add 1
    rw [ofReal_one, mul_one] at this
    exact this
  exact (hG.hasDerivAt.comp s h1).mul h2

private theorem hasDerivAt_slice_point (hg : IsCorridorProfile g ε) {G : ℂ → ℂ} {s ξ : ℝ}
    (hG : DifferentiableAt ℂ G (liftPt g s ξ)) :
    HasDerivAt (fun ξ : ℝ ↦ G (liftPt g s ξ) * (I * (g ξ : ℝ))) (sliceDeriv G g s ξ) ξ := by
  have h0 : HasDerivAt (fun ξ : ℝ ↦ ((g ξ : ℝ) : ℂ)) ((deriv g ξ : ℝ) : ℂ) ξ :=
    (hg.hasDerivAt ξ).ofReal_comp
  have h1 : HasDerivAt (fun ξ : ℝ ↦ liftPt g s ξ) (1 + I * s * (deriv g ξ : ℝ)) ξ := by
    have := (hasDerivAt_id ξ).ofReal_comp.add
      (((hg.hasDerivAt ξ).const_mul s).ofReal_comp.mul_const I)
    have he : ((1 : ℝ) : ℂ) + ((s * deriv g ξ : ℝ) : ℂ) * I =
        1 + I * s * (deriv g ξ : ℝ) := by push_cast; ring
    rw [he] at this
    exact this
  have h2 := (hG.hasDerivAt.comp ξ h1).mul (h0.const_mul I)
  have he : sliceDeriv G g s ξ = deriv G (liftPt g s ξ) * (1 + I * s * (deriv g ξ : ℝ)) *
      (I * (g ξ : ℝ)) + G (liftPt g s ξ) * (I * (deriv g ξ : ℝ)) := by
    simp only [sliceDeriv]
    ring
  rw [he]
  exact h2

/-- **Cauchy's theorem** between the slices `1` and `t`, over `[δ, b]`. -/
private theorem integral_slice_sub_slice (hg : IsCorridorProfile g ε) {μ b δ t : ℝ} {G : ℂ → ℂ}
    {U : Set ℂ} (hU : IsOpen U) (hG : DifferentiableOn ℂ G U) (hδ : δ ∈ Ioc 0 b)
    (ht : t ∈ Icc 1 (1 + μ))
    (hmem : ∀ s ∈ Icc 1 (1 + μ), ∀ ξ ∈ Ioc 0 b, liftPt g s ξ ∈ U) :
    ∫ ξ in δ..b, (G (liftPt g t ξ) * (1 + I * t * (deriv g ξ : ℝ)) -
        G (liftPt g 1 ξ) * (1 + I * (1 : ℝ) * (deriv g ξ : ℝ))) =
      ∫ s in (1 : ℝ)..t, (G (liftPt g s b) * (I * (g b : ℝ)) -
        G (liftPt g s δ) * (I * (g δ : ℝ))) := by
  have hcg := hg.contDiff.continuous
  have hcd := hg.continuous_deriv
  have hIcc : uIcc 1 t ⊆ Icc 1 (1 + μ) := by
    rw [uIcc_of_le ht.1]
    exact Icc_subset_Icc_right ht.2
  have hsub : uIcc δ b ⊆ Ioc 0 b := by
    rw [uIcc_of_le hδ.2]
    exact fun ξ hξ ↦ ⟨hδ.1.trans_le hξ.1, hξ.2⟩
  have hG'c : ContinuousOn (deriv G) U := (hG.deriv hU).continuousOn
  set D : ℝ → ℝ → ℂ := sliceDeriv G g with hD
  have hGat : ∀ s ∈ Icc 1 (1 + μ), ∀ ξ ∈ Ioc 0 b, DifferentiableAt ℂ G (liftPt g s ξ) :=
    fun s hs ξ hξ ↦ (hG _ (hmem s hs ξ hξ)).differentiableAt (hU.mem_nhds (hmem s hs ξ hξ))
  have hDc : ContinuousOn (fun p : ℝ × ℝ ↦ D p.1 p.2) (Icc 1 (1 + μ) ×ˢ Ioc 0 b) := by
    simp only [hD, sliceDeriv]
    have hZ := continuous_liftPt hg
    have hm : MapsTo (fun p : ℝ × ℝ ↦ liftPt g p.1 p.2) (Icc 1 (1 + μ) ×ˢ Ioc 0 b) U :=
      fun p hp ↦ hmem p.1 hp.1 p.2 hp.2
    have h1 := hG'c.comp hZ.continuousOn hm
    have h2 := hG.continuousOn.comp hZ.continuousOn hm
    exact ((h1.mul (Continuous.continuousOn (by fun_prop))).mul
      (Continuous.continuousOn (by fun_prop))).add (h2.mul (Continuous.continuousOn (by fun_prop)))
  have hDi : IntegrableOn (fun p : ℝ × ℝ ↦ D p.2 p.1) (uIcc δ b ×ˢ uIcc 1 t) :=
    (hDc.comp (f := Prod.swap) (s := uIcc δ b ×ˢ uIcc 1 t) continuous_swap.continuousOn
      fun _ hp ↦ ⟨hIcc hp.2, hsub hp.1⟩).integrableOn_compact
        (isCompact_uIcc.prod isCompact_uIcc)
  have h1 : ∫ ξ in δ..b, (G (liftPt g t ξ) * (1 + I * t * (deriv g ξ : ℝ)) -
      G (liftPt g 1 ξ) * (1 + I * (1 : ℝ) * (deriv g ξ : ℝ))) =
      ∫ ξ in δ..b, ∫ s in (1 : ℝ)..t, D s ξ := by
    refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
    refine (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s : ℝ ↦ G (liftPt g s ξ) * (1 + I * s * (deriv g ξ : ℝ)))
      (fun s hs ↦ hasDerivAt_slice_param (hGat s (hIcc hs) ξ (hsub hξ)))
      (ContinuousOn.intervalIntegrable ?_)).symm
    exact hDc.comp (f := fun s : ℝ ↦ (s, ξ)) (by fun_prop) fun s hs ↦ ⟨hIcc hs, hsub hξ⟩
  have h2 : ∫ ξ in δ..b, ∫ s in (1 : ℝ)..t, D s ξ = ∫ s in (1 : ℝ)..t, ∫ ξ in δ..b, D s ξ := by
    simp_rw [intervalIntegral.integral_of_le ht.1]
    refine MeasureTheory.intervalIntegral_integral_swap ?_
    rw [Measure.prod_restrict]
    refine hDi.mono_set (prod_mono uIoc_subset_uIcc ?_)
    rw [uIcc_of_le ht.1]
    exact Ioc_subset_Icc_self
  rw [h1, h2]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun ξ hξ ↦ hasDerivAt_slice_point hg (hGat s (hIcc hs) ξ (hsub hξ)))
    (ContinuousOn.intervalIntegrable ?_)
  exact hDc.comp (f := fun ξ : ℝ ↦ (s, ξ)) (by fun_prop) fun ξ hξ ↦ ⟨hIcc hs, hsub hξ⟩

/-- A bound of `∫_δ^b`, continuous in `δ`, is a bound of `∫_0^b` for a bounded function. -/
private theorem norm_integral_le_of_forall_Ioc {Δ : ℝ → ℂ} {b A : ℝ} (hb : 0 < b)
    (hΔ : IntervalIntegrable Δ volume 0 b) (hA : ∀ ξ ∈ Ioc 0 b, ‖Δ ξ‖ ≤ A) {φ : ℝ → ℝ}
    (hφ : Continuous φ) (h : ∀ δ ∈ Ioc 0 b, ‖∫ ξ in δ..b, Δ ξ‖ ≤ φ δ) :
    ‖∫ ξ in (0 : ℝ)..b, Δ ξ‖ ≤ φ 0 := by
  have key : ∀ δ ∈ Ioc 0 b, ‖∫ ξ in (0 : ℝ)..b, Δ ξ‖ ≤ φ δ + A * δ := by
    intro δ hδ
    have h0δ : uIcc 0 δ ⊆ uIcc 0 b := by
      rw [uIcc_of_le hδ.1.le, uIcc_of_le hb.le]
      exact Icc_subset_Icc_right hδ.2
    have hδb : uIcc δ b ⊆ uIcc 0 b := by
      rw [uIcc_of_le hδ.2, uIcc_of_le hb.le]
      exact Icc_subset_Icc_left hδ.1.le
    have hsmall : ‖∫ ξ in (0 : ℝ)..δ, Δ ξ‖ ≤ A * δ := by
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := δ) (f := Δ)
        (C := A) fun ξ hξ ↦ by
          rw [uIoc_of_le hδ.1.le] at hξ
          exact hA ξ ⟨hξ.1, hξ.2.trans hδ.2⟩
      rwa [sub_zero, abs_of_pos hδ.1] at this
    rw [← intervalIntegral.integral_add_adjacent_intervals (hΔ.mono_set h0δ) (hΔ.mono_set hδb)]
    refine (norm_add_le _ _).trans ?_
    linarith [h δ hδ]
  have hlim : Tendsto (fun δ ↦ φ δ + A * δ) (𝓝[>] 0) (𝓝 (φ 0)) := by
    have h1 : Continuous fun δ ↦ φ δ + A * δ := by fun_prop
    have h2 := h1.tendsto 0
    simp only [mul_zero, add_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioc_mem_nhdsGT hb] with δ hδ using key δ hδ

/-- **B1.** The contour integrals over the slices differ from each other by a bounded amount. -/
private theorem norm_slice_sub_slice_le (hg : IsCorridorProfile g ε)
    (h : CorridorData S₁ S₂ f g μ b χ₁) {M L t c : ℝ}
    (hf : ∀ z ∈ upperHalfPlaneSet, ‖f z‖ ≤ M)
    (hL : ∀ ξ ∈ Icc 0 b, |deriv g ξ| ≤ L) (ht : t ∈ Icc 1 (1 + μ)) {ζ : ℂ} (hζ : 0 < ζ.im)
    (hxb : b / 4 ≤ |ζ.re - b|) (hc : 0 < c)
    (hdist : ∀ s ∈ Icc 1 (1 + μ), ∀ ξ ∈ Icc 0 b,
      |ζ.re - ξ| + ζ.im ≤ c * ‖ζ - liftPt g s ξ‖) :
    ‖(∫ ξ in (0 : ℝ)..b, sliceIntegrand f g ζ t ξ) -
        ∫ ξ in (0 : ℝ)..b, sliceIntegrand f g ζ 1 ξ‖ ≤ μ * (M * g b * c * (4 / b)) := by
  have hμ := h.mu_pos
  have hb := h.b_pos
  have hM0 : 0 ≤ M := nonneg_of_norm_le hf
  have h1mem : (1 : ℝ) ∈ Icc 1 (1 + μ) := ⟨le_rfl, by linarith⟩
  -- the holomorphic function `G = f / (ζ - ·)`
  set U : Set ℂ := (upperHalfPlaneSet \ (S₁ ∪ S₂)) ∩ {ζ}ᶜ
  have hUo : IsOpen U := (isOpen_upperHalfPlane_diff h.relClosed₁ h.relClosed₂).inter
    isOpen_compl_singleton
  set G : ℂ → ℂ := fun z ↦ f z / (ζ - z) with hG
  have hGd : DifferentiableOn ℂ G U :=
    (h.differentiableOn.mono inter_subset_left).div
      ((differentiableOn_const ζ).sub differentiableOn_id) fun z hz ↦
        sub_ne_zero.2 (Ne.symm hz.2)
  have hmem : ∀ s ∈ Icc 1 (1 + μ), ∀ ξ ∈ Ioc 0 b, liftPt g s ξ ∈ U := fun s hs ξ hξ ↦
    ⟨graphPt_mem_diff hg h hξ.1 hs, fun hc' ↦ by
      have h1 := hdist s hs ξ (Ioc_subset_Icc_self hξ)
      rw [mem_singleton_iff.1 hc', sub_self, norm_zero, mul_zero] at h1
      exact (add_pos_of_nonneg_of_pos (abs_nonneg _) hζ).not_ge h1⟩
  have hslice : ∀ s ξ, sliceIntegrand f g ζ s ξ =
      G (liftPt g s ξ) * (1 + I * s * (deriv g ξ : ℝ)) := fun s ξ ↦ by
    simp only [sliceIntegrand, hG, div_mul_eq_mul_div]
  have hI := fun s hs ↦ norm_and_intervalIntegrable_slice hg h hf hL (t := s) hs hζ hc
    (hdist s hs)
  rw [← intervalIntegral.integral_sub (hI t ht).2 (hI 1 h1mem).2]
  set A := M * (1 + (1 + μ) * L) / (ζ.im / c)
  set φ : ℝ → ℝ := fun δ ↦ μ * (M * g b * c * (4 / b)) + μ * (M * g δ * c / ζ.im) with hφ
  have hφc : Continuous φ := by
    have := hg.contDiff.continuous
    fun_prop
  have hφ0 : φ 0 = μ * (M * g b * c * (4 / b)) := by
    simp only [hφ, hg.eq_zero 0 le_rfl, mul_zero, zero_mul, zero_div, add_zero]
  rw [← hφ0]
  refine norm_integral_le_of_forall_Ioc hb ((hI t ht).2.sub (hI 1 h1mem).2) (A := A + A)
    (fun ξ hξ ↦ (norm_sub_le _ _).trans (add_le_add ((hI t ht).1 ξ hξ) ((hI 1 h1mem).1 ξ hξ)))
    hφc fun δ hδ ↦ ?_
  simp_rw [hslice]
  rw [integral_slice_sub_slice hg hUo hGd hδ ht hmem]
  have hKle : ∀ s ∈ Icc 1 (1 + μ), ∀ ξ ∈ Ioc 0 b, ∀ d, 0 < d → d ≤ |ζ.re - ξ| + ζ.im →
      ‖G (liftPt g s ξ) * (I * (g ξ : ℝ))‖ ≤ M * g ξ * c / d := by
    intro s hs ξ hξ d hd hdle
    have h1 := hf _ (graphPt_mem_diff hg h hξ.1 hs).1
    have h2 : d / c ≤ ‖ζ - liftPt g s ξ‖ := by
      rw [div_le_iff₀' hc]
      exact hdle.trans (hdist s hs ξ (Ioc_subset_Icc_self hξ))
    have h3 : ‖G (liftPt g s ξ)‖ ≤ M / (d / c) := by
      rw [hG, norm_div]
      exact div_le_div₀ hM0 h1 (div_pos hd hc) h2
    rw [norm_mul, norm_mul, norm_I, one_mul, norm_real, Real.norm_of_nonneg (hg.nonneg _)]
    refine (mul_le_mul_of_nonneg_right h3 (hg.nonneg _)).trans_eq ?_
    field_simp
  set E := M * g b * c * (4 / b) + M * g δ * c / ζ.im with hE
  have hE0 : 0 ≤ E := by
    have := hg.nonneg b
    have := hg.nonneg δ
    positivity
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 1) (b := t)
    (f := fun s ↦ G (liftPt g s b) * (I * (g b : ℝ)) - G (liftPt g s δ) * (I * (g δ : ℝ)))
    (C := E) fun s hs ↦ by
      have hs' : s ∈ Icc 1 (1 + μ) := by
        rw [uIoc_of_le ht.1] at hs
        exact ⟨hs.1.le, hs.2.trans ht.2⟩
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · refine (hKle s hs' b ⟨hb, le_rfl⟩ (b / 4) (by positivity)
          (hxb.trans (le_add_of_nonneg_right hζ.le))).trans_eq ?_
        field_simp
      · exact hKle s hs' δ hδ ζ.im hζ (le_add_of_nonneg_left (abs_nonneg _))
  refine h1.trans ?_
  rw [abs_of_nonneg (by linarith [ht.1])]
  refine (mul_le_mul_of_nonneg_left (by linarith [ht.2] : t - 1 ≤ μ) hE0).trans_eq ?_
  simp only [hE, hφ]
  ring

end SepSing
