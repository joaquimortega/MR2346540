/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import SeparationOfSingularities.CorridorSolution.Defs
import TauCeti.Analysis.Complex.Pompeiu.Pointwise

/-!
# Section 1.7: the density on the corridor

The part `ρ₀ = f ∂̄χ₀` of the density, its integrability, the uniform bounds for the Cauchy kernel,
and the derivatives of the cutoff function `χ₀`.
-/

public noncomputable section

open Complex Set MeasureTheory Metric Filter Topology UpperHalfPlane AnalysisToolkit
open scoped ENNReal ComplexConjugate Real

namespace SepSing

variable {g : ℝ → ℝ} {ε : ℝ}

variable {S₁ S₂ : Set ℂ} {f : ℂ → ℂ} {μ b : ℝ} {χ₁ : ℂ → ℝ}

/-! ### The density on the corridor -/

private theorem IsCorridorProfile.nonneg (hg : IsCorridorProfile g ε) (t : ℝ) : 0 ≤ g t := by
  rcases le_or_gt t 0 with ht | ht
  · exact (hg.eq_zero t ht).ge
  · exact (hg.pos t ht).le

private theorem IsCorridorProfile.hasDerivAt (hg : IsCorridorProfile g ε) (t : ℝ) :
    HasDerivAt g (deriv g t) t :=
  ((hg.contDiff.differentiable one_ne_zero) t).hasDerivAt

private theorem IsCorridorProfile.continuous_deriv (hg : IsCorridorProfile g ε) :
    Continuous (deriv g) :=
  hg.contDiff.continuous_deriv le_rfl

private theorem IsCorridorProfile.exists_lipschitz (hg : IsCorridorProfile g ε) (B : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ (∀ t ∈ Icc (-B) B, |deriv g t| ≤ L) ∧
      ∀ s ∈ Icc (-B) B, ∀ t ∈ Icc (-B) B, |g s - g t| ≤ L * |s - t| := by
  obtain ⟨S, hS⟩ := (isCompact_Icc (a := -B) (b := B)).exists_bound_of_continuousOn
    hg.continuous_deriv.continuousOn
  have hS' : ∀ t ∈ Icc (-B) B, ‖deriv g t‖ ≤ max S 0 := fun t ht ↦
    (hS t ht).trans (le_max_left _ _)
  refine ⟨max S 0, le_max_right _ _, hS', fun s hs t ht ↦ ?_⟩
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (f := g)
    (fun x _ ↦ (hg.hasDerivAt x).hasDerivWithinAt) hS' (convex_Icc (-B) B) ht hs
  simpa only [Real.norm_eq_abs] using this

/-- The open corridor over `(0, b)`. -/
private def corridorSet (g : ℝ → ℝ) (μ b : ℝ) : Set ℂ :=
  {z | z.re ∈ Ioo 0 b ∧ g z.re < z.im ∧ z.im < (1 + μ) * g z.re}

/-- The value of `∂̄χ₀` inside the corridor. -/
private def dbarCorridor (g : ℝ → ℝ) (μ : ℝ) (z : ℂ) : ℂ :=
  I / (2 * μ * g z.re) * (1 + I * (z.im / g z.re : ℝ) * (deriv g z.re : ℝ))

/-- The part `ρ₀ = f ∂̄χ₀` of the density on the corridor over `(0, b)`. -/
private def mainDensity (f : ℂ → ℂ) (g : ℝ → ℝ) (μ b : ℝ) : ℂ → ℂ :=
  (corridorSet g μ b).indicator fun z ↦ f z * dbarCorridor g μ z

private theorem isOpen_corridorSet (hg : Continuous g) (μ b : ℝ) : IsOpen (corridorSet g μ b) :=
  (isOpen_Ioo.preimage Complex.continuous_re).inter
    ((isOpen_lt (hg.comp Complex.continuous_re) Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im (continuous_const.mul (hg.comp Complex.continuous_re))))

private theorem corridorSet_subset (hg : IsCorridorProfile g ε) (μ b : ℝ) :
    corridorSet g μ b ⊆ upperHalfPlaneSet := fun z hz ↦
  (hg.nonneg z.re).trans_lt hz.2.1

private theorem norm_dbarCorridor_le {μ L : ℝ} (hμ : 0 < μ) {z : ℂ} (h1 : g z.re < z.im)
    (h2 : z.im < (1 + μ) * g z.re) (h0 : 0 < g z.re) (hL : |deriv g z.re| ≤ L) :
    ‖dbarCorridor g μ z‖ ≤ (1 + (1 + μ) * L) / (2 * μ) / g z.re := by
  have ht0 : 0 ≤ z.im / g z.re := div_nonneg (h0.trans h1).le h0.le
  have ht : z.im / g z.re ≤ 1 + μ := (div_le_iff₀ h0).2 h2.le
  have h3 : ‖1 + I * (z.im / g z.re : ℝ) * (deriv g z.re : ℝ)‖ ≤ 1 + (1 + μ) * L := by
    refine (norm_add_le _ _).trans (add_le_add norm_one.le ?_)
    rw [norm_mul, norm_mul, norm_I, one_mul, norm_real, norm_real, Real.norm_of_nonneg ht0,
      Real.norm_eq_abs]
    exact mul_le_mul ht hL (abs_nonneg _) (by linarith)
  have h4 : ‖(I : ℂ) / (2 * μ * g z.re)‖ = 1 / (2 * μ * g z.re) := by
    have h5 : (2 : ℂ) * μ * g z.re = ((2 * μ * g z.re : ℝ) : ℂ) := by push_cast; ring
    rw [norm_div, norm_I, h5, norm_real, Real.norm_of_nonneg (by positivity)]
  rw [dbarCorridor, norm_mul, h4]
  refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq ?_
  field_simp

private theorem norm_mainDensity_le (hg : IsCorridorProfile g ε) {μ b L M : ℝ} (hμ : 0 < μ)
    (hL : ∀ t ∈ Icc 0 b, |deriv g t| ≤ L) {f : ℂ → ℂ} (hf : ∀ z ∈ upperHalfPlaneSet, ‖f z‖ ≤ M)
    {z : ℂ} (hz : z ∈ corridorSet g μ b) :
    ‖mainDensity f g μ b z‖ ≤ M * ((1 + (1 + μ) * L) / (2 * μ)) / g z.re := by
  have h0 := hg.pos _ hz.1.1
  rw [mainDensity, indicator_of_mem hz, norm_mul, mul_div_assoc]
  have h1 := hf z (corridorSet_subset hg μ b hz)
  exact mul_le_mul h1 (norm_dbarCorridor_le hμ hz.2.1 hz.2.2 h0 (hL _ (Ioo_subset_Icc_self hz.1)))
    (norm_nonneg _) ((norm_nonneg _).trans h1)

private theorem aestronglyMeasurable_mainDensity (hg : IsCorridorProfile g ε) (μ b : ℝ)
    {f : ℂ → ℂ} (hf : AEStronglyMeasurable f (volume.restrict upperHalfPlaneSet)) :
    AEStronglyMeasurable (mainDensity f g μ b) volume := by
  have hs : MeasurableSet (corridorSet g μ b) :=
    (isOpen_corridorSet hg.contDiff.continuous μ b).measurableSet
  unfold mainDensity
  rw [aestronglyMeasurable_indicator_iff hs]
  refine (hf.mono_set (corridorSet_subset hg μ b)).mul (Measurable.aestronglyMeasurable ?_)
  have h1 : Measurable fun z : ℂ ↦ g z.re :=
    hg.contDiff.continuous.measurable.comp measurable_re
  have h2 : Measurable fun z : ℂ ↦ deriv g z.re :=
    hg.continuous_deriv.measurable.comp measurable_re
  have h3 := Complex.measurable_ofReal.comp h1
  have h4 := Complex.measurable_ofReal.comp h2
  have h5 := Complex.measurable_ofReal.comp (measurable_im.div h1)
  exact (measurable_const.div (measurable_const.mul h3)).mul
    (measurable_const.add ((measurable_const.mul h5).mul h4))

private theorem lintegral_complex_eq (F : ℂ → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ z, F z = ∫⁻ ξ : ℝ, ∫⁻ η : ℝ, F ⟨ξ, η⟩ := by
  rw [← Complex.volume_preserving_equiv_real_prod.symm.lintegral_comp hF]
  exact lintegral_prod _ (hF.comp
    Complex.measurableEquivRealProd.symm.measurable).aemeasurable

/-- Integrals against `|ρ₀|` of functions of `ξ` only reduce to integrals over `(0, b)`. -/
private theorem lintegral_mul_mainDensity_le (hg : IsCorridorProfile g ε) {μ b L M : ℝ}
    (hμ : 0 < μ) (hL : ∀ t ∈ Icc 0 b, |deriv g t| ≤ L) {f : ℂ → ℂ}
    (hf : ∀ z ∈ upperHalfPlaneSet, ‖f z‖ ≤ M) {h : ℝ → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ z, h z.re * ‖mainDensity f g μ b z‖ₑ ≤
      ENNReal.ofReal (M * ((1 + (1 + μ) * L) / (2 * μ)) * μ) * ∫⁻ ξ in Ioo 0 b, h ξ := by
  set A := M * ((1 + (1 + μ) * L) / (2 * μ))
  set F : ℂ → ℝ≥0∞ := fun z ↦ h z.re *
    (corridorSet g μ b).indicator (fun w ↦ ENNReal.ofReal (A / g w.re)) z with hF
  have hle : ∀ z, h z.re * ‖mainDensity f g μ b z‖ₑ ≤ F z := by
    intro z
    refine mul_le_mul_right ?_ _
    by_cases hz : z ∈ corridorSet g μ b
    · rw [indicator_of_mem hz, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (norm_mainDensity_le hg hμ hL hf hz)
    · rw [mainDensity, indicator_of_notMem hz, eNorm_zero]
      exact zero_le
  have hFm : Measurable F := by
    refine (hh.comp measurable_re).mul (Measurable.indicator ?_
      (isOpen_corridorSet hg.contDiff.continuous μ b).measurableSet)
    have h1 : Measurable fun z : ℂ ↦ g z.re :=
      hg.contDiff.continuous.measurable.comp measurable_re
    exact (measurable_const.div h1).ennreal_ofReal
  refine (lintegral_mono hle).trans ?_
  rw [lintegral_complex_eq F hFm, ← lintegral_const_mul _ hh, ← lintegral_indicator
    measurableSet_Ioo]
  refine lintegral_mono fun ξ ↦ ?_
  by_cases hξ : ξ ∈ Ioo 0 b
  swap
  · rw [indicator_of_notMem hξ]
    have h0 : ∀ η : ℝ, F ⟨ξ, η⟩ = 0 := fun η ↦ by
      have : (⟨ξ, η⟩ : ℂ) ∉ corridorSet g μ b := fun hc ↦ hξ hc.1
      simp [hF, this]
    simp [h0]
  rw [indicator_of_mem hξ]
  have h0 := hg.pos _ hξ.1
  have h1 : ∀ η : ℝ, F ⟨ξ, η⟩ =
      (Ioo (g ξ) ((1 + μ) * g ξ)).indicator (fun _ ↦ h ξ * ENNReal.ofReal (A / g ξ)) η := by
    intro η
    have : (⟨ξ, η⟩ : ℂ) ∈ corridorSet g μ b ↔ η ∈ Ioo (g ξ) ((1 + μ) * g ξ) := by
      exact ⟨fun hc ↦ hc.2, fun hc ↦ ⟨hξ, hc⟩⟩
    by_cases hη : η ∈ Ioo (g ξ) ((1 + μ) * g ξ)
    · rw [indicator_of_mem hη, hF]
      simp only [indicator_of_mem (this.2 hη)]
    · rw [indicator_of_notMem hη, hF]
      simp only [indicator_of_notMem (mt this.1 hη), mul_zero]
  simp_rw [h1]
  rw [lintegral_indicator_const measurableSet_Ioo, Real.volume_Ioo, mul_assoc, mul_comm _ (h ξ)]
  refine mul_le_mul_right ?_ _
  rw [show (1 + μ) * g ξ - g ξ = μ * g ξ by ring]
  rcases le_or_gt 0 A with hA0 | hA0
  · rw [← ENNReal.ofReal_mul (div_nonneg hA0 h0.le)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    field_simp
  · rw [ENNReal.ofReal_of_nonpos (div_nonpos_of_nonpos_of_nonneg hA0.le h0.le), zero_mul]
    exact zero_le

private theorem integral_mul_mainDensity_le (hg : IsCorridorProfile g ε) {μ b L M : ℝ}
    (hμ : 0 < μ) (hb : 0 ≤ b) (hL : ∀ t ∈ Icc 0 b, |deriv g t| ≤ L) (hL0 : 0 ≤ L) {f : ℂ → ℂ}
    (hfm : AEStronglyMeasurable f (volume.restrict upperHalfPlaneSet))
    (hf : ∀ z ∈ upperHalfPlaneSet, ‖f z‖ ≤ M) (hM : 0 ≤ M) {h : ℝ → ℝ} (hh : Continuous h)
    (h0 : ∀ ξ, 0 ≤ h ξ) :
    Integrable (fun z ↦ h z.re * ‖mainDensity f g μ b z‖) ∧
      ∫ z, h z.re * ‖mainDensity f g μ b z‖ ≤
        M * ((1 + (1 + μ) * L) / (2 * μ)) * μ * ∫ ξ in (0 : ℝ)..b, h ξ := by
  set A := M * ((1 + (1 + μ) * L) / (2 * μ)) * μ
  have hA0 : 0 ≤ A := by positivity
  have hm : AEStronglyMeasurable (fun z ↦ h z.re * ‖mainDensity f g μ b z‖) volume :=
    (hh.comp Complex.continuous_re).aestronglyMeasurable.mul
      (aestronglyMeasurable_mainDensity hg μ b hfm).norm
  have hI : 0 ≤ ∫ ξ in (0 : ℝ)..b, h ξ := intervalIntegral.integral_nonneg hb fun ξ _ ↦ h0 ξ
  have hi : IntegrableOn h (Ioo 0 b) :=
    (hh.continuousOn.integrableOn_Icc (a := 0) (b := b)).mono_set Ioo_subset_Icc_self
  have hl : ∫⁻ z, ENNReal.ofReal (h z.re * ‖mainDensity f g μ b z‖) ≤
      ENNReal.ofReal (A * ∫ ξ in (0 : ℝ)..b, h ξ) := by
    simp_rw [ENNReal.ofReal_mul (h0 _), ofReal_norm]
    refine (lintegral_mul_mainDensity_le hg hμ hL hf hh.measurable.ennreal_ofReal).trans_eq ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ h0), ← ENNReal.ofReal_mul hA0,
      intervalIntegral.integral_of_le hb, integral_Ioc_eq_integral_Ioo]
  have hnn : 0 ≤ᵐ[volume] fun z ↦ h z.re * ‖mainDensity f g μ b z‖ :=
    ae_of_all _ fun z ↦ mul_nonneg (h0 _) (norm_nonneg _)
  refine ⟨⟨hm, (hasFiniteIntegral_iff_ofReal hnn).2 (hl.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hnn hm]
  exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hA0 hI) hl

private theorem integrable_mainDensity (hg : IsCorridorProfile g ε) {μ b L M : ℝ}
    (hμ : 0 < μ) (hb : 0 ≤ b) (hL : ∀ t ∈ Icc 0 b, |deriv g t| ≤ L) (hL0 : 0 ≤ L) {f : ℂ → ℂ}
    (hfm : AEStronglyMeasurable f (volume.restrict upperHalfPlaneSet))
    (hf : ∀ z ∈ upperHalfPlaneSet, ‖f z‖ ≤ M) (hM : 0 ≤ M) :
    Integrable (mainDensity f g μ b) ∧
      ∫ z, ‖mainDensity f g μ b z‖ ≤ M * ((1 + (1 + μ) * L) / (2 * μ)) * μ * b := by
  have h := integral_mul_mainDensity_le hg hμ hb hL hL0 hfm hf hM (h := fun _ ↦ 1)
    continuous_const fun _ ↦ zero_le_one
  simp only [one_mul, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at h
  exact ⟨(integrable_norm_iff (aestronglyMeasurable_mainDensity hg μ b hfm)).1 h.1, h.2⟩

/-! ### Kernel bounds -/

private theorem integrableOn_norm_sub_inv_closedBall (w : ℂ) (R : ℝ) :
    IntegrableOn (fun z : ℂ ↦ ‖(w - z)⁻¹‖) (closedBall 0 R) :=
  ((Complex.locallyIntegrable_sub_inv w).integrableOn_isCompact (isCompact_closedBall 0 R)).norm

private theorem integral_norm_sub_inv_closedBall_le' (w : ℂ) (R : ℝ) :
    ∫ z in closedBall (0 : ℂ) R, ‖(w - z)⁻¹‖ ≤
      2 * π + (volume (closedBall (0 : ℂ) R)).toReal := by
  have hv : volume (closedBall (0 : ℂ) R) ≠ ∞ := measure_closedBall_lt_top.ne
  have h := TauCeti.setLIntegral_enorm_sub_inv_le (closedBall (0 : ℂ) R) w
  have hm : AEStronglyMeasurable (fun z : ℂ ↦ (w - z)⁻¹) (volume.restrict (closedBall 0 R)) :=
    (measurable_const.sub measurable_id).inv.aestronglyMeasurable
  rw [integral_norm_eq_lintegral_eNorm hm]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) (le_of_eq_of_le ?_ (h.trans_eq ?_))
  · refine lintegral_congr fun z ↦ ?_
    rw [← ofReal_norm, ← ofReal_norm, norm_inv, norm_inv, norm_sub_rev]
  · rw [ENNReal.ofReal_add (by positivity) ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hv]

/-- A bounded density with bounded support has a uniformly bounded Cauchy transform. -/
theorem integrable_and_norm_integral_le {e : ℂ → ℂ} {A R : ℝ} (hA : 0 ≤ A)
    (hm : AEStronglyMeasurable e volume) (hb : ∀ᵐ z, ‖e z‖ ≤ A)
    (hs : ∀ z, R < ‖z‖ → e z = 0) (w : ℂ) :
    Integrable (fun z ↦ (w - z)⁻¹ * e z) ∧
      ‖∫ z, (w - z)⁻¹ * e z‖ ≤ A * (2 * π + (volume (closedBall (0 : ℂ) R)).toReal) := by
  set G : ℂ → ℝ := (closedBall (0 : ℂ) R).indicator fun z ↦ A * ‖(w - z)⁻¹‖ with hG
  have hGi : Integrable G :=
    (integrable_indicator_iff measurableSet_closedBall).2
      ((integrableOn_norm_sub_inv_closedBall w R).const_mul A)
  have hle : ∀ᵐ z, ‖(w - z)⁻¹ * e z‖ ≤ G z := by
    filter_upwards [hb] with z hz
    by_cases h : z ∈ closedBall (0 : ℂ) R
    · rw [hG, indicator_of_mem h, norm_mul, mul_comm A]
      exact mul_le_mul_of_nonneg_left hz (norm_nonneg _)
    · rw [hG, indicator_of_notMem h, hs z (by simpa using h), mul_zero, norm_zero]
  have hm' : AEStronglyMeasurable (fun z ↦ (w - z)⁻¹ * e z) volume :=
    (measurable_const.sub measurable_id).inv.aestronglyMeasurable.mul hm
  refine ⟨hGi.mono' hm' hle, (norm_integral_le_of_norm_le hGi hle).trans ?_⟩
  rw [hG, integral_indicator measurableSet_closedBall, integral_const_mul]
  exact mul_le_mul_of_nonneg_left (integral_norm_sub_inv_closedBall_le' w R) hA

/-- `(w - z)⁻¹ ρ₀(z)` is integrable for `w` in the upper half-plane. -/
private theorem integrable_sub_inv_mul_mainDensity (hg : IsCorridorProfile g ε) {μ b L M : ℝ}
    (hμ : 0 < μ) (hb : 0 ≤ b) (hL : ∀ t ∈ Icc 0 b, |deriv g t| ≤ L) (hL0 : 0 ≤ L) {f : ℂ → ℂ}
    (hfm : AEStronglyMeasurable f (volume.restrict upperHalfPlaneSet))
    (hf : ∀ z ∈ upperHalfPlaneSet, ‖f z‖ ≤ M) (hM : 0 ≤ M) {w : ℂ} (hw : 0 < w.im) :
    Integrable fun z ↦ (w - z)⁻¹ * mainDensity f g μ b z := by
  set A := M * ((1 + (1 + μ) * L) / (2 * μ))
  have hA0 : 0 ≤ A := by positivity
  set r := w.im / 2 with hr
  have hr0 : 0 < r := half_pos hw
  set D := A * (1 + μ) / r
  have hD0 : 0 ≤ D := by positivity
  have hρ := (integrable_mainDensity hg hμ hb hL hL0 hfm hf hM).1
  have hGi : Integrable fun z ↦ (closedBall (0 : ℂ) (‖w‖ + r)).indicator
      (fun z ↦ D * ‖(w - z)⁻¹‖) z + r⁻¹ * ‖mainDensity f g μ b z‖ :=
    ((integrable_indicator_iff measurableSet_closedBall).2
      ((integrableOn_norm_sub_inv_closedBall w _).const_mul D)).add (hρ.norm.const_mul _)
  refine hGi.mono' ((measurable_const.sub measurable_id).inv.aestronglyMeasurable.mul
    hρ.aestronglyMeasurable) (ae_of_all _ fun z ↦ ?_)
  have h2 : 0 ≤ r⁻¹ * ‖mainDensity f g μ b z‖ := by positivity
  have h3 : 0 ≤ (closedBall (0 : ℂ) (‖w‖ + r)).indicator (fun z ↦ D * ‖(w - z)⁻¹‖) z :=
    indicator_nonneg (fun _ _ ↦ by positivity) _
  rw [norm_mul]
  rcases lt_or_ge ‖w - z‖ r with h | h
  swap
  · refine le_add_of_nonneg_of_le h3 (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [norm_inv]
    exact inv_anti₀ hr0 h
  refine le_add_of_le_of_nonneg ?_ h2
  have hzb : z ∈ closedBall (0 : ℂ) (‖w‖ + r) := by
    rw [mem_closedBall_zero_iff]
    have := norm_le_norm_add_norm_sub w z
    linarith
  rw [indicator_of_mem hzb, mul_comm D]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  by_cases hz : z ∈ corridorSet g μ b
  swap
  · rw [mainDensity, indicator_of_notMem hz, norm_zero]
    exact hD0
  have h0 := hg.pos _ hz.1.1
  refine (norm_mainDensity_le hg hμ hL hf hz).trans ?_
  change A / g z.re ≤ A * (1 + μ) / r
  rw [div_le_div_iff₀ h0 hr0, mul_assoc A (1 + μ)]
  refine mul_le_mul_of_nonneg_left ?_ hA0
  have h4 : w.im - z.im ≤ ‖w - z‖ := by
    rw [← sub_im]
    exact im_le_norm _
  have h5 := hz.2.2
  linarith

/-! ### The cutoff function -/

private theorem corridorCutoff_eventuallyEq_zero (hg : Continuous g) (μ : ℝ) {z : ℂ}
    (h : z.im < g z.re) : corridorCutoff g μ =ᶠ[𝓝 z] fun _ ↦ 0 := by
  filter_upwards [(isOpen_lt Complex.continuous_im (hg.comp Complex.continuous_re)).mem_nhds h]
    with w (hw : w.im < g w.re)
  rw [corridorCutoff, ite_eq_left hw]

private theorem corridorCutoff_eventuallyEq_one (hg : IsCorridorProfile g ε) {μ : ℝ} (hμ : 0 ≤ μ)
    {z : ℂ} (h : (1 + μ) * g z.re < z.im) : corridorCutoff g μ =ᶠ[𝓝 z] fun _ ↦ 1 := by
  have hc := hg.contDiff.continuous
  have ho : IsOpen {w : ℂ | (1 + μ) * g w.re < w.im} :=
    isOpen_lt (continuous_const.mul (hc.comp Complex.continuous_re)) Complex.continuous_im
  filter_upwards [ho.mem_nhds h] with w (hw : (1 + μ) * g w.re < w.im)
  have h1 : g w.re ≤ (1 + μ) * g w.re := le_mul_of_one_le_left (hg.nonneg _) (by linarith)
  rw [corridorCutoff, ite_eq_right (by linarith), ite_eq_right (not_le.2 hw)]

/-- The affine function of `η` that is equal to `χ₀` in the corridor. -/
private def corridorLinear (g : ℝ → ℝ) (μ : ℝ) (z : ℂ) : ℝ := (z.im - g z.re) / (μ * g z.re)

private theorem corridorCutoff_eventuallyEq_linear (hg : Continuous g) {μ : ℝ} {z : ℂ}
    (h1 : g z.re < z.im) (h2 : z.im < (1 + μ) * g z.re) :
    corridorCutoff g μ =ᶠ[𝓝 z] corridorLinear g μ := by
  filter_upwards [(isOpen_lt (hg.comp Complex.continuous_re) Complex.continuous_im).mem_nhds h1,
    (isOpen_lt Complex.continuous_im
      (continuous_const.mul (hg.comp Complex.continuous_re))).mem_nhds h2]
    with w (hw1 : g w.re < w.im) (hw2 : w.im < (1 + μ) * g w.re)
  rw [corridorCutoff, ite_eq_right (not_lt.2 hw1.le), ite_eq_left hw2.le, corridorLinear]

private theorem hasFDerivAt_corridorLinear (hg : IsCorridorProfile g ε) {μ : ℝ} (hμ : μ ≠ 0)
    {z : ℂ} (h0 : g z.re ≠ 0) :
    HasFDerivAt (corridorLinear g μ)
      ((μ * g z.re)⁻¹ • (imCLM - deriv g z.re • reCLM) +
        (z.im - g z.re) • (-(((μ * g z.re) ^ 2)⁻¹) • (μ • (deriv g z.re • reCLM)))) z := by
  have h1 : HasFDerivAt (fun w : ℂ ↦ g w.re) (deriv g z.re • reCLM) z :=
    (hg.hasDerivAt z.re).comp_hasFDerivAt z reCLM.hasFDerivAt
  have h2 : HasFDerivAt (fun w : ℂ ↦ w.im - g w.re) (imCLM - deriv g z.re • reCLM) z :=
    imCLM.hasFDerivAt.sub h1
  have h3 := (hasDerivAt_inv (mul_ne_zero hμ h0)).comp_hasFDerivAt z (h1.const_mul μ)
  have h4 := h2.mul h3
  simp only [Function.comp_def] at h4
  unfold corridorLinear
  simp only [div_eq_mul_inv]
  rw [add_comm]
  exact h4

private theorem differentiableAt_cplx_corridorLinear (hg : IsCorridorProfile g ε) {μ : ℝ}
    (hμ : μ ≠ 0) {z : ℂ} (h0 : g z.re ≠ 0) :
    DifferentiableAt ℝ (cplx (corridorLinear g μ)) z :=
  (ofRealCLM.hasFDerivAt.comp z (hasFDerivAt_corridorLinear hg hμ h0)).differentiableAt

private theorem dbar_cplx_corridorLinear (hg : IsCorridorProfile g ε) {μ : ℝ} (hμ : μ ≠ 0)
    {z : ℂ} (h0 : g z.re ≠ 0) :
    dbar (cplx (corridorLinear g μ)) z = dbarCorridor g μ z := by
  have h : HasFDerivAt (cplx (corridorLinear g μ)) _ z :=
    ofRealCLM.hasFDerivAt.comp z (hasFDerivAt_corridorLinear hg hμ h0)
  have h0' : (g z.re : ℂ) ≠ 0 := ofReal_ne_zero.2 h0
  have hμ' : (μ : ℂ) ≠ 0 := ofReal_ne_zero.2 hμ
  rw [dbar, h.fderiv, dbarCorridor]
  simp only [ContinuousLinearMap.comp_apply, ofRealCLM_apply, add_apply, smul_apply,
    sub_apply, reCLM_apply, imCLM_apply, Complex.one_re, Complex.one_im, Complex.I_re,
    Complex.I_im, smul_eq_mul]
  push_cast
  field_simp
  ring_nf
  rw [I_sq]
  ring

end SepSing
