/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import SeparationOfSingularities.CorridorSolution.Defs
import all SeparationOfSingularities.CorridorSolution.Density
import all SeparationOfSingularities.CorridorSolution.Slices
import all SeparationOfSingularities.CorridorSolution.Estimates
import SeparationOfSingularities.Basic
import SeparationOfSingularities.Reduction
import TauCeti.Analysis.Complex.Pompeiu.Pointwise

/-!
# An explicit solution for a tangential corridor (Section 1.7)

Here `g ≥ 0` is of class `C^{1+ε}`, `g = 0` on `(-∞, 0]` and `g > 0` on `(0, ∞)`. The function `u(ζ)
= (1/π) ∫_{ℂ⁺} f ∂̄χ / (ζ - z) dA + (c / 2πi) ∫_{γ̄₁} f(z̄) dz / (ζ - z)`, where `γ̄₁` is the
reflected graph `ξ ↦ ξ - i g(ξ)`, `0 ≤ ξ ≤ b`, solves `∂̄u = f ∂̄χ` in `ℂ⁺` for every constant `c`.
**It is bounded for `c = 1`.** The paper prints `c = μ`, for which it is in general not bounded, for
example for `f = 1`, unless `μ = 1`.

## Main results

* `isWeakDbarSol_corridorSolution`: the function of Section 1.7 solves `∂̄u = f ∂̄χ`.
* `exists_norm_corridorSolution_le`: with the coefficient `1 / 2πi` it is bounded.
* `exists_linearMap_splitting`: the linear splitting operator.
* `corridorSolution_printed_unbounded`: with the printed coefficient it is not bounded.

The definitions are in `CorridorSolution.Defs`, the estimates in `CorridorSolution.Density`,
`CorridorSolution.Slices` and `CorridorSolution.Estimates`.
-/

public noncomputable section

open Complex Set MeasureTheory Metric Filter Topology UpperHalfPlane AnalysisToolkit
open scoped ENNReal ComplexConjugate Real

namespace SepSing

variable {g : ℝ → ℝ} {ε : ℝ}

variable {S₁ S₂ : Set ℂ} {f : ℂ → ℂ} {μ b : ℝ} {χ₁ : ℂ → ℝ}

/-! ### The density of Section 1.7 -/

/-- The density `f ∂̄χ`. -/
private def density (f : ℂ → ℂ) (g : ℝ → ℝ) (μ : ℝ) (χ₁ : ℂ → ℝ) : ℂ → ℂ := fun z ↦
  f z * dbar (cplx fun z ↦ corridorCutoff g μ z * χ₁ z) z

private theorem cplx_mul_eq (u v : ℂ → ℝ) :
    (cplx fun z ↦ u z * v z) = fun z ↦ cplx u z * cplx v z := by
  funext z
  simp only [cplx_apply, ofReal_mul]

private theorem volume_graph_eq_zero {h : ℝ → ℝ} (hh : Continuous h) :
    volume {z : ℂ | z.im = h z.re} = 0 := by
  have hs : MeasurableSet {p : ℝ × ℝ | p.2 = h p.1} :=
    (isClosed_eq continuous_snd (hh.comp continuous_fst)).measurableSet
  have h0 : (volume : Measure (ℝ × ℝ)) {p : ℝ × ℝ | p.2 = h p.1} = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_apply hs]
    have : ∀ x : ℝ, Prod.mk x ⁻¹' {p : ℝ × ℝ | p.2 = h p.1} = {h x} := fun x ↦ rfl
    simp only [this, Real.volume_singleton, lintegral_zero]
  exact (Complex.volume_preserving_equiv_real_prod.measure_preimage hs.nullMeasurableSet).trans h0

private theorem ae_off_graphs (hg : IsCorridorProfile g ε) (μ b : ℝ) :
    ∀ᵐ z : ℂ, z.im ≠ g z.re ∧ z.im ≠ (1 + μ) * g z.re ∧ z.re ≠ b := by
  have hc := hg.contDiff.continuous
  have h1 : ∀ᵐ z : ℂ, z.im ≠ g z.re :=
    measure_eq_zero_iff_ae_notMem.1 (volume_graph_eq_zero hc)
  have h2 : ∀ᵐ z : ℂ, z.im ≠ (1 + μ) * g z.re :=
    measure_eq_zero_iff_ae_notMem.1
      (volume_graph_eq_zero (h := fun x ↦ (1 + μ) * g x) (by fun_prop))
  have h3 : ∀ᵐ z : ℂ, z.re ≠ b := by
    have hs : MeasurableSet {p : ℝ × ℝ | p.1 = b} :=
      (isClosed_eq continuous_fst continuous_const).measurableSet
    have h0 : (volume : Measure (ℝ × ℝ)) {p : ℝ × ℝ | p.1 = b} = 0 := by
      have : {p : ℝ × ℝ | p.1 = b} = {b} ×ˢ univ := by
        ext p
        simp
      rw [this, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
    exact measure_eq_zero_iff_ae_notMem.1
      ((Complex.volume_preserving_equiv_real_prod.measure_preimage hs.nullMeasurableSet).trans h0)
  filter_upwards [h1, h2, h3] with z h1 h2 h3 using ⟨h1, h2, h3⟩

private theorem differentiableAt_cutoff (hg : IsCorridorProfile g ε) {μ : ℝ} (hμ : 0 < μ)
    {χ₁ : ℂ → ℝ} (hχ : ContDiff ℝ 1 χ₁) {z : ℂ} (h1 : z.im ≠ g z.re)
    (h2 : z.im ≠ (1 + μ) * g z.re) :
    DifferentiableAt ℝ (cplx fun z ↦ corridorCutoff g μ z * χ₁ z) z := by
  have h0 : DifferentiableAt ℝ (cplx (corridorCutoff g μ)) z := by
    have hc := hg.contDiff.continuous
    rcases h1.lt_or_gt with h | h
    · refine (differentiableAt_const (0 : ℂ)).congr_of_eventuallyEq ?_
      filter_upwards [corridorCutoff_eventuallyEq_zero hc μ h] with w hw
      rw [cplx_apply, hw, ofReal_zero]
    rcases h2.lt_or_gt with h' | h'
    · have hg0 : 0 < g z.re := by nlinarith
      refine (differentiableAt_cplx_corridorLinear hg hμ.ne' hg0.ne').congr_of_eventuallyEq ?_
      filter_upwards [corridorCutoff_eventuallyEq_linear hc h h'] with w hw
      rw [cplx_apply, cplx_apply, hw]
    · refine (differentiableAt_const (1 : ℂ)).congr_of_eventuallyEq ?_
      filter_upwards [corridorCutoff_eventuallyEq_one hμ.le hg.nonneg hc h'] with w hw
      rw [cplx_apply, hw, ofReal_one]
  rw [cplx_mul_eq]
  exact h0.mul (ofRealCLM.differentiableAt.comp z (hχ.differentiable one_ne_zero z))

private theorem dbar_cplx_eq_of_eventuallyEq {u v : ℂ → ℝ} {z : ℂ} (h : u =ᶠ[𝓝 z] v) :
    dbar (cplx u) z = dbar (cplx v) z := by
  refine dbar_congr ?_
  filter_upwards [h] with w hw
  rw [cplx_apply, cplx_apply, hw]

private theorem dbar_cplx_const (a : ℝ) (z : ℂ) : dbar (cplx fun _ ↦ a) z = 0 :=
  dbar_const (a : ℂ) z

/-- The bound of `∂̄(χ₀χ₁)` in the part of the corridor beyond `b`. -/
private theorem norm_dbar_cutoff_le_of_mem (hg : IsCorridorProfile g ε) {μ L m C1 D B : ℝ}
    (hμ : 0 < μ) {χ₁ : ℂ → ℝ} (hχ : ContDiff ℝ 1 χ₁) (hC1 : ∀ z, ‖χ₁ z‖ ≤ C1)
    (hD : ∀ z, ‖dbar (cplx χ₁) z‖ ≤ D) (hL : ∀ t ∈ Icc (-B) B, |deriv g t| ≤ L)
    (hL0 : 0 ≤ L) (hm0 : 0 < m) {z : ℂ}
    (hm : m ≤ g z.re) (h1 : g z.re < z.im) (h2 : z.im < (1 + μ) * g z.re) (hzB : ‖z‖ ≤ B) :
    ‖dbar (cplx fun w ↦ corridorCutoff g μ w * χ₁ w) z‖ ≤
      D + C1 * ((1 + (1 + μ) * L) / (2 * μ) / m) := by
  have hc := hg.contDiff.continuous
  have hg0 : 0 < g z.re := hm0.trans_le hm
  set K := (1 + (1 + μ) * L) / (2 * μ)
  have hK0 : 0 ≤ K := by positivity
  have hχ' : ContDiff ℝ 1 (cplx χ₁) := ofRealCLM.contDiff.comp hχ
  have h4 : (fun w ↦ corridorCutoff g μ w * χ₁ w) =ᶠ[𝓝 z]
      fun w ↦ corridorLinear g μ w * χ₁ w := by
    filter_upwards [corridorCutoff_eventuallyEq_linear hc h1 h2] with w hw
    rw [hw]
  have hreB : z.re ≤ B := (re_le_norm z).trans hzB
  have hre0 : -B ≤ z.re := by linarith [neg_le_of_abs_le ((abs_re_le_norm z).trans hzB)]
  have hdbar : ‖dbarCorridor g μ z‖ ≤ K / m := by
    refine (norm_dbarCorridor_le hμ h1 h2 hg0 (hL _ ⟨hre0, hreB⟩)).trans ?_
    exact div_le_div_of_nonneg_left hK0 hm0 hm
  have hlin1 : ‖cplx (corridorLinear g μ) z‖ ≤ 1 := by
    have h5 : 0 ≤ corridorLinear g μ z :=
      div_nonneg (by linarith) (by positivity)
    have h6 : corridorLinear g μ z ≤ 1 := by
      rw [corridorLinear, div_le_one (by positivity)]
      linarith
    rwa [cplx_apply, norm_real, Real.norm_of_nonneg h5]
  have hχ1 : ‖cplx χ₁ z‖ ≤ C1 := by
    rw [cplx_apply, norm_real]
    exact hC1 z
  rw [dbar_cplx_eq_of_eventuallyEq h4, cplx_mul_eq,
    dbar_mul (differentiableAt_cplx_corridorLinear hg hμ.ne' hg0.ne')
      (hχ'.differentiable one_ne_zero z), dbar_cplx_corridorLinear hg hμ.ne' hg0.ne']
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  rw [add_comm D]
  have hKm : 0 ≤ K / m := div_nonneg hK0 hm0.le
  exact add_le_add ((mul_le_mul hdbar hχ1 (norm_nonneg _) hKm).trans_eq (mul_comm _ _))
    ((mul_le_mul hlin1 (hD z) (norm_nonneg _) zero_le_one).trans_eq (one_mul D))

/-- Outside the support of `χ₁` both `f ∂̄χ` and `ρ₀` vanish. -/
private theorem indicator_density_sub_mainDensity_eq_zero
    (h : CorridorData S₁ S₂ f g μ b χ₁) {z : ℂ} (hz : z ∉ tsupport χ₁) :
    upperHalfPlaneSet.indicator (density f g μ χ₁) z - mainDensity f g μ b z = 0 := by
  have h0 := notMem_tsupport_iff_eventuallyEq.1 hz
  have h1 : density f g μ χ₁ z = 0 := by
    have h2 : (fun w ↦ corridorCutoff g μ w * χ₁ w) =ᶠ[𝓝 z] fun _ ↦ 0 := by
      filter_upwards [h0] with w hw
      rw [hw, Pi.zero_apply, mul_zero]
    rw [density, dbar_cplx_eq_of_eventuallyEq h2, dbar_cplx_const, mul_zero]
  have h3 : z ∉ corridorSet g μ b := fun hzR ↦ by
    have h4 : χ₁ z = 1 := h.eq_one z hzR.1 hzR.2.1 hzR.2.2
    rw [h0.self_of_nhds] at h4
    exact zero_ne_one h4
  rw [mainDensity, indicator_of_notMem h3, sub_zero, indicator_apply_eq_zero.2 fun _ ↦ h1]

/-- The pointwise bound of the error `f ∂̄χ - ρ₀` off the two graphs and the line `re z = b`. Here
`m` is a lower bound of `g` on `[b, B]`, `L` a bound of `|g'|` on `[-B, B]`. -/
private theorem norm_indicator_density_sub_mainDensity_le (hg : IsCorridorProfile g ε)
    (h : CorridorData S₁ S₂ f g μ b χ₁) {M L m C1 D B : ℝ}
    (hf : ∀ z ∈ upperHalfPlaneSet, ‖f z‖ ≤ M) (hC1 : ∀ z, ‖χ₁ z‖ ≤ C1)
    (hD : ∀ z, ‖dbar (cplx χ₁) z‖ ≤ D) (hL : ∀ t ∈ Icc (-B) B, |deriv g t| ≤ L) (hL0 : 0 ≤ L)
    (hm0 : 0 < m) (hm : ∀ t ∈ Icc b B, m ≤ g t) {z : ℂ} (hzB : ‖z‖ ≤ B) (hz1 : z.im ≠ g z.re)
    (hz2 : z.im ≠ (1 + μ) * g z.re) (hz3 : z.re ≠ b) :
    ‖upperHalfPlaneSet.indicator (density f g μ χ₁) z - mainDensity f g μ b z‖ ≤
      M * (D + C1 * ((1 + (1 + μ) * L) / (2 * μ) / m)) := by
  have hμ := h.mu_pos
  have hM0 := nonneg_of_norm_le hf
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0)
  have hC10 : 0 ≤ C1 := (norm_nonneg _).trans (hC1 0)
  have hMA : 0 ≤ M * (D + C1 * ((1 + (1 + μ) * L) / (2 * μ) / m)) := by positivity
  have hc := hg.contDiff.continuous
  have hR1 : ∀ z ∈ corridorSet g μ b, χ₁ =ᶠ[𝓝 z] fun _ ↦ 1 := fun z hz ↦ by
    filter_upwards [(isOpen_corridorSet hc μ b).mem_nhds hz] with w hw
    exact h.eq_one w hw.1 hw.2.1 hw.2.2
  by_cases hzU : z ∈ upperHalfPlaneSet
  swap
  · have h3 : z ∉ corridorSet g μ b := fun hzR ↦ hzU (corridorSet_subset hg μ b hzR)
    rw [indicator_of_notMem hzU, mainDensity, indicator_of_notMem h3, sub_zero, norm_zero]
    exact hMA
  rw [indicator_of_mem hzU]
  have hfz := hf z hzU
  rcases hz1.lt_or_gt with h1 | h1
  · have h3 : z ∉ corridorSet g μ b := fun hzR ↦ h1.not_gt hzR.2.1
    have h2 : (fun w ↦ corridorCutoff g μ w * χ₁ w) =ᶠ[𝓝 z] fun _ ↦ 0 := by
      filter_upwards [corridorCutoff_eventuallyEq_zero hc μ h1] with w hw
      rw [hw, zero_mul]
    rw [density, dbar_cplx_eq_of_eventuallyEq h2, dbar_cplx_const, mul_zero, mainDensity,
      indicator_of_notMem h3, sub_zero, norm_zero]
    exact hMA
  rcases hz2.lt_or_gt with h2 | h2
  swap
  · have h3 : z ∉ corridorSet g μ b := fun hzR ↦ h2.not_gt hzR.2.2
    have h4 : (fun w ↦ corridorCutoff g μ w * χ₁ w) =ᶠ[𝓝 z] χ₁ := by
      filter_upwards [corridorCutoff_eventuallyEq_one hμ.le hg.nonneg hc h2] with w hw
      rw [hw, one_mul]
    rw [density, dbar_cplx_eq_of_eventuallyEq h4, mainDensity, indicator_of_notMem h3, sub_zero,
      norm_mul]
    refine mul_le_mul hfz ((hD z).trans ?_) (norm_nonneg _) hM0
    exact le_add_of_nonneg_right (by positivity)
  have hg0 : 0 < g z.re := by nlinarith
  have hre0 : 0 < z.re := by
    by_contra hc'
    rw [hg.eq_zero _ (not_lt.1 hc')] at hg0
    exact hg0.false
  rcases hz3.lt_or_gt with h3 | h3
  · have hzR : z ∈ corridorSet g μ b := ⟨⟨hre0, h3⟩, h1, h2⟩
    have h4 : (fun w ↦ corridorCutoff g μ w * χ₁ w) =ᶠ[𝓝 z] corridorLinear g μ := by
      filter_upwards [corridorCutoff_eventuallyEq_linear hc h1 h2, hR1 z hzR] with w hw hw'
      rw [hw, hw', mul_one]
    rw [density, dbar_cplx_eq_of_eventuallyEq h4, dbar_cplx_corridorLinear hg hμ.ne' hg0.ne',
      mainDensity, indicator_of_mem hzR, sub_self, norm_zero]
    exact hMA
  have hzR : z ∉ corridorSet g μ b := fun hzR ↦ h3.not_gt hzR.1.2
  have hreB := (re_le_norm z).trans hzB
  rw [density, mainDensity, indicator_of_notMem hzR, sub_zero, norm_mul]
  exact mul_le_mul hfz (norm_dbar_cutoff_le_of_mem hg hμ h.contDiff hC1 hD hL hL0 hm0
    (hm _ ⟨h3.le, hreB⟩) h1 h2 hzB) (norm_nonneg _) hM0

/-- `ρ = ρ₀ + e`, where `e` is bounded and has bounded support. -/
private theorem exists_error_bound (hg : IsCorridorProfile g ε) {μ b : ℝ} (hμ : 0 < μ)
    (hb : 0 < b) {χ₁ : ℂ → ℝ} (hχ : ContDiff ℝ 1 χ₁) (hχc : HasCompactSupport χ₁) :
    ∃ A R : ℝ, 0 ≤ A ∧ ∀ (S₁ S₂ : Set ℂ) (f : ℂ → ℂ) (M : ℝ),
      CorridorData S₁ S₂ f g μ b χ₁ → (∀ z ∈ upperHalfPlaneSet, ‖f z‖ ≤ M) →
      (∀ᵐ z, ‖upperHalfPlaneSet.indicator (density f g μ χ₁) z - mainDensity f g μ b z‖ ≤
        M * A) ∧
      ∀ z, R < ‖z‖ → upperHalfPlaneSet.indicator (density f g μ χ₁) z -
        mainDensity f g μ b z = 0 := by
  obtain ⟨R₀, hR₀⟩ := hχc.isCompact.isBounded.subset_closedBall (0 : ℂ)
  set B := max (b + 1) R₀
  have hbB : b ≤ B := le_trans (by linarith) (le_max_left _ _)
  have hχ' : ContDiff ℝ 1 (cplx χ₁) := ofRealCLM.contDiff.comp hχ
  have hχc' : HasCompactSupport (cplx χ₁) := hχc.comp_left ofReal_zero
  obtain ⟨D, hD⟩ := (continuous_dbar hχ').bounded_above_of_compact_support
    (hasCompactSupport_dbar hχc')
  obtain ⟨C1, hC1⟩ := hχ.continuous.bounded_above_of_compact_support hχc
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0)
  have hC10 : 0 ≤ C1 := (norm_nonneg _).trans (hC1 0)
  obtain ⟨L, hL0, hL, -⟩ := hg.exists_lipschitz B
  obtain ⟨t₀, ht₀, hmin⟩ := (isCompact_Icc (a := b) (b := B)).exists_isMinOn ⟨b, le_rfl, hbB⟩
    hg.contDiff.continuous.continuousOn
  set m := g t₀
  have hm0 : 0 < m := hg.pos _ (hb.trans_le ht₀.1)
  set A := D + C1 * ((1 + (1 + μ) * L) / (2 * μ) / m)
  have hA0 : 0 ≤ A := by positivity
  refine ⟨A, B, hA0, fun S₁ S₂ f M h hf ↦ ?_⟩
  have hfar : ∀ z : ℂ, B < ‖z‖ → upperHalfPlaneSet.indicator (density f g μ χ₁) z -
      mainDensity f g μ b z = 0 := fun z hz ↦
    indicator_density_sub_mainDensity_eq_zero h fun hc ↦
      ((mem_closedBall_zero_iff.1 (hR₀ hc)).trans (le_max_right _ _)).not_gt hz
  refine ⟨?_, hfar⟩
  filter_upwards [ae_off_graphs hg μ b] with z ⟨hz1, hz2, hz3⟩
  rcases lt_or_ge B ‖z‖ with hzB | hzB
  · rw [hfar z hzB, norm_zero]
    exact mul_nonneg (nonneg_of_norm_le hf) hA0
  exact norm_indicator_density_sub_mainDensity_le hg h hf hC1 hD hL hL0 hm0
    (fun t ht ↦ hmin ht) hzB hz1 hz2 hz3

private theorem aestronglyMeasurable_indicator_density {f : ℂ → ℂ} {μ : ℝ} {χ₁ : ℂ → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict upperHalfPlaneSet)) :
    AEStronglyMeasurable (upperHalfPlaneSet.indicator (density f g μ χ₁)) volume := by
  rw [aestronglyMeasurable_indicator_iff isOpen_upperHalfPlaneSet.measurableSet]
  refine hf.mul (Measurable.aestronglyMeasurable ?_)
  unfold dbar
  exact measurable_const.mul ((measurable_fderiv_apply_const ℝ _ 1).add
    (measurable_const.mul (measurable_fderiv_apply_const ℝ _ I)))

/-- The integrability facts for `ρ = ρ₀ + e`. -/
private theorem integrable_density (hg : IsCorridorProfile g ε)
    (h : CorridorData S₁ S₂ f g μ b χ₁) :
    Integrable (upperHalfPlaneSet.indicator (density f g μ χ₁)) ∧
      ∀ w : ℂ, 0 < w.im → Integrable fun z ↦
        (w - z)⁻¹ * upperHalfPlaneSet.indicator (density f g μ χ₁) z := by
  have hμ := h.mu_pos
  have hb := h.b_pos
  obtain ⟨M, hM⟩ := h.exists_bound
  have hM0 : 0 ≤ M := nonneg_of_norm_le hM
  obtain ⟨L, hL0, hL, -⟩ := hg.exists_lipschitz b
  have hLb : ∀ t ∈ Icc 0 b, |deriv g t| ≤ L := fun t ht ↦ hL t ⟨by linarith [ht.1], ht.2⟩
  obtain ⟨A, R, hA0, hA⟩ := exists_error_bound hg hμ hb h.contDiff h.hasCompactSupport
  obtain ⟨hbd, hsupp⟩ := hA S₁ S₂ f M h hM
  set e : ℂ → ℂ := fun z ↦ upperHalfPlaneSet.indicator (density f g μ χ₁) z -
    mainDensity f g μ b z with he
  have hem : AEStronglyMeasurable e volume :=
    (aestronglyMeasurable_indicator_density h.aestronglyMeasurable).sub
      (aestronglyMeasurable_mainDensity hg μ b h.aestronglyMeasurable)
  have hei : Integrable e := by
    have h1 : Integrable ((closedBall (0 : ℂ) R).indicator fun _ ↦ M * A) :=
      (integrable_indicator_iff measurableSet_closedBall).2
        (integrableOn_const measure_closedBall_lt_top.ne)
    refine h1.mono' hem ?_
    filter_upwards [hbd] with z hz
    by_cases hzR : z ∈ closedBall (0 : ℂ) R
    · rwa [indicator_of_mem hzR]
    · have h0 : e z = 0 := hsupp z (by simpa using hzR)
      rw [indicator_of_notMem hzR, h0, norm_zero]
  have hsum : upperHalfPlaneSet.indicator (density f g μ χ₁) =
      fun z ↦ mainDensity f g μ b z + e z := by
    funext z
    simp only [he, add_sub_cancel]
  refine ⟨?_, fun w hw ↦ ?_⟩
  · rw [hsum]
    exact (integrable_mainDensity hg hμ hb.le hLb hL0 h.aestronglyMeasurable hM hM0).1.add hei
  · have h1 := integrable_sub_inv_mul_mainDensity hg hμ hb.le hLb hL0 h.aestronglyMeasurable
      hM hM0 hw
    have h2 := (integrable_and_norm_integral_le (mul_nonneg hM0 hA0) hem hbd hsupp w).1
    refine (h1.add h2).congr (ae_of_all _ fun z ↦ ?_)
    simp only [hsum, Pi.add_apply, mul_add]

private theorem differentiableOn_reflectedIntegral (hg : IsCorridorProfile g ε)
    (h : CorridorData S₁ S₂ f g μ b χ₁) :
    DifferentiableOn ℂ (reflectedIntegral f g b) upperHalfPlaneSet := by
  intro ζ₀ (hζ₀ : 0 < ζ₀.im)
  refine DifferentiableAt.differentiableWithinAt ?_
  have hb := h.b_pos
  obtain ⟨M, hM⟩ := h.exists_bound
  have hM0 : 0 ≤ M := nonneg_of_norm_le hM
  obtain ⟨L, hL0, hL, -⟩ := hg.exists_lipschitz b
  set N : ℝ → ℂ := fun ξ ↦ f (graphPt g ξ) * (1 - ((deriv g ξ : ℝ) : ℂ) * I)
  set r := ζ₀.im / 2 with hr
  have hr0 : 0 < r := half_pos hζ₀
  have hball : ∀ ζ ∈ ball ζ₀ r, r < ζ.im := by
    intro ζ hζ
    rw [mem_ball, dist_eq_norm] at hζ
    have h1 := (abs_im_le_norm (ζ - ζ₀)).trans_lt hζ
    rw [sub_im] at h1
    linarith [(abs_lt.1 h1).1]
  have hdist : ∀ ζ ∈ ball ζ₀ r, ∀ ξ, r ≤ ‖ζ - conj (graphPt g ξ)‖ := fun ζ hζ ξ ↦ by
    have := im_add_le_norm_sub_conj g ζ ξ
    have := hg.nonneg ξ
    have := hball ζ hζ
    linarith
  have hsub : ∀ ξ ∈ uIoc 0 b, ξ ∈ Ioc 0 b := fun ξ hξ ↦ by rwa [uIoc_of_le hb.le] at hξ
  have hmeas : ∀ ζ ∈ ball ζ₀ r, AEStronglyMeasurable (fun ξ ↦ N ξ / (ζ - conj (graphPt g ξ)))
      (volume.restrict (uIoc 0 b)) := fun ζ hζ ↦ by
    have h1 := intervalIntegrable_reflected hg h (hr0.trans (hball ζ hζ))
    rw [uIoc_of_le hb.le]
    exact h1.1.aestronglyMeasurable
  have hF' : AEStronglyMeasurable (fun ξ ↦ -N ξ / (ζ₀ - conj (graphPt g ξ)) ^ 2)
      (volume.restrict (uIoc 0 b)) := by
    have h1 := (hmeas ζ₀ (mem_ball_self hr0)).neg
    have h2 : Continuous fun ξ ↦ (ζ₀ - conj (graphPt g ξ))⁻¹ := by
      have hc := hg.contDiff.continuous
      refine Continuous.inv₀ (by unfold graphPt; fun_prop) fun ξ ↦ ?_
      exact norm_pos_iff.1 (hr0.trans_le (hdist ζ₀ (mem_ball_self hr0) ξ))
    refine (h1.mul h2.aestronglyMeasurable).congr (ae_of_all _ fun ξ ↦ ?_)
    simp only [Pi.neg_apply, Pi.mul_apply]
    rw [sq, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
    ring
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (𝕜 := ℂ) (μ := volume) (a := 0) (b := b) (x₀ := ζ₀) (s := ball ζ₀ r)
    (F := fun ζ ξ ↦ N ξ / (ζ - conj (graphPt g ξ)))
    (F' := fun ζ ξ ↦ -N ξ / (ζ - conj (graphPt g ξ)) ^ 2)
    (bound := fun _ ↦ M * (1 + L) / r ^ 2) (ball_mem_nhds ζ₀ hr0)
    (by filter_upwards [ball_mem_nhds ζ₀ hr0] with ζ hζ using hmeas ζ hζ)
    (intervalIntegrable_reflected hg h hζ₀) hF'
    (ae_of_all _ fun ξ hξ ζ hζ ↦ by
      have hξ' := hsub ξ hξ
      have h1 := norm_reflected_numerator_le hg hM hξ'.1
        (hL ξ ⟨by linarith [hξ'.1], hξ'.2⟩)
      rw [norm_div, norm_neg, norm_pow]
      exact div_le_div₀ (by positivity) h1 (pow_pos hr0 2)
        (pow_le_pow_left₀ hr0.le (hdist ζ hζ ξ) 2))
    intervalIntegrable_const
    (ae_of_all _ fun ξ _ ζ hζ ↦ by
      have h1 : ζ - conj (graphPt g ξ) ≠ 0 := norm_pos_iff.1 (hr0.trans_le (hdist ζ hζ ξ))
      have h2 := (((hasDerivAt_id ζ).sub_const (conj (graphPt g ξ))).inv h1).const_mul (N ξ)
      simp only [id_eq] at h2
      have h3 : N ξ * (-1 / (ζ - conj (graphPt g ξ)) ^ 2) =
          -N ξ / (ζ - conj (graphPt g ξ)) ^ 2 := by ring
      rw [h3] at h2
      exact h2)
  exact key.2.differentiableAt

/-- For every constant `c`, the function of Section 1.7 solves `∂̄u = f ∂̄χ` in `ℂ⁺`. -/
theorem isWeakDbarSol_corridorSolution (hg : IsCorridorProfile g ε)
    (h : CorridorData S₁ S₂ f g μ b χ₁) (c : ℂ) :
    let ρ : ℂ → ℂ := fun z ↦ f z * dbar (cplx fun z ↦ corridorCutoff g μ z * χ₁ z) z
    IsWeakDbarSol upperHalfPlaneSet (corridorSolution c f ρ g b) ρ := by
  intro ρ
  have h1 := isWeakDbarSol_cauchyTransform (integrable_density hg h).1 upperHalfPlaneSet
  have h2 := ((differentiableOn_reflectedIntegral hg h).const_mul
    (c / (2 * π * I))).isWeakDbarSol_zero isOpen_upperHalfPlaneSet
  refine (h1.add h2).congr isOpen_upperHalfPlaneSet.measurableSet (fun z _ ↦ rfl) fun z hz ↦ ?_
  rw [Pi.add_apply, Pi.zero_apply, add_zero, indicator_of_mem hz]
  rfl

/-- **Section 1.7, corrected.** The function of Section 1.7 with the coefficient `1 / 2πi` in front
of the contour integral (instead of `μ / 2πi`) is bounded in `ℂ⁺` by `K sup |f|`, where `K` does not
depend on `f` nor on the sets. -/
theorem exists_norm_corridorSolution_le (hg : IsCorridorProfile g ε) (μ b : ℝ) (χ₁ : ℂ → ℝ) :
    ∃ K : ℝ, ∀ (S₁ S₂ : Set ℂ) (f : ℂ → ℂ) (M : ℝ), CorridorData S₁ S₂ f g μ b χ₁ →
      (∀ z ∈ upperHalfPlaneSet, ‖f z‖ ≤ M) →
      let ρ : ℂ → ℂ := fun z ↦ f z * dbar (cplx fun z ↦ corridorCutoff g μ z * χ₁ z) z
      ∀ ζ ∈ upperHalfPlaneSet, ‖corridorSolution 1 f ρ g b ζ‖ ≤ K * M := by
  by_cases hex : ∃ (S₁ S₂ : Set ℂ) (f : ℂ → ℂ), CorridorData S₁ S₂ f g μ b χ₁
  swap
  · exact ⟨0, fun S₁ S₂ f M h ↦ absurd ⟨S₁, S₂, f, h⟩ hex⟩
  obtain ⟨_, _, _, h₀⟩ := hex
  have hμ := h₀.mu_pos
  have hb := h₀.b_pos
  obtain ⟨C, hC⟩ := exists_norm_main_le hg hμ hb
  obtain ⟨A, R, hA0, hA⟩ := exists_error_bound hg hμ hb h₀.contDiff h₀.hasCompactSupport
  set V := 2 * π + (volume (closedBall (0 : ℂ) R)).toReal with hV
  refine ⟨C + π⁻¹ * (A * V), fun S₁ S₂ f M h hf ↦ ?_⟩
  intro ρ ζ hζ
  have hM0 : 0 ≤ M := nonneg_of_norm_le hf
  obtain ⟨L, hL0, hL, -⟩ := hg.exists_lipschitz b
  have hLb : ∀ t ∈ Icc 0 b, |deriv g t| ≤ L := fun t ht ↦ hL t ⟨by linarith [ht.1], ht.2⟩
  obtain ⟨hbd, hsupp⟩ := hA S₁ S₂ f M h hf
  set e : ℂ → ℂ := fun z ↦ upperHalfPlaneSet.indicator (density f g μ χ₁) z -
    mainDensity f g μ b z with he
  have hem : AEStronglyMeasurable e volume :=
    (aestronglyMeasurable_indicator_density h.aestronglyMeasurable).sub
      (aestronglyMeasurable_mainDensity hg μ b h.aestronglyMeasurable)
  obtain ⟨hei, hele⟩ := integrable_and_norm_integral_le (mul_nonneg hM0 hA0) hem hbd hsupp ζ
  have h1 := integrable_sub_inv_mul_mainDensity hg hμ hb.le hLb hL0 h.aestronglyMeasurable
    hf hM0 hζ
  have hsplit : TauCeti.cauchyTransform (upperHalfPlaneSet.indicator ρ) ζ =
      TauCeti.cauchyTransform (mainDensity f g μ b) ζ + (π : ℂ)⁻¹ * ∫ z, (ζ - z)⁻¹ * e z := by
    rw [TauCeti.cauchyTransform_apply, TauCeti.cauchyTransform_apply]
    simp only [smul_eq_mul]
    rw [← mul_add, ← integral_add h1 hei]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    change (ζ - z)⁻¹ * upperHalfPlaneSet.indicator (density f g μ χ₁) z = _
    simp only [he]
    ring
  have h2 : corridorSolution 1 f ρ g b ζ = (TauCeti.cauchyTransform (mainDensity f g μ b) ζ +
      (2 * π * I)⁻¹ * reflectedIntegral f g b ζ) + (π : ℂ)⁻¹ * ∫ z, (ζ - z)⁻¹ * e z := by
    rw [corridorSolution, hsplit, one_div]
    ring
  rw [h2, add_mul]
  refine (norm_add_le _ _).trans (add_le_add (hC S₁ S₂ f χ₁ M h hf ζ hζ) ?_)
  rw [norm_mul, norm_inv, norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  refine (mul_le_mul_of_nonneg_left hele (inv_nonneg.2 Real.pi_pos.le)).trans_eq ?_
  rw [hV]
  ring

/-! ### The splitting operator and the printed formula -/

/-- The function of Section 1.7 is continuous in the upper half-plane. -/
private theorem continuousOn_corridorSolution (hg : IsCorridorProfile g ε)
    (h : CorridorData S₁ S₂ f g μ b χ₁) (c : ℂ) :
    ContinuousOn (corridorSolution c f (density f g μ χ₁) g b) upperHalfPlaneSet := by
  refine ContinuousOn.add ?_ (continuousOn_const.mul
    (differentiableOn_reflectedIntegral hg h).continuousOn)
  intro ζ₀ (hζ₀ : 0 < ζ₀.im)
  refine ContinuousAt.continuousWithinAt ?_
  have hμ := h.mu_pos
  have hb := h.b_pos
  obtain ⟨M, hM⟩ := h.exists_bound
  have hM0 : 0 ≤ M := nonneg_of_norm_le hM
  obtain ⟨L, hL0, hL, -⟩ := hg.exists_lipschitz b
  have hLb : ∀ t ∈ Icc 0 b, |deriv g t| ≤ L := fun t ht ↦ hL t ⟨by linarith [ht.1], ht.2⟩
  obtain ⟨A, R, hA0, hA⟩ := exists_error_bound hg hμ hb h.contDiff h.hasCompactSupport
  obtain ⟨hbd, -⟩ := hA S₁ S₂ f M h hM
  obtain ⟨hFi, hFk⟩ := integrable_density hg h
  set F := upperHalfPlaneSet.indicator (density f g μ χ₁)
  set r := ζ₀.im / 2 with hr
  have hr0 : 0 < r := half_pos hζ₀
  set F₁ := (ball ζ₀ r).indicator F with hF₁
  set F₂ := (ball ζ₀ r)ᶜ.indicator F
  set K := (1 + (1 + μ) * L) / (2 * μ) with hK
  have hK0 : 0 ≤ K := by positivity
  set B := M * K * (1 + μ) / r + M * A
  have hF₁b : ∀ᵐ z, ‖F₁ z‖ ≤ B := by
    filter_upwards [hbd] with z hz
    by_cases hzb : z ∈ ball ζ₀ r
    swap
    · rw [hF₁, indicator_of_notMem hzb, norm_zero]
      positivity
    rw [hF₁, indicator_of_mem hzb]
    have h1 : ‖mainDensity f g μ b z‖ ≤ M * K * (1 + μ) / r := by
      by_cases hzR : z ∈ corridorSet g μ b
      swap
      · rw [mainDensity, indicator_of_notMem hzR, norm_zero]
        positivity
      have hg0 := hg.pos _ hzR.1.1
      refine (norm_mainDensity_le hg hμ hLb hM hzR).trans ?_
      rw [← hK, div_le_div_iff₀ hg0 hr0, mul_assoc (M * K)]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hM0 hK0)
      rw [mem_ball, dist_eq_norm, norm_sub_rev] at hzb
      have h2 := (le_abs_self _).trans ((abs_im_le_norm (ζ₀ - z)).trans hzb.le)
      rw [sub_im] at h2
      have h3 := hzR.2.2
      linarith
    have h4 := norm_le_norm_add_norm_sub' (F z) (mainDensity f g μ b z)
    exact h4.trans (add_le_add h1 hz)
  have hF₁i : Integrable F₁ := hFi.indicator measurableSet_ball
  have hF₂i : Integrable F₂ := hFi.indicator measurableSet_ball.compl
  have hc₁ : Continuous (TauCeti.cauchyTransform F₁) :=
    TauCeti.continuous_cauchyTransform_of_norm_le (c := ζ₀) (r := r) hF₁i.aestronglyMeasurable
      (support_indicator_subset.trans ball_subset_closedBall) hF₁b
  have hc₂ : ContinuousAt (TauCeti.cauchyTransform F₂) ζ₀ := by
    have h1 : ζ₀ ∉ tsupport F₂ := by
      have h2 : tsupport F₂ ⊆ (ball ζ₀ r)ᶜ :=
        closure_minimal support_indicator_subset isOpen_ball.isClosed_compl
      exact fun hc' ↦ h2 hc' (mem_ball_self hr0)
    exact (TauCeti.hasDerivAt_cauchyTransform_of_notMem_tsupport hF₂i h1).continuousAt
  refine (hc₁.continuousAt.add hc₂).congr ?_
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hζ₀]
    with w (hw : 0 < w.im)
  have h1 : ∀ s : Set ℂ, MeasurableSet s →
      Integrable fun z ↦ (w - z)⁻¹ * s.indicator F z := fun s hs ↦ by
    refine ((hFk w hw).indicator hs).congr (ae_of_all _ fun z ↦ ?_)
    exact indicator_mul_right s (fun z ↦ (w - z)⁻¹) F
  simp only [Pi.add_apply, TauCeti.cauchyTransform_apply, smul_eq_mul]
  rw [← mul_add, ← integral_add (h1 _ measurableSet_ball) (h1 _ measurableSet_ball.compl)]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  simp only [← mul_add, indicator_self_add_compl_apply]

/-- `χ₀` is Lipschitz near each point of the upper half-plane. -/
private theorem exists_lipschitzOnWith_corridorCutoff (hg : IsCorridorProfile g ε) {μ : ℝ}
    (hμ : 0 < μ) {z : ℂ} (hzH : z ∈ upperHalfPlaneSet) :
    ∃ K, ∃ t ∈ 𝓝 z, LipschitzOnWith K (corridorCutoff g μ) t := by
    set B := |z.re| + 1 with hB
    obtain ⟨L, hL0, -, hL⟩ := hg.exists_lipschitz B
    have hB0 : -B ≤ B := by
      have := abs_nonneg z.re
      linarith
    set gB : ℝ → ℝ := fun t ↦ g (max (-B) (min t B)) with hgB
    have hcl : ∀ t, max (-B) (min t B) ∈ Icc (-B) B := fun t ↦
      ⟨le_max_left _ _, max_le hB0 (min_le_right _ _)⟩
    have hgBL : LipschitzWith ⟨L, hL0⟩ gB := by
      refine LipschitzWith.of_dist_le_mul fun s t ↦ ?_
      rw [Real.dist_eq, Real.dist_eq]
      refine (hL _ (hcl s) _ (hcl t)).trans (mul_le_mul_of_nonneg_left ?_ hL0)
      have h3 := ((LipschitzWith.id.min_const B).const_max (-B)).dist_le_mul s t
      simpa [Real.dist_eq] using h3
    obtain ⟨K, t, ht, h3⟩ := locallyLipschitzOn_corridorCutoff hμ (fun t ↦ hg.nonneg _)
      hgBL hzH
    rw [isOpen_upperHalfPlaneSet.nhdsWithin_eq hzH] at ht
    have h4 : {w : ℂ | |w.re| < B} ∈ 𝓝 z :=
      (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by
        change |z.re| < B
        rw [hB]
        exact lt_add_one _)
    refine ⟨K, t ∩ {w : ℂ | |w.re| < B}, inter_mem ht h4, ?_⟩
    have h5 : EqOn (corridorCutoff g μ) (corridorCutoff gB μ) (t ∩ {w : ℂ | |w.re| < B}) := by
      intro w hw
      have h6 : |w.re| < B := hw.2
      have h7 : gB w.re = g w.re := by
        have h8 := abs_lt.1 h6
        simp only [hgB, min_eq_left h8.2.le, max_eq_right h8.1.le]
      simp only [corridorCutoff, h7]
    intro x hx y hy
    rw [h5 hx, h5 hy]
    exact h3 hx.1 hy.1

/-- A function with `∂̄`-data cancelling the one of the function of Section 1.7 gives an analytic
function. -/
private theorem differentiableOn_sub_corridorSolution (hg : IsCorridorProfile g ε)
    (h : CorridorData S₁ S₂ f g μ b χ₁) (hf0 : ∀ z ∉ upperHalfPlaneSet \ (S₁ ∪ S₂), f z = 0)
    {O : Set ℂ} (hO : IsOpen O) (hOH : O ⊆ upperHalfPlaneSet) (p q : ℂ)
    (hzero : ∀ z ∈ O, z ∉ upperHalfPlaneSet \ (S₁ ∪ S₂) →
      ∀ᶠ w in 𝓝 z, p + q * ((corridorCutoff g μ w * χ₁ w : ℝ) : ℂ) = 0) :
    DifferentiableOn ℂ (fun z ↦ f z * (p + q * ((corridorCutoff g μ z * χ₁ z : ℝ) : ℂ)) -
      q * corridorSolution 1 f (density f g μ χ₁) g b z) O := by
  have hμ := h.mu_pos
  have hU := isOpen_upperHalfPlane_diff h.relClosed₁ h.relClosed₂
  set χ : ℂ → ℝ := fun z ↦ corridorCutoff g μ z * χ₁ z with hχ
  set F₁ : ℂ → ℂ := fun z ↦ f z * (p + q * (χ z : ℂ)) with hF₁
  have hF₁0 : ∀ z ∈ O, z ∉ upperHalfPlaneSet \ (S₁ ∪ S₂) → F₁ =ᶠ[𝓝 z] fun _ ↦ 0 := by
    intro z hz hzU
    filter_upwards [hzero z hz hzU] with w hw
    simp only [hF₁, hχ, hw, mul_zero]
  have hlip : LocallyLipschitzOn O F₁ := by
    intro z hz
    by_cases hzU : z ∈ upperHalfPlaneSet \ (S₁ ∪ S₂)
    swap
    · refine ⟨0, _, mem_nhdsWithin_of_mem_nhds (hF₁0 z hz hzU), ?_⟩
      intro x (hx : F₁ x = 0) y (hy : F₁ y = 0)
      simp [hx, hy]
    have hzH : z ∈ upperHalfPlaneSet := hOH hz
    have hf1 : ContDiffAt ℝ 1 f z :=
      (((h.differentiableOn.contDiffOn hU).contDiffAt (hU.mem_nhds hzU)).restrict_scalars ℝ)
    obtain ⟨K₁, t₁, ht₁, h1⟩ := hf1.exists_lipschitzOnWith
    obtain ⟨K₂, t₂, ht₂, h2⟩ := exists_lipschitzOnWith_corridorCutoff hg hμ hzH
    obtain ⟨K₃, t₃, ht₃, h3⟩ := h.contDiff.contDiffAt.exists_lipschitzOnWith (x := z)
    set Ψ : ℂ × ℝ × ℝ → ℂ := fun v ↦ v.1 * (p + q * ((v.2.1 * v.2.2 : ℝ) : ℂ))
    set G : ℂ → ℂ × ℝ × ℝ := fun w ↦ (f w, corridorCutoff g μ w, χ₁ w)
    have hΨc : ContDiff ℝ 1 Ψ := by
      have h4 : ContDiff ℝ 1 fun v : ℂ × ℝ × ℝ ↦ ((v.2.1 * v.2.2 : ℝ) : ℂ) :=
        ofRealCLM.contDiff.comp ((contDiff_fst.comp contDiff_snd).mul
          (contDiff_snd.comp contDiff_snd))
      exact contDiff_fst.mul (contDiff_const.add (contDiff_const.mul h4))
    obtain ⟨K₄, t₄, ht₄, h4⟩ := hΨc.contDiffAt.exists_lipschitzOnWith (x := G z)
    have hGc : ContinuousAt G z :=
      hf1.continuousAt.prodMk ((h2.continuousOn.continuousAt ht₂).prodMk
        h.contDiff.continuous.continuousAt)
    have hGl : LipschitzOnWith (max K₁ (max K₂ K₃)) G (t₁ ∩ t₂ ∩ t₃ ∩ G ⁻¹' t₄) :=
      (h1.mono (inter_subset_left.trans (inter_subset_left.trans inter_subset_left))).prodMk
        ((h2.mono (inter_subset_left.trans (inter_subset_left.trans inter_subset_right))).prodMk
          (h3.mono (inter_subset_left.trans inter_subset_right)))
    refine ⟨K₄ * max K₁ (max K₂ K₃), t₁ ∩ t₂ ∩ t₃ ∩ G ⁻¹' t₄, mem_nhdsWithin_of_mem_nhds
      (inter_mem (inter_mem (inter_mem ht₁ ht₂) ht₃) (hGc.preimage_mem_nhds ht₄)), ?_⟩
    exact h4.comp hGl fun w hw ↦ hw.2
  have hsol := isWeakDbarSol_corridorSolution hg h 1
  have h1 := (isWeakDbarSol_dbar_of_locallyLipschitzOn hO hlip).sub
    ((IsWeakDbarSol.mono hsol hOH).const_mul q)
  have hae : (dbar F₁ - fun z ↦ q * density f g μ χ₁ z) =ᵐ[volume.restrict O] 0 := by
    refine (ae_restrict_iff' hO.measurableSet).2 ?_
    filter_upwards [ae_off_graphs hg μ b] with z hz hzO
    rw [Pi.sub_apply, Pi.zero_apply, sub_eq_zero]
    by_cases hzU : z ∈ upperHalfPlaneSet \ (S₁ ∪ S₂)
    swap
    · rw [dbar_congr (hF₁0 z hzO hzU), dbar_const, density, hf0 z hzU, zero_mul, mul_zero]
    have hfd : DifferentiableAt ℂ f z :=
      (h.differentiableOn z hzU).differentiableAt (hU.mem_nhds hzU)
    have hχd : DifferentiableAt ℝ (cplx χ) z :=
      differentiableAt_cutoff hg hμ h.contDiff hz.1 hz.2.1
    have h2 : F₁ = fun w ↦ f w * (p + q * cplx χ w) := by
      funext w
      simp only [hF₁, cplx_apply]
    rw [h2, dbar_mul (g := fun w ↦ p + q * cplx χ w) (hfd.restrictScalars ℝ)
      ((differentiableAt_const p).add (hχd.const_mul q)),
      dbar_eq_zero_of_differentiableAt hfd, zero_mul, zero_add,
      dbar_add (differentiableAt_const p) (hχd.const_mul q), dbar_const, zero_add,
      dbar_const_mul, density]
    ring
  have h3 := h1.congr_ae (Filter.EventuallyEq.refl _ _) hae
  refine h3.differentiableOn hO (hlip.continuousOn.sub (continuousOn_const.mul ?_))
  exact (continuousOn_corridorSolution hg h 1).mono hOH

/-- A family of functions that is linear in the upper half-plane, extended by zero. -/
private def indicatorLinearMap {V : Type*} [AddCommGroup V] [Module ℂ V] (v : V → ℂ → ℂ)
    (hadd : ∀ f₁ f₂, ∀ z ∈ upperHalfPlaneSet, v (f₁ + f₂) z = v f₁ z + v f₂ z)
    (hsmul : ∀ (a : ℂ) f z, v (a • f) z = a * v f z) : V →ₗ[ℂ] ℂ → ℂ where
  toFun f := upperHalfPlaneSet.indicator (v f)
  map_add' f₁ f₂ := by
    funext z
    by_cases hz : z ∈ upperHalfPlaneSet
    · simp only [Pi.add_apply, indicator_of_mem hz, hadd f₁ f₂ z hz]
    · simp only [Pi.add_apply, indicator_of_notMem hz, add_zero]
  map_smul' a f := by
    funext z
    by_cases hz : z ∈ upperHalfPlaneSet
    · simp only [Pi.smul_apply, indicator_of_mem hz, hsmul, smul_eq_mul, RingHom.id_apply]
    · simp only [Pi.smul_apply, indicator_of_notMem hz, smul_zero]

/-- A smooth cutoff function equal to `1` near bounded sets `S₁`, `S₂` and near the corridor over
`(0, 1)`. -/
private theorem exists_cutoff_one (hg : IsCorridorProfile g ε) {μ : ℝ} (hμ : 0 < μ)
    (hb₁ : Bornology.IsBounded S₁) (hb₂ : Bornology.IsBounded S₂) :
    ∃ (χ₁ : ℂ → ℝ) (R : ℝ), 0 < R ∧ ContDiff ℝ 1 χ₁ ∧ HasCompactSupport χ₁ ∧
      (∀ z, χ₁ z ∈ Icc (0 : ℝ) 1) ∧ (∀ z ∈ ball (0 : ℂ) R, χ₁ z = 1) ∧
      ∀ z ∈ S₁ ∪ S₂ ∪ corridorSet g μ 1, z ∈ ball (0 : ℂ) R := by
  obtain ⟨L, hL0, -, hL⟩ := hg.exists_lipschitz 1
  have hcor : Bornology.IsBounded (corridorSet g μ 1) :=
    isBounded_closedBall.subset fun z hz ↦
      mem_closedBall_zero_iff.2 (norm_le_of_mem_corridorSet hg hμ.le hL0 hL hz)
  obtain ⟨R, hR⟩ := ((hb₁.union hb₂).union hcor).subset_closedBall (0 : ℂ)
  have hR1 : (0 : ℝ) < max R 0 + 1 := by positivity
  let β : ContDiffBump (0 : ℂ) := ⟨max R 0 + 1, max R 0 + 2, hR1, by linarith⟩
  refine ⟨β, max R 0 + 1, hR1, β.contDiff, β.hasCompactSupport,
    fun z ↦ ⟨β.nonneg, β.le_one⟩,
    fun z hz ↦ β.one_of_mem_closedBall (ball_subset_closedBall hz), fun z hz ↦ ?_⟩
  have h3 := mem_closedBall_zero_iff.1 (hR hz)
  rw [mem_ball_zero_iff]
  exact lt_of_le_of_lt (h3.trans (le_max_left _ _)) (lt_add_one _)

/-- The half-plane is not covered by two bounded sets. -/
private theorem nonempty_diff_of_subset_ball {R : ℝ} (hR : 0 < R)
    (h : ∀ z ∈ S₁ ∪ S₂, z ∈ ball 0 R) :
    (upperHalfPlaneSet \ (S₁ ∪ S₂)).Nonempty := by
  have h4 : ‖(((R + 1 : ℝ)) : ℂ) * I‖ = R + 1 := by
    rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg (by positivity)]
  refine ⟨((R + 1 : ℝ) : ℂ) * I, ?_, fun hc ↦ ?_⟩
  · change 0 < ((((R + 1 : ℝ)) : ℂ) * I).im
    rw [mul_I_im, ofReal_re]
    positivity
  · have h5 := mem_ball_zero_iff.1 (h _ hc)
    rw [h4] at h5
    linarith

/-- The bounds of the two parts of the splitting. -/
private theorem norm_splitting_le {a u : ℂ} {t K M : ℝ} (ha : ‖a‖ ≤ M) (hu : ‖u‖ ≤ K * M)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖a * (1 - (t : ℂ)) + u‖ ≤ (1 + K) * M ∧ ‖a * (t : ℂ) - u‖ ≤ (1 + K) * M := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans ha
  have h1 : ‖(t : ℂ)‖ ≤ 1 := by
    rw [norm_real, Real.norm_of_nonneg ht.1]
    exact ht.2
  have h2 : ‖1 - (t : ℂ)‖ ≤ 1 := by
    rw [← ofReal_one, ← ofReal_sub, norm_real, Real.norm_of_nonneg (sub_nonneg.2 ht.2)]
    linarith [ht.1]
  have h3 : ∀ v : ℂ, ‖v‖ ≤ 1 → ‖a * v‖ ≤ M := fun v hv ↦ by
    rw [norm_mul]
    exact (mul_le_mul ha hv (norm_nonneg _) hM0).trans_eq (mul_one M)
  rw [add_mul, one_mul]
  exact ⟨(norm_add_le _ _).trans (add_le_add (h3 _ h2) hu),
    (norm_sub_le _ _).trans (add_le_add (h3 _ h1) hu)⟩

/-- The extension by zero of an element of `H^∞` is admissible data. -/
private theorem corridorData_indicator {μ : ℝ} (hμ : 0 < μ) {χ₁ : ℂ → ℝ}
    (hχ : ContDiff ℝ 1 χ₁) (hχc : HasCompactSupport χ₁)
    (hone : ∀ z ∈ corridorSet g μ 1, χ₁ z = 1) (h₁ : IsRelClosed S₁ upperHalfPlaneSet)
    (h₂ : IsRelClosed S₂ upperHalfPlaneSet) (hS₁ : ∀ z ∈ S₁, z.im < g z.re)
    (hS₂ : ∀ z ∈ S₂, (1 + μ) * g z.re < z.im) {f : ℂ → ℂ}
    (hf : IsHInf f (upperHalfPlaneSet \ (S₁ ∪ S₂))) :
    CorridorData S₁ S₂ ((upperHalfPlaneSet \ (S₁ ∪ S₂)).indicator f) g μ 1 χ₁ := by
  have hU := isOpen_upperHalfPlane_diff h₁ h₂
  set U := upperHalfPlaneSet \ (S₁ ∪ S₂)
  obtain ⟨C, hC⟩ := hf.exists_bound
  have hd : DifferentiableOn ℂ (U.indicator f) U := hf.differentiableOn.congr fun z hz ↦
    indicator_of_mem hz _
  refine ⟨hμ, one_pos, hχ, hχc, fun z h3 h4 h5 ↦ hone z ⟨h3, h4, h5⟩, h₁, h₂, hS₁, hS₂, ?_,
    ⟨max C 0, fun z _ ↦ ?_⟩, hd⟩
  · exact ((aestronglyMeasurable_indicator_iff hU.measurableSet).2
      (hf.differentiableOn.continuousOn.aestronglyMeasurable hU.measurableSet)).restrict
  by_cases hz : z ∈ U
  · rw [indicator_of_mem hz]
    exact (hC z hz).trans (le_max_left _ _)
  · rw [indicator_of_notMem hz, norm_zero]
    exact le_max_right _ _

/-- The function of Section 1.7 is additive in `f`. -/
private theorem corridorSolution_add (hg : IsCorridorProfile g ε) {f₁ f₂ : ℂ → ℂ}
    (h₁ : CorridorData S₁ S₂ f₁ g μ b χ₁) (h₂ : CorridorData S₁ S₂ f₂ g μ b χ₁) (c : ℂ)
    {z : ℂ} (hz : 0 < z.im) :
    corridorSolution c (fun w ↦ f₁ w + f₂ w) (density (fun w ↦ f₁ w + f₂ w) g μ χ₁) g b z =
      corridorSolution c f₁ (density f₁ g μ χ₁) g b z +
        corridorSolution c f₂ (density f₂ g μ χ₁) g b z := by
  have hρ : upperHalfPlaneSet.indicator (density (fun w ↦ f₁ w + f₂ w) g μ χ₁) = fun w ↦
      upperHalfPlaneSet.indicator (density f₁ g μ χ₁) w +
        upperHalfPlaneSet.indicator (density f₂ g μ χ₁) w := by
    rw [← indicator_add]
    congr 1
    funext w
    simp only [density, add_mul]
  have hW : reflectedIntegral (fun w ↦ f₁ w + f₂ w) g b z =
      reflectedIntegral f₁ g b z + reflectedIntegral f₂ g b z := by
    unfold reflectedIntegral
    rw [← intervalIntegral.integral_add (intervalIntegrable_reflected hg h₁ hz)
      (intervalIntegrable_reflected hg h₂ hz)]
    refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
    simp only
    ring
  have hC : TauCeti.cauchyTransform
      (upperHalfPlaneSet.indicator (density (fun w ↦ f₁ w + f₂ w) g μ χ₁)) z =
      TauCeti.cauchyTransform (upperHalfPlaneSet.indicator (density f₁ g μ χ₁)) z +
      TauCeti.cauchyTransform (upperHalfPlaneSet.indicator (density f₂ g μ χ₁)) z := by
    simp only [TauCeti.cauchyTransform_apply, smul_eq_mul, hρ, mul_add]
    rw [integral_add ((integrable_density hg h₁).2 z hz) ((integrable_density hg h₂).2 z hz),
      mul_add]
  simp only [corridorSolution, hC, hW]
  ring

/-- The function of Section 1.7 is homogeneous in `f`. -/
private theorem corridorSolution_const_mul (a c : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    corridorSolution c (fun w ↦ a * f w) (density (fun w ↦ a * f w) g μ χ₁) g b z =
      a * corridorSolution c f (density f g μ χ₁) g b z := by
  have hρ : upperHalfPlaneSet.indicator (density (fun w ↦ a * f w) g μ χ₁) =
      a • upperHalfPlaneSet.indicator (density f g μ χ₁) := by
    funext w
    have h3 : density (fun w ↦ a * f w) g μ χ₁ = fun w ↦ a • density f g μ χ₁ w := by
      funext v
      simp only [density, smul_eq_mul, mul_assoc]
    rw [h3]
    exact indicator_const_smul_apply _ a _ w
  have hW : reflectedIntegral (fun w ↦ a * f w) g b z = a * reflectedIntegral f g b z := by
    unfold reflectedIntegral
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
    simp only
    ring
  simp only [corridorSolution, hρ, TauCeti.cauchyTransform_smul, Pi.smul_apply, smul_eq_mul, hW]
  ring

/-- `f(1 - χ) + u` is analytic off `S₁`, and `fχ - u` is analytic off `S₂`. -/
private theorem differentiableOn_splitting (hg : IsCorridorProfile g ε)
    (h : CorridorData S₁ S₂ f g μ b χ₁) (hf0 : ∀ z ∉ upperHalfPlaneSet \ (S₁ ∪ S₂), f z = 0)
    (hone : ∀ z ∈ S₂, χ₁ =ᶠ[𝓝 z] fun _ ↦ 1) :
    DifferentiableOn ℂ (fun z ↦ f z * (1 - ((corridorCutoff g μ z * χ₁ z : ℝ) : ℂ)) +
        corridorSolution 1 f (density f g μ χ₁) g b z) (upperHalfPlaneSet \ S₁) ∧
      DifferentiableOn ℂ (fun z ↦ f z * ((corridorCutoff g μ z * χ₁ z : ℝ) : ℂ) -
        corridorSolution 1 f (density f g μ χ₁) g b z) (upperHalfPlaneSet \ S₂) := by
  have hμ := h.mu_pos
  have hcg := hg.contDiff.continuous
  constructor
  · refine (differentiableOn_sub_corridorSolution hg h hf0
      (h.relClosed₁.isOpen_diff isOpen_upperHalfPlaneSet) sdiff_subset 1 (-1)
      fun z hz hzU ↦ ?_).congr fun z _ ↦ by ring
    have hz2 : z ∈ S₂ := by
      by_contra hc
      exact hzU ⟨hz.1, fun h3 ↦ h3.elim hz.2 hc⟩
    have h3 : {w : ℂ | (1 + μ) * g w.re < w.im} ∈ 𝓝 z :=
      (isOpen_lt (by fun_prop) Complex.continuous_im).mem_nhds (h.above z hz2)
    filter_upwards [h3, hone z hz2] with w hw hw1
    rw [corridorCutoff_eq_one hμ.le hg.nonneg hw, hw1]
    simp
  · refine (differentiableOn_sub_corridorSolution hg h hf0
      (h.relClosed₂.isOpen_diff isOpen_upperHalfPlaneSet) sdiff_subset 0 1
      fun z hz hzU ↦ ?_).congr fun z _ ↦ by ring
    have hz1 : z ∈ S₁ := by
      by_contra hc
      exact hzU ⟨hz.1, fun h3 ↦ h3.elim hc hz.2⟩
    filter_upwards [corridorCutoff_eventuallyEq_zero hcg μ (h.below z hz1)] with w hw
    rw [hw]
    simp

/-- **The splitting operator of Section 1.7.** If `S₁` and `S₂` are bounded and separated by the
corridor of a function `g` as above, there are linear operators `f ↦ f₁`, `f ↦ f₂` with
`f = f₁ + f₂` and `sup |f_j| ≤ K sup |f|`. -/
theorem exists_linearMap_splitting (hg : IsCorridorProfile g ε) (hμ : 0 < μ)
    (h₁ : IsRelClosed S₁ upperHalfPlaneSet) (h₂ : IsRelClosed S₂ upperHalfPlaneSet)
    (hb₁ : Bornology.IsBounded S₁) (hb₂ : Bornology.IsBounded S₂)
    (hS₁ : ∀ z ∈ S₁, z.im < g z.re) (hS₂ : ∀ z ∈ S₂, (1 + μ) * g z.re < z.im) :
    ∃ (T₁ T₂ : hInfSubmodule (upperHalfPlaneSet \ (S₁ ∪ S₂)) →ₗ[ℂ] ℂ → ℂ) (K : ℝ),
      ∀ (f : hInfSubmodule (upperHalfPlaneSet \ (S₁ ∪ S₂))) (M : ℝ),
        (∀ z ∈ upperHalfPlaneSet \ (S₁ ∪ S₂), ‖(f : ℂ → ℂ) z‖ ≤ M) →
          IsHInf (T₁ f) (upperHalfPlaneSet \ S₁) ∧ IsHInf (T₂ f) (upperHalfPlaneSet \ S₂) ∧
          (∀ z ∈ upperHalfPlaneSet \ S₁, ‖T₁ f z‖ ≤ K * M) ∧
          (∀ z ∈ upperHalfPlaneSet \ S₂, ‖T₂ f z‖ ≤ K * M) ∧
          ∀ z ∈ upperHalfPlaneSet \ (S₁ ∪ S₂), (f : ℂ → ℂ) z = T₁ f z + T₂ f z := by
  set U := upperHalfPlaneSet \ (S₁ ∪ S₂)
  obtain ⟨χ₁, R, hR0, hχd, hχc, hχ₁01, hone, hsmall⟩ := exists_cutoff_one hg hμ hb₁ hb₂
  set χ : ℂ → ℝ := fun z ↦ corridorCutoff g μ z * χ₁ z
  have hχ01 : ∀ z, χ z ∈ Icc (0 : ℝ) 1 := fun z ↦ by
    have h3 := corridorCutoff_mem_Icc hμ hg.nonneg z
    exact ⟨mul_nonneg h3.1 (hχ₁01 z).1, (mul_le_of_le_one_left (hχ₁01 z).1 h3.2).trans (hχ₁01 z).2⟩
  -- the data for `f` extended by zero
  set E : hInfSubmodule U → ℂ → ℂ := fun f ↦ U.indicator (f : ℂ → ℂ)
  have hEb : ∀ (f : hInfSubmodule U) (M : ℝ), 0 ≤ M → (∀ z ∈ U, ‖(f : ℂ → ℂ) z‖ ≤ M) →
      ∀ z, ‖E f z‖ ≤ M := fun f M hM0 hM z ↦ by
    rw [norm_indicator_eq_indicator_norm]
    exact indicator_le' hM (fun _ _ ↦ hM0) z
  have hdata : ∀ f : hInfSubmodule U, CorridorData S₁ S₂ (E f) g μ 1 χ₁ := fun f ↦
    corridorData_indicator hμ hχd hχc (fun z hz ↦ hone z (hsmall z (Or.inr hz))) h₁ h₂ hS₁ hS₂
      f.property
  set u : hInfSubmodule U → ℂ → ℂ := fun f ↦
    corridorSolution 1 (E f) (density (E f) g μ χ₁) g 1 with hu
  have hEadd : ∀ f₁ f₂, E (f₁ + f₂) = fun z ↦ E f₁ z + E f₂ z := fun f₁ f₂ ↦
    indicator_add U (f₁ : ℂ → ℂ) (f₂ : ℂ → ℂ)
  have hEsmul : ∀ (a : ℂ) f₁, E (a • f₁) = fun z ↦ a * E f₁ z := fun a f₁ ↦ by
    funext z
    exact indicator_const_smul_apply U a (f₁ : ℂ → ℂ) z
  have huadd : ∀ f₁ f₂, ∀ z ∈ upperHalfPlaneSet, u (f₁ + f₂) z = u f₁ z + u f₂ z := by
    intro f₁ f₂ z hz
    simp only [hu, hEadd]
    exact corridorSolution_add hg (hdata f₁) (hdata f₂) 1 hz
  have husmul : ∀ (a : ℂ) f₁ z, u (a • f₁) z = a * u f₁ z := by
    intro a f₁ z
    simp only [hu, hEsmul]
    exact corridorSolution_const_mul a 1 (E f₁) z
  set v₁ : hInfSubmodule U → ℂ → ℂ := fun f z ↦ E f z * (1 - (χ z : ℂ)) + u f z with hv₁
  set v₂ : hInfSubmodule U → ℂ → ℂ := fun f z ↦ E f z * (χ z : ℂ) - u f z with hv₂
  let T₁ : hInfSubmodule U →ₗ[ℂ] ℂ → ℂ := indicatorLinearMap v₁
    (fun f₁ f₂ z hz ↦ by simp only [hv₁, huadd f₁ f₂ z hz, hEadd]; ring)
    (fun a f₁ z ↦ by simp only [hv₁, husmul, hEsmul]; ring)
  let T₂ : hInfSubmodule U →ₗ[ℂ] ℂ → ℂ := indicatorLinearMap v₂
    (fun f₁ f₂ z hz ↦ by simp only [hv₂, huadd f₁ f₂ z hz, hEadd]; ring)
    (fun a f₁ z ↦ by simp only [hv₂, husmul, hEsmul]; ring)
  obtain ⟨K, hK⟩ := exists_norm_corridorSolution_le hg μ 1 χ₁
  refine ⟨T₁, T₂, 1 + K, fun f M hM ↦ ?_⟩
  have hM0 : 0 ≤ M := by
    obtain ⟨w, hw⟩ := nonempty_diff_of_subset_ball (S₁ := S₁) (S₂ := S₂) hR0
      fun z hz ↦ hsmall z (Or.inl hz)
    exact (norm_nonneg _).trans (hM w hw)
  have hule : ∀ z ∈ upperHalfPlaneSet, ‖u f z‖ ≤ K * M := fun z hz ↦
    hK S₁ S₂ (E f) M (hdata f) (fun w _ ↦ hEb f M hM0 hM w) z hz
  have hbd := fun z (hz : z ∈ upperHalfPlaneSet) ↦
    norm_splitting_le (hEb f M hM0 hM z) (hule z hz) (hχ01 z)
  have hb1 : ∀ z ∈ upperHalfPlaneSet, ‖v₁ f z‖ ≤ (1 + K) * M := fun z hz ↦ (hbd z hz).1
  have hb2 : ∀ z ∈ upperHalfPlaneSet, ‖v₂ f z‖ ≤ (1 + K) * M := fun z hz ↦ (hbd z hz).2
  have hE0 : ∀ z ∉ U, E f z = 0 := fun z hz ↦ indicator_of_notMem hz _
  obtain ⟨hd1, hd2⟩ := differentiableOn_splitting hg (hdata f) hE0 fun z hz ↦
    Filter.eventually_of_mem (isOpen_ball.mem_nhds (hsmall z (Or.inl (Or.inr hz)))) hone
  have hT1 : EqOn (T₁ f) (v₁ f) upperHalfPlaneSet := fun z hz ↦ indicator_of_mem hz _
  have hT2 : EqOn (T₂ f) (v₂ f) upperHalfPlaneSet := fun z hz ↦ indicator_of_mem hz _
  have hn1 : ∀ z ∈ upperHalfPlaneSet \ S₁, ‖T₁ f z‖ ≤ (1 + K) * M := fun z hz ↦ by
    rw [hT1 hz.1]
    exact hb1 z hz.1
  have hn2 : ∀ z ∈ upperHalfPlaneSet \ S₂, ‖T₂ f z‖ ≤ (1 + K) * M := fun z hz ↦ by
    rw [hT2 hz.1]
    exact hb2 z hz.1
  refine ⟨⟨hd1.congr (hT1.mono sdiff_subset), _, hn1⟩,
    ⟨hd2.congr (hT2.mono sdiff_subset), _, hn2⟩, hn1, hn2, fun z hz ↦ ?_⟩
  have h3 : E f z = (f : ℂ → ℂ) z := indicator_of_mem hz _
  rw [hT1 hz.1, hT2 hz.1]
  simp only [hv₁, hv₂, h3]
  ring

/-- The contour integral for `f = 1`, by the primitive `-log (ζ - z̄)`. -/
private theorem reflectedIntegral_one (hg : IsCorridorProfile g ε)
    (h : CorridorData S₁ S₂ 1 g μ b χ₁) {ζ : ℂ} (hζ : 0 < ζ.im) :
    reflectedIntegral 1 g b ζ = Complex.log ζ - Complex.log (ζ - conj (graphPt g b)) := by
  have hslit : ∀ ξ, ζ - conj (graphPt g ξ) ∈ slitPlane := fun ξ ↦ by
    refine mem_slitPlane_iff.2 (Or.inr (ne_of_gt ?_))
    have h1 : (ζ - conj (graphPt g ξ)).im = ζ.im + g ξ := by simp [graphPt]
    rw [h1]
    exact add_pos_of_pos_of_nonneg hζ (hg.nonneg ξ)
  have hd : ∀ ξ ∈ uIcc 0 b, HasDerivAt (fun ξ ↦ -Complex.log (ζ - conj (graphPt g ξ)))
      ((1 : ℂ → ℂ) (graphPt g ξ) * (1 - ((deriv g ξ : ℝ) : ℂ) * I) /
        (ζ - conj (graphPt g ξ))) ξ := by
    intro ξ _
    have h1 : HasDerivAt (fun ξ : ℝ ↦ ζ - conj (graphPt g ξ))
        (-(1 - ((deriv g ξ : ℝ) : ℂ) * I)) ξ := by
      have h2 : (fun ξ : ℝ ↦ ζ - conj (graphPt g ξ)) =
          fun ξ : ℝ ↦ ζ - ((ξ : ℂ) - (g ξ : ℂ) * I) := by
        funext t
        simp [graphPt, ← sub_eq_add_neg]
      rw [h2]
      have h3 := (hasDerivAt_id ξ).ofReal_comp.sub ((hg.hasDerivAt ξ).ofReal_comp.mul_const I)
      rw [ofReal_one] at h3
      exact h3.const_sub ζ
    have h4 := (h1.clog_real (hslit ξ)).neg
    rwa [neg_div, neg_neg, ← one_mul (1 - ((deriv g ξ : ℝ) : ℂ) * I)] at h4
  unfold reflectedIntegral
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (intervalIntegrable_reflected hg h hζ)]
  have h0 : conj (graphPt g 0) = 0 := by simp [graphPt, hg.eq_zero 0 le_rfl]
  rw [h0, sub_zero]
  ring

/-- **The formula printed in Section 1.7 is wrong unless `μ = 1`**: for `f = 1`, the function with
the coefficient `μ / 2πi` is unbounded in `ℂ⁺`. -/
theorem corridorSolution_printed_unbounded (hg : IsCorridorProfile g ε)
    (h : CorridorData S₁ S₂ 1 g μ b χ₁) (hμ : μ ≠ 1) :
    let ρ : ℂ → ℂ := fun z ↦ dbar (cplx fun z ↦ corridorCutoff g μ z * χ₁ z) z
    ¬ ∃ M : ℝ, ∀ ζ ∈ upperHalfPlaneSet, ‖corridorSolution (μ : ℂ) 1 ρ g b ζ‖ ≤ M := by
  intro ρ
  obtain ⟨K, hK⟩ := exists_norm_corridorSolution_le hg μ b χ₁
  rintro ⟨M, hM⟩
  have hb := h.b_pos
  set a : ℂ := ((μ : ℂ) - 1) / (2 * π * I) with ha
  have ha0 : a ≠ 0 := by
    have h1 : (μ : ℂ) - 1 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hμ)
    have h2 : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    exact div_ne_zero h1 (mul_ne_zero (mul_ne_zero two_ne_zero h2) I_ne_zero)
  set N := (M + K * 1) / ‖a‖ with hN
  set y := b * Real.exp (-N - 1) with hy
  have hy0 : 0 < y := mul_pos hb (Real.exp_pos _)
  set ζ : ℂ := (y : ℂ) * I with hζ
  have hζim : ζ.im = y := by simp [hζ]
  have hζ0 : 0 < ζ.im := hζim ▸ hy0
  have hW := reflectedIntegral_one hg h hζ0
  have hW1 : N + 1 ≤ ‖reflectedIntegral 1 g b ζ‖ := by
    have h1 : b ≤ ‖ζ - conj (graphPt g b)‖ := by
      have h2 := abs_re_le_norm (ζ - conj (graphPt g b))
      have h3 : (ζ - conj (graphPt g b)).re = -b := by simp [graphPt, hζ]
      rwa [h3, abs_neg, abs_of_pos hb] at h2
    have h4 : ‖ζ‖ = y := by rw [hζ, norm_mul, norm_I, mul_one, norm_real,
      Real.norm_of_nonneg hy0.le]
    have h5 : (reflectedIntegral 1 g b ζ).re ≤ -N - 1 := by
      rw [hW, sub_re, log_re, log_re, h4, hy, Real.log_mul hb.ne' (Real.exp_pos _).ne',
        Real.log_exp]
      have := Real.log_le_log hb h1
      linarith
    have h6 := (neg_le_abs _).trans (abs_re_le_norm (reflectedIntegral 1 g b ζ))
    linarith
  have h1 := hM ζ hζ0
  have h2 := hK S₁ S₂ 1 1 h (fun _ _ ↦ by simp) ζ hζ0
  have hρ : (fun z ↦ (1 : ℂ → ℂ) z * dbar (cplx fun z ↦ corridorCutoff g μ z * χ₁ z) z) = ρ := by
    funext z
    simp only [Pi.one_apply, one_mul, ρ]
  simp only [hρ] at h2
  have h3 : corridorSolution (μ : ℂ) 1 ρ g b ζ =
      corridorSolution 1 1 ρ g b ζ + a * reflectedIntegral 1 g b ζ := by
    simp only [corridorSolution, ha]
    ring
  have h4 : ‖a * reflectedIntegral 1 g b ζ‖ ≤ M + K * 1 := by
    have h5 := norm_sub_le (corridorSolution (μ : ℂ) 1 ρ g b ζ) (corridorSolution 1 1 ρ g b ζ)
    rw [h3, add_sub_cancel_left] at h5
    rw [h3] at h1
    exact h5.trans (add_le_add h1 h2)
  have h6 : ‖reflectedIntegral 1 g b ζ‖ ≤ N := by
    rw [hN, le_div_iff₀ (norm_pos_iff.2 ha0), mul_comm, ← norm_mul]
    exact h4
  linarith

end SepSing
