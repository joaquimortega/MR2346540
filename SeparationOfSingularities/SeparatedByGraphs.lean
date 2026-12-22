/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import SeparationOfSingularities.Reduction
public import SeparationOfSingularities.Corridor
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.Rademacher
import SeparationOfSingularities.Jones

/-!
# Pairs separated by graphs (Theorems 3 and 4, Section 1.4)

Theorem 4 is proved for relatively closed subsets of an open set `O ⊆ ℂ⁺`; in the paper they are
relatively closed in `ℂ⁺`.

## Main results

* `theorem3`: a pair separated by a suitable cutoff function is a bs-pair.
* `theorem4`: a pair separated by the corridor of a Lipschitz function is a bs-pair.
* `isBSPair_of_graphs`, `example1`, `example2`, `example3`.
-/

public section

open Complex Set MeasureTheory Metric Filter Topology UpperHalfPlane
open AnalysisToolkit
open scoped ENNReal Real NNReal

namespace SepSing

variable {O S₁ S₂ U₁ U₂ : Set ℂ}

/-- The truncation `max 0 (min 1 χ)` of a locally Lipschitz function is locally Lipschitz. -/
private theorem locallyLipschitzOn_truncate {s : Set ℂ} {χ : ℂ → ℝ}
    (h : LocallyLipschitzOn s χ) : LocallyLipschitzOn s fun w ↦ max 0 (min 1 (χ w)) := by
  have hclamp : LipschitzWith 1 fun x : ℝ ↦ max 0 (min 1 x) :=
    (LipschitzWith.id.const_min 1).const_max 0
  intro x hx
  obtain ⟨K, t, ht, hK⟩ := h hx
  exact ⟨1 * K, t, ht, hclamp.comp_lipschitzOnWith hK⟩

/-- Truncation does not increase the gradient, at the points of continuity. -/
private theorem norm_fderiv_truncate_le {χ : ℂ → ℝ} {z : ℂ} (hc : ContinuousAt χ z) :
    ‖fderiv ℝ (fun w ↦ max 0 (min 1 (χ w))) z‖ ≤ ‖fderiv ℝ χ z‖ := by
  rcases lt_or_ge 0 (χ z) with h0 | h0
  · rcases lt_or_ge (χ z) 1 with h1 | h1
    · have : (fun w ↦ max 0 (min 1 (χ w))) =ᶠ[𝓝 z] χ := by
        filter_upwards [hc.eventually_lt_const h1, hc.eventually_const_lt h0] with w a b
        simp [a.le, b.le]
      rw [this.fderiv_eq]
    · have : IsLocalMax (fun w ↦ max 0 (min 1 (χ w))) z := by
        refine Eventually.of_forall fun w ↦ ?_
        simp [h1]
      rw [this.fderiv_eq_zero, norm_zero]
      exact norm_nonneg _
  · have : IsLocalMin (fun w ↦ max 0 (min 1 (χ w))) z := by
      refine Eventually.of_forall fun w ↦ ?_
      simp [h0]
    rw [this.fderiv_eq_zero, norm_zero]
    exact norm_nonneg _

/-- The `∂̄`-problem of the proof of Theorem 3: if `f ∈ H^∞(D)` and `χ` satisfies (a), (b) and
`∇χ = 0` for large `|z|`, then `∂̄u = f ∂̄χ` (with `f` extended by `0`) has a bounded solution. -/
private theorem exists_bounded_solution_indicator {D : Set ℂ} (hD : IsOpen D) {f : ℂ → ℂ}
    (hf : IsHInf f D) {χ : ℂ → ℝ}
    (ha : IsCarlesonHalfPlane
      ((volume.restrict upperHalfPlaneSet).withDensity fun z ↦ ‖fderiv ℝ χ z‖ₑ))
    (hb : ∃ C : ℝ, ∀ᵐ z ∂volume.restrict upperHalfPlaneSet, ‖fderiv ℝ χ z‖ ≤ C / z.im)
    {R : ℝ} (hR : ∀ z ∈ upperHalfPlaneSet, R < ‖z‖ → fderiv ℝ χ z = 0) :
    ∃ u : ℂ → ℂ, IsWeakDbarSol upperHalfPlaneSet u
        (fun z ↦ D.indicator f z * dbar (cplx χ) z) ∧
      ∃ M : ℝ, ∀ z ∈ upperHalfPlaneSet, ‖u z‖ ≤ M := by
  have hH : IsOpen upperHalfPlaneSet := isOpen_upperHalfPlaneSet
  set ρ : ℂ → ℂ := fun z ↦ D.indicator f z * dbar (cplx χ) z with hρ
  obtain ⟨A, hA⟩ := hf.exists_bound
  set A' := max A 0
  have hA' : 0 ≤ A' := le_max_right _ _
  have hbound : ∀ z, ‖ρ z‖ ≤ A' * ‖fderiv ℝ χ z‖ := by
    intro z
    have h1 : ‖D.indicator f z‖ ≤ A' := by
      by_cases h : z ∈ D
      · rw [indicator_of_mem h]; exact (hA z h).trans (le_max_left _ _)
      · rwa [indicator_of_notMem h, norm_zero]
    have h2 : ‖dbar (cplx χ) z‖ ≤ ‖fderiv ℝ χ z‖ := by
      have h3 := two_mul_norm_dbar_cplx χ z
      linarith [norm_nonneg (dbar (cplx χ) z)]
    rw [hρ, norm_mul]
    exact mul_le_mul h1 h2 (norm_nonneg _) hA'
  have hρm : AEStronglyMeasurable ρ (volume.restrict upperHalfPlaneSet) := by
    refine AEStronglyMeasurable.mul ?_ ?_
    · exact ((aestronglyMeasurable_indicator_iff hD.measurableSet).2
        (hf.differentiableOn.continuousOn.aestronglyMeasurable hD.measurableSet)).restrict
    · refine Measurable.aestronglyMeasurable ?_
      unfold dbar
      exact measurable_const.mul ((measurable_fderiv_apply_const ℝ (cplx χ) 1).add
        (measurable_const.mul (measurable_fderiv_apply_const ℝ (cplx χ) I)))
  have haρ : IsCarlesonHalfPlane
      ((volume.restrict upperHalfPlaneSet).withDensity fun z ↦ ‖ρ z‖ₑ) := by
    refine (ha.smul (c := ENNReal.ofReal A') ENNReal.ofReal_ne_top).mono ?_
    rw [← withDensity_smul _ (measurable_fderiv ℝ χ).eNorm]
    refine withDensity_mono (ae_of_all _ fun z ↦ ?_)
    dsimp only
    rw [Pi.smul_apply, smul_eq_mul, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hA']
    exact ENNReal.ofReal_le_ofReal (hbound z)
  have hρ0 : ∀ z ∈ upperHalfPlaneSet, R < ‖z‖ → ρ z = 0 := by
    intro z hz hzR
    have h := hbound z
    rw [hR z hz hzR, norm_zero, mul_zero] at h
    exact norm_le_zero_iff.1 h
  have hρi : IntegrableOn ρ upperHalfPlaneSet := by
    refine ⟨hρm, ?_⟩
    have hfin := haρ.measure_inter_ball_lt_top (R + 1)
    have hm : MeasurableSet (upperHalfPlaneSet ∩ ball (0 : ℂ) (R + 1)) :=
      hH.measurableSet.inter measurableSet_ball
    rw [withDensity_apply _ hm, Measure.restrict_restrict_of_subset inter_subset_left] at hfin
    rw [hasFiniteIntegral_iff_eNorm]
    refine lt_of_eq_of_lt ?_ hfin
    rw [← lintegral_indicator hH.measurableSet, ← lintegral_indicator hm]
    refine lintegral_congr fun z ↦ ?_
    by_cases hz : z ∈ upperHalfPlaneSet
    · by_cases h : z ∈ ball (0 : ℂ) (R + 1)
      · rw [indicator_of_mem hz, indicator_of_mem (mem_inter hz h)]
      · rw [mem_ball_zero_iff, not_lt] at h
        have h0 := hρ0 z hz (by linarith)
        simp [indicator, h0]
    · have hz' : z ∉ upperHalfPlaneSet ∩ ball (0 : ℂ) (R + 1) := fun h ↦ hz h.1
      rw [indicator_of_notMem hz, indicator_of_notMem hz']
  have hbρ : ∃ C : ℝ, ∀ᵐ z ∂volume.restrict upperHalfPlaneSet, ‖ρ z‖ * z.im ≤ C := by
    obtain ⟨C, hC⟩ := hb
    refine ⟨A' * C, ?_⟩
    filter_upwards [hC, ae_restrict_mem hH.measurableSet] with z hz (hzH : 0 < z.im)
    calc ‖ρ z‖ * z.im ≤ A' * ‖fderiv ℝ χ z‖ * z.im := by
          gcongr; exact hbound z
      _ ≤ A' * C := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left ((le_div_iff₀ hzH).1 hz) hA'
  exact theorem2 hρi haρ hbρ

/-- **Theorem 3.** Let `S₁`, `S₂` be relatively closed subsets of the open set `O ⊆ ℂ⁺`. Suppose
that there is a locally Lipschitz real function `χ` in `ℂ⁺` with `χ = 0` near `S₁` and `χ = 1` near
`S₂`, vanishing for `|z| > R`, such that `|∇χ| dA` is a Carleson measure in `ℂ⁺` and
`|∇χ(ζ)| ≤ C / Im ζ` for almost all `ζ`. Then `(S₁, S₂)` is a bs-pair in `O`. -/
theorem theorem3 (hO : IsOpen O) (hOC : O ⊆ upperHalfPlaneSet) (h₁ : IsRelClosed S₁ O)
    (h₂ : IsRelClosed S₂ O) {χ : ℂ → ℝ} (hχ : LocallyLipschitzOn upperHalfPlaneSet χ)
    (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (hSU₁ : S₁ ⊆ U₁) (hSU₂ : S₂ ⊆ U₂)
    (hχ₁ : ∀ z ∈ O ∩ U₁, χ z = 0) (hχ₂ : ∀ z ∈ O ∩ U₂, χ z = 1)
    {R : ℝ} (hR : ∀ z ∈ upperHalfPlaneSet, R < ‖z‖ → χ z = 0)
    (ha : IsCarlesonHalfPlane
      ((volume.restrict upperHalfPlaneSet).withDensity fun z ↦ ‖fderiv ℝ χ z‖ₑ))
    (hb : ∃ C : ℝ, ∀ᵐ z ∂volume.restrict upperHalfPlaneSet, ‖fderiv ℝ χ z‖ ≤ C / z.im) :
    IsBSPair O S₁ S₂ := by
  have hH : IsOpen upperHalfPlaneSet := isOpen_upperHalfPlaneSet
  set χ' : ℂ → ℝ := fun w ↦ max 0 (min 1 (χ w)) with hχ'
  have hlip : LocallyLipschitzOn upperHalfPlaneSet χ' := locallyLipschitzOn_truncate hχ
  have hgrad : ∀ z ∈ upperHalfPlaneSet, ‖fderiv ℝ χ' z‖ ≤ ‖fderiv ℝ χ z‖ := fun z hz ↦
    norm_fderiv_truncate_le (hχ.continuousOn.continuousAt (hH.mem_nhds hz))
  refine isBSPair_of_exists_bounded_solution hO h₁ h₂ (hlip.mono hOC)
    ⟨1, fun z _ ↦ ?_⟩ hU₁ hU₂ hSU₁ hSU₂ (fun z hz ↦ ?_) (fun z hz ↦ ?_) fun f hf ↦ ?_
  · rw [hχ', abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (min_le_left _ _)
  · simp [hχ', hχ₁ z hz]
  · simp [hχ', hχ₂ z hz]
  set D : Set ℂ := O \ (S₁ ∪ S₂) with hD
  have hDo : IsOpen D := by
    rw [hD, ← sdiff_inter_sdiff]
    exact (h₁.isOpen_diff hO).inter (h₂.isOpen_diff hO)
  set ρ : ℂ → ℂ := fun z ↦ D.indicator f z * dbar (cplx χ') z
  have ha' : IsCarlesonHalfPlane
      ((volume.restrict upperHalfPlaneSet).withDensity fun z ↦ ‖fderiv ℝ χ' z‖ₑ) := by
    refine ha.mono (withDensity_mono
      ((ae_restrict_iff' hH.measurableSet).2 (ae_of_all _ fun z hz ↦ ?_)))
    dsimp only
    rw [← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hgrad z hz)
  have hb' : ∃ C : ℝ, ∀ᵐ z ∂volume.restrict upperHalfPlaneSet, ‖fderiv ℝ χ' z‖ ≤ C / z.im := by
    obtain ⟨C, hC⟩ := hb
    refine ⟨C, ?_⟩
    filter_upwards [hC, ae_restrict_mem hH.measurableSet] with z hz hzH
    exact (hgrad z hzH).trans hz
  have h0 : ∀ z ∈ upperHalfPlaneSet, R < ‖z‖ → fderiv ℝ χ' z = 0 := by
    intro z hz hzR
    have h0 : χ' =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hH.mem_nhds hz, (isOpen_lt continuous_const continuous_norm).mem_nhds hzR]
        with w hw hwR
      simp [hχ', hR w hw hwR]
    simp [h0.fderiv_eq]
  obtain ⟨u, hu, M, hM⟩ := exists_bounded_solution_indicator hDo hf ha' hb' h0
  refine ⟨u, (hu.mono hOC).congr hO.measurableSet (eqOn_refl _ _) (fun z hz ↦ ?_), M,
    ae_restrict_of_forall_mem hO.measurableSet fun z hz ↦ hM z (hOC hz)⟩
  by_cases h : z ∈ D
  · simp [indicator_of_mem h]
  have h1 : ‖dbar (cplx χ') z‖ = 0 := by
    have hS : z ∈ S₁ ∪ S₂ := by
      by_contra hS
      exact h ⟨hz, hS⟩
    have h0 : ∃ c : ℝ, χ' =ᶠ[𝓝 z] fun _ ↦ c := by
      rcases hS with hS | hS
      · refine ⟨0, ?_⟩
        filter_upwards [(hO.inter hU₁).mem_nhds ⟨hz, hSU₁ hS⟩] with w hw
        simp [hχ', hχ₁ w hw]
      · refine ⟨1, ?_⟩
        filter_upwards [(hO.inter hU₂).mem_nhds ⟨hz, hSU₂ hS⟩] with w hw
        simp [hχ', hχ₂ w hw]
    obtain ⟨c, h0⟩ := h0
    have h3 := two_mul_norm_dbar_cplx χ' z
    rw [h0.fderiv_eq] at h3
    simpa using h3
  simp [norm_eq_zero.1 h1]

/-- For a `C¹` cutoff `β` with compact support and values in `[0, 1]`, the product `χ₀ β` satisfies
the conditions (a) and (b) of Theorem 3. -/
private theorem isCarlesonHalfPlane_and_bound_corridorCutoff_mul {g : ℝ → ℝ} {L : ℝ≥0}
    (hg : ∀ t, 0 ≤ g t) (hL : LipschitzWith L g) {μ : ℝ} (hμ : 0 < μ) {β : ℂ → ℝ}
    (hβ : ContDiff ℝ 1 β) (hβc : HasCompactSupport β) (h01 : ∀ z, β z ∈ Icc (0 : ℝ) 1) :
    IsCarlesonHalfPlane ((volume.restrict upperHalfPlaneSet).withDensity
        fun z ↦ ‖fderiv ℝ (fun w ↦ corridorCutoff g μ w * β w) z‖ₑ) ∧
      ∃ C : ℝ, ∀ᵐ z ∂volume.restrict upperHalfPlaneSet,
        ‖fderiv ℝ (fun w ↦ corridorCutoff g μ w * β w) z‖ ≤ C / z.im := by
  have hH : IsOpen upperHalfPlaneSet := isOpen_upperHalfPlaneSet
  obtain ⟨M, hM⟩ := (hβc.fderiv ℝ).exists_bound_of_continuous (hβ.continuous_fderiv one_ne_zero)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  obtain ⟨R, hR0, hR⟩ := (hβc.fderiv ℝ).isCompact.isBounded.subset_closedBall_lt 0 (0 : ℂ)
  have hβ0 : ∀ z : ℂ, R < ‖z‖ → fderiv ℝ β z = 0 := fun z hz ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hz.not_ge (mem_closedBall_zero_iff.1 (hR h))
  set χ₀ := corridorCutoff g μ with hχ₀def
  have hgrad : ∀ᵐ z ∂volume.restrict upperHalfPlaneSet,
      ‖fderiv ℝ (fun w ↦ χ₀ w * β w) z‖ ≤ ‖fderiv ℝ χ₀ z‖ + ‖fderiv ℝ β z‖ := by
    refine (ae_restrict_iff' hH.measurableSet).2 ?_
    filter_upwards [(locallyLipschitzOn_corridorCutoff hμ hg hL).ae_differentiableAt_of_mem hH]
      with z hz hzH
    have hχ01 := corridorCutoff_mem_Icc hμ hg z
    rw [← hχ₀def] at hχ01 hz
    rw [fderiv_fun_mul (hz hzH) (hβ.differentiable one_ne_zero z), add_comm ‖fderiv ℝ χ₀ z‖]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_of_nonneg hχ01.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hχ01.2
    · rw [norm_smul, Real.norm_of_nonneg (h01 z).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (h01 z).2
  constructor
  · set w : ℂ → ℝ≥0∞ := (closedBall (0 : ℂ) R).indicator fun _ ↦ ENNReal.ofReal M
    have hw : IsCarlesonHalfPlane ((volume.restrict upperHalfPlaneSet).withDensity w) := by
      refine isCarlesonHalfPlane_withDensity_of_le (M := M) (R := R)
        (ae_of_all _ fun z ↦ indicator_le_self' (fun _ _ ↦ zero_le) z)
        (ae_of_all _ fun z hz ↦ indicator_of_notMem (fun h ↦ ?_) _)
      rw [mem_closedBall_zero_iff] at h
      exact (hz.trans_le ((le_abs_self _).trans (abs_im_le_norm z))).not_ge h
    refine ((isCarlesonHalfPlane_corridorCutoff hμ hg hL).add hw).mono ?_
    rw [← withDensity_add_left (measurable_fderiv ℝ _).eNorm]
    refine withDensity_mono (hgrad.mono fun z hz ↦ ?_)
    have h1 : ‖fderiv ℝ β z‖ₑ ≤ w z := by
      by_cases h : z ∈ closedBall (0 : ℂ) R
      · simp only [w, indicator_of_mem h, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hM z)
      · rw [mem_closedBall_zero_iff, not_le] at h
        rw [hβ0 z h, ← ofReal_norm, norm_zero, ENNReal.ofReal_zero]
        exact zero_le
    refine le_trans ?_ (add_le_add le_rfl h1)
    dsimp only
    rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← hχ₀def,
      ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hz
  · obtain ⟨C, hC⟩ := exists_norm_fderiv_corridorCutoff_mul_im_le hμ hg hL
    refine ⟨C + M * R, ?_⟩
    filter_upwards [hgrad, ae_restrict_mem hH.measurableSet] with z hz (hzH : 0 < z.im)
    have h1 : ‖fderiv ℝ β z‖ * z.im ≤ M * R := by
      rcases le_or_gt ‖z‖ R with h | h
      · exact mul_le_mul (hM z) (((le_abs_self _).trans (abs_im_le_norm z)).trans h) hzH.le hM0
      · rw [hβ0 z h, norm_zero, zero_mul]
        positivity
    rw [le_div_iff₀ hzH]
    refine (mul_le_mul_of_nonneg_right hz hzH.le).trans ?_
    rw [add_mul, hχ₀def]
    exact add_le_add (hC z hzH) h1

/-- **Theorem 4.** Let `S₁`, `S₂` be bounded relatively closed subsets of the open set `O ⊆ ℂ⁺`, `g`
a non-negative Lipschitz function on the line and `μ > 0`. If `S₁` lies in `{η < g(ξ)}` and `S₂` in
`{η > (1 + μ) g(ξ)}`, then `(S₁, S₂)` is a bs-pair in `O`. -/
theorem theorem4 (hO : IsOpen O) (hOC : O ⊆ upperHalfPlaneSet) (h₁ : IsRelClosed S₁ O)
    (h₂ : IsRelClosed S₂ O) (hb₁ : Bornology.IsBounded S₁) (hb₂ : Bornology.IsBounded S₂)
    {g : ℝ → ℝ} {L : ℝ≥0} (hg : ∀ t, 0 ≤ g t) (hL : LipschitzWith L g) {μ : ℝ} (hμ : 0 < μ)
    (hS₁ : ∀ z ∈ S₁, z.im < g z.re) (hS₂ : ∀ z ∈ S₂, (1 + μ) * g z.re < z.im) :
    IsBSPair O S₁ S₂ := by
  obtain ⟨R, hR0, hR⟩ := (hb₁.union hb₂).subset_ball_lt 0 0
  let β : ContDiffBump (0 : ℂ) := ⟨R, R + 1, hR0, lt_add_one R⟩
  have hβ : ContDiff ℝ 1 β := β.contDiff
  have hgc : Continuous fun w : ℂ ↦ g w.re := hL.continuous.comp Complex.continuous_re
  obtain ⟨ha, hb⟩ := isCarlesonHalfPlane_and_bound_corridorCutoff_mul hg hL hμ hβ
    β.hasCompactSupport fun _ ↦ ⟨β.nonneg, β.le_one⟩
  refine theorem3 hO hOC h₁ h₂ (χ := fun z ↦ corridorCutoff g μ z * β z)
    (locallyLipschitzOn_mul_real (locallyLipschitzOn_corridorCutoff hμ hg hL)
      hβ.locallyLipschitz.locallyLipschitzOn)
    (U₁ := {z | z.im < g z.re}) (U₂ := {z | (1 + μ) * g z.re < z.im} ∩ ball 0 R)
    (isOpen_lt Complex.continuous_im hgc)
    ((isOpen_lt (continuous_const.mul hgc) Complex.continuous_im).inter isOpen_ball)
    hS₁ (fun z hz ↦ ⟨hS₂ z hz, hR (Or.inr hz)⟩) (fun z hz ↦ ?_) (fun z hz ↦ ?_)
    (R := R + 1) (fun z _ hz ↦ ?_) ha hb
  · rw [corridorCutoff_eq_zero hz.2, zero_mul]
  · obtain ⟨-, h, hball⟩ := hz
    have h3 : β z = 1 := β.one_of_mem_closedBall (ball_subset_closedBall hball)
    rw [corridorCutoff_eq_one hμ.le hg h, h3, one_mul]
  · have : β z = 0 := β.zero_of_le_dist (by rw [dist_zero_right]; exact hz.le)
    rw [this, mul_zero]

/-- **Sets separated by two graphs.** Let `φ₁, φ₂` be Lipschitz on `[0, b]`, `φ_j(0) = 0`, `φ₁ > 0`
and `φ₂ - φ₁ ≥ l φ₁` on `(0, b]`, `l > 0`. If `S₁` is below the graph of `φ₁` and `S₂` above the
graph of `φ₂` or in `Re z ≤ 0`, then `(S₁, S₂)` is a bs-pair in `O`. This is Theorem 4 for `g = (φ₁
+ φ₂) / 2`, as in the proof of Theorem 7. -/
theorem isBSPair_of_graphs (hO : IsOpen O) (hOC : O ⊆ upperHalfPlaneSet) (h₁ : IsRelClosed S₁ O)
    (h₂ : IsRelClosed S₂ O) (hb₁ : Bornology.IsBounded S₁) (hb₂ : Bornology.IsBounded S₂)
    {φ₁ φ₂ : ℝ → ℝ} {b l : ℝ} {L : ℝ≥0} (hb : 0 < b) (hL₁ : LipschitzOnWith L φ₁ (Icc 0 b))
    (hL₂ : LipschitzOnWith L φ₂ (Icc 0 b)) (h0₁ : φ₁ 0 = 0) (h0₂ : φ₂ 0 = 0)
    (hpos : ∀ t ∈ Ioc 0 b, 0 < φ₁ t) (hl : 0 < l) (hle : ∀ t ∈ Ioc 0 b, l * φ₁ t ≤ φ₂ t - φ₁ t)
    (hS₁ : ∀ z ∈ S₁, z.re ∈ Ioc 0 b ∧ z.im ≤ φ₁ z.re)
    (hS₂ : ∀ z ∈ S₂, z.re ≤ 0 ∨ z.re ≤ b ∧ φ₂ z.re ≤ z.im) : IsBSPair O S₁ S₂ := by
  set c : ℝ → ℝ := fun t ↦ max 0 (min b t) with hc
  have hcmem : ∀ t, c t ∈ Icc 0 b := fun t ↦ ⟨le_max_left _ _, max_le hb.le (min_le_left _ _)⟩
  have hcid : ∀ t ∈ Ioc 0 b, c t = t := fun t ht ↦ by
    simp only [hc, min_eq_right ht.2, max_eq_right ht.1.le]
  set g : ℝ → ℝ := fun t ↦ (φ₁ (c t) + φ₂ (c t)) / 2 with hg
  have hg0 : ∀ t, c t = 0 → g t = 0 := fun t ht ↦ by simp [hg, ht, h0₁, h0₂]
  have hgnn : ∀ t, 0 ≤ g t := fun t ↦ by
    rcases (hcmem t).1.eq_or_lt with h | h
    · exact (hg0 t h.symm).ge
    have hm : c t ∈ Ioc 0 b := ⟨h, (hcmem t).2⟩
    have h1 := hpos _ hm
    have h2 := hle _ hm
    have h3 := mul_pos hl h1
    simp only [hg]
    linarith
  have hclip : LipschitzWith 1 c := (LipschitzWith.id.const_min b).const_max 0
  have hgL : LipschitzWith L g := LipschitzWith.of_dist_le_mul fun s t ↦ by
    have hst : dist (c s) (c t) ≤ dist s t := by simpa using hclip.dist_le_mul s t
    have key : ∀ φ : ℝ → ℝ, LipschitzOnWith L φ (Icc 0 b) →
        |φ (c s) - φ (c t)| ≤ L * dist s t := fun φ hφ ↦
      (hφ.dist_le_mul _ (hcmem s) _ (hcmem t)).trans
        (mul_le_mul_of_nonneg_left hst L.coe_nonneg)
    have h1 := abs_le.1 (key φ₁ hL₁)
    have h2 := abs_le.1 (key φ₂ hL₂)
    rw [Real.dist_eq (g s), abs_le]
    simp only [hg]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  set l' := min l 1
  have hl'0 : 0 < l' := lt_min hl one_pos
  refine theorem4 hO hOC h₁ h₂ hb₁ hb₂ hgnn hgL (μ := l' / 4) (by positivity)
    (fun z hz ↦ ?_) (fun z hz ↦ ?_)
  · obtain ⟨hre, him⟩ := hS₁ z hz
    have h1 := mul_pos hl (hpos _ hre)
    have h2 := hle _ hre
    simp only [hg, hcid _ hre]
    linarith
  · have hzim : 0 < z.im := hOC (h₂.subset hz)
    rcases le_or_gt z.re 0 with h | h
    · rw [hg0 _ (max_eq_left ((min_le_right _ _).trans h)), mul_zero]
      exact hzim
    obtain h' | ⟨hzb, him⟩ := hS₂ z hz
    · exact absurd h' h.not_ge
    have hre : z.re ∈ Ioc 0 b := ⟨h, hzb⟩
    simp only [hg, hcid _ hre]
    have ha := hpos _ hre
    have h2 := hle _ hre
    have h3 : l' * φ₁ z.re ≤ φ₂ z.re - φ₁ z.re :=
      (mul_le_mul_of_nonneg_right (min_le_left _ _) ha.le).trans h2
    have hd : 0 < φ₂ z.re - φ₁ z.re := (mul_pos hl'0 ha).trans_le h3
    have h4 : l' * (φ₂ z.re - φ₁ z.re) ≤ 1 * (φ₂ z.re - φ₁ z.re) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) hd.le
    nlinarith

/-- **Example 1**: sets separated by a sector `{ξ + iη : ξ > 0, kξ < η < (1 + μ)kξ}`. -/
theorem example1 (h₁ : IsRelClosed S₁ upperHalfPlaneSet) (h₂ : IsRelClosed S₂ upperHalfPlaneSet)
    (hb₁ : Bornology.IsBounded S₁) (hb₂ : Bornology.IsBounded S₂) {k μ : ℝ} (hk : 0 < k)
    (hμ : 0 < μ) (hS₁ : ∀ z ∈ S₁, z.im < k * z.re)
    (hS₂ : ∀ z ∈ S₂, z.re ≤ 0 ∨ (1 + μ) * k * z.re < z.im) :
    IsBSPair upperHalfPlaneSet S₁ S₂ := by
  have hg : LipschitzWith (Real.toNNReal k) fun t : ℝ ↦ k * max t 0 :=
    LipschitzWith.of_dist_le_mul fun s t ↦ by
      rw [Real.coe_toNNReal _ hk.le, Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul,
        abs_of_pos hk]
      exact mul_le_mul_of_nonneg_left (abs_max_sub_max_le_abs _ _ _) hk.le
  refine theorem4 isOpen_upperHalfPlaneSet Subset.rfl h₁ h₂ hb₁ hb₂
    (fun t ↦ mul_nonneg hk.le (le_max_right _ _)) hg hμ (fun z hz ↦ ?_) (fun z hz ↦ ?_)
  · have hzim : 0 < z.im := h₁.subset hz
    have h := hS₁ z hz
    have hre : 0 < z.re := pos_of_mul_pos_right (hzim.trans h) hk.le
    rwa [max_eq_left hre.le]
  · have hzim : 0 < z.im := h₂.subset hz
    rcases le_or_gt z.re 0 with h | h
    · simpa [max_eq_right h] using hzim
    rcases hS₂ z hz with h' | h'
    · exact absurd h' h.not_ge
    · rwa [max_eq_left h.le, ← mul_assoc]

/-- **Example 2**: `g(ξ) = dist(ξ, ℝ \ G)` for a bounded open set `G ⊆ ℝ`. -/
theorem example2 (h₁ : IsRelClosed S₁ upperHalfPlaneSet) (h₂ : IsRelClosed S₂ upperHalfPlaneSet)
    (hb₁ : Bornology.IsBounded S₁) (hb₂ : Bornology.IsBounded S₂) {G : Set ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hS₁ : ∀ z ∈ S₁, z.im < infDist z.re Gᶜ)
    (hS₂ : ∀ z ∈ S₂, (1 + μ) * infDist z.re Gᶜ < z.im) :
    IsBSPair upperHalfPlaneSet S₁ S₂ :=
  theorem4 isOpen_upperHalfPlaneSet Subset.rfl h₁ h₂ hb₁ hb₂ (fun _ ↦ infDist_nonneg)
    (lipschitz_infDist_pt Gᶜ) hμ hS₁ hS₂

/-- **Example 3**: sets separated by a function `g ≥ 0` of class `C¹`. If `g(0) = g'(0) = 0`, the
sets `S₁` and `S₂` may be tangent at the origin. -/
theorem example3 (h₁ : IsRelClosed S₁ upperHalfPlaneSet) (h₂ : IsRelClosed S₂ upperHalfPlaneSet)
    (hb₁ : Bornology.IsBounded S₁) (hb₂ : Bornology.IsBounded S₂) {g : ℝ → ℝ}
    (hg : ∀ t, 0 ≤ g t) (hgC : ContDiff ℝ 1 g) {μ : ℝ} (hμ : 0 < μ)
    (hS₁ : ∀ z ∈ S₁, z.im < g z.re) (hS₂ : ∀ z ∈ S₂, (1 + μ) * g z.re < z.im) :
    IsBSPair upperHalfPlaneSet S₁ S₂ := by
  obtain ⟨R, hR0, hR⟩ := (hb₁.union hb₂).subset_ball_lt 0 0
  set c : ℝ → ℝ := fun t ↦ max (-R) (min R t)
  have hcmem : ∀ t, c t ∈ Icc (-R) R := fun t ↦
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hcid : ∀ z ∈ S₁ ∪ S₂, c z.re = z.re := fun z hz ↦ by
    have h : |z.re| < R := (abs_re_le_norm z).trans_lt (mem_ball_zero_iff.1 (hR hz))
    rw [abs_lt] at h
    simp only [c, min_eq_right h.2.le, max_eq_right h.1.le]
  obtain ⟨K, hK⟩ := hgC.contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_Icc (-R) R)
    isCompact_Icc
  have hclip : LipschitzWith 1 c := (LipschitzWith.id.const_min R).const_max (-R)
  have hgc : LipschitzWith K (g ∘ c) := LipschitzWith.of_dist_le_mul fun s t ↦
    (hK.dist_le_mul _ (hcmem s) _ (hcmem t)).trans
      (mul_le_mul_of_nonneg_left (by simpa using hclip.dist_le_mul s t) K.coe_nonneg)
  refine theorem4 isOpen_upperHalfPlaneSet Subset.rfl h₁ h₂ hb₁ hb₂ (fun t ↦ hg (c t)) hgc hμ
    (fun z hz ↦ ?_) (fun z hz ↦ ?_)
  · rw [hcid z (Or.inl hz)]
    exact hS₁ z hz
  · rw [hcid z (Or.inr hz)]
    exact hS₂ z hz

end SepSing
