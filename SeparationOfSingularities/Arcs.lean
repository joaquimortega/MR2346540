/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import SeparationOfSingularities.Defs
import SeparationOfSingularities.Localization
import SeparationOfSingularities.SeparatedByGraphs
import SeparationOfSingularities.TangentGraphs

/-!
# Pairs of arcs in the half-plane (Theorem 7)

Two simple regular `C^{1+ε}` arcs that start at `0`, stay in `ℂ⁺` and have disjoint trajectories.
(The paper prints the hypothesis `γ₁(t) ≠ γ₂(t)`, which must be read as disjointness of the
trajectories; see `SeparationOfSingularities.Errata`.) As in the paper, the theorem follows from
Theorems 4, 5 and 6 by the localization theorem.

## Main results

* `IsArc.exists_graph`: near the origin an arc is a `C^{1+ε}` graph over its tangent.
* `theorem7_I`, `theorem7_IIa`, `theorem7_IIb`: Theorem 7.
* `isArc_of_hasDerivAt`, `isHolderFlatAtZero_of_hasDerivAt`: criteria used for the examples.
-/

public section

open Complex Set MeasureTheory Metric Filter Topology UpperHalfPlane
open scoped ComplexConjugate Real

namespace SepSing

variable {γ γ₁ γ₂ : ℝ → ℂ}

/-! ### General lemmas -/

/-- The part of a relatively closed set that lies in a closed set is relatively closed. -/
theorem IsRelClosed.inter_isClosed {S O v : Set ℂ} (hS : IsRelClosed S O) (hv : IsClosed v) :
    IsRelClosed (S ∩ v) O := by
  obtain ⟨C, hC, rfl⟩ := hS
  exact ⟨C ∩ v, hC.inter hv, inter_assoc _ _ _⟩

/-- A criterion for simple arcs: an injective curve on `[0, 1]` that starts at `0`, lies in `ℂ⁺`
and has a derivative `γ'` that is Lipschitz on `[0, 1]` and does not vanish there. -/
theorem isArc_of_hasDerivAt {γ γ' : ℝ → ℂ} {H : ℝ} (hd : ∀ t, HasDerivAt γ (γ' t) t)
    (hc : Continuous γ') (hL : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖γ' s - γ' t‖ ≤ H * |s - t|) (hi : InjOn γ (Icc 0 1)) (h0 : ∀ t ∈ Icc (0 : ℝ) 1, γ' t ≠ 0)
    (hz : γ 0 = 0) (him : ∀ t ∈ Ioc (0 : ℝ) 1, 0 < (γ t).im) : IsArc γ := by
  have hdw : ∀ t ∈ Icc (0 : ℝ) 1, derivWithin γ (Icc 0 1) t = γ' t := fun t ht ↦
    (hd t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc one_pos t ht)
  refine ⟨?_, ⟨1, H, one_pos, fun s hs t ht ↦ ?_⟩, hi, fun t ht ↦ ?_, hz, him⟩
  · refine (contDiff_one_iff_deriv.2 ⟨fun t ↦ (hd t).differentiableAt, ?_⟩).contDiffOn
    rwa [show deriv γ = γ' from funext fun t ↦ (hd t).deriv]
  · rw [hdw s hs, hdw t ht, Real.rpow_one]
    exact hL s hs t ht
  · rw [hdw t ht]
    exact h0 t ht

/-- A criterion for condition (17) on `[0, 1]`: `φ` has a derivative `φ'` that is Lipschitz on
`[0, 1]`, and `φ(0) = φ'(0) = 0`. -/
theorem isHolderFlatAtZero_of_hasDerivAt {φ φ' : ℝ → ℝ} {H : ℝ}
    (hd : ∀ t, HasDerivAt φ (φ' t) t) (hc : Continuous φ') (h0 : φ 0 = 0) (h0' : φ' 0 = 0)
    (hL : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |φ' s - φ' t| ≤ H * |s - t|) :
    IsHolderFlatAtZero φ 1 := by
  have hdw : ∀ t ∈ Icc (0 : ℝ) 1, derivWithin φ (Icc 0 1) t = φ' t := fun t ht ↦
    (hd t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc one_pos t ht)
  refine ⟨⟨?_, h0, ?_⟩, ⟨1, H, one_pos, fun s hs t ht ↦ ?_⟩⟩
  · refine (contDiff_one_iff_deriv.2 ⟨fun t ↦ (hd t).differentiableAt, ?_⟩).contDiffOn
    rwa [show deriv φ = φ' from funext fun t ↦ (hd t).deriv]
  · rw [hdw 0 (by simp), h0']
  · rw [hdw s hs, hdw t ht, Real.rpow_one]
    exact hL s hs t ht

/-- A function that is flat at `0` satisfies `φ(t) = o(t)` as `t → 0+`. -/
theorem IsFlatAtZero.tendsto_div {φ : ℝ → ℝ} {b : ℝ} (hφ : IsFlatAtZero φ b) (hb : 0 < b) :
    Tendsto (fun t ↦ φ t / t) (𝓝[>] 0) (𝓝 0) := by
  have hd : HasDerivWithinAt φ 0 (Icc 0 b) 0 := by
    have h := (hφ.contDiffOn.differentiableOn one_ne_zero 0
      (left_mem_Icc.2 hb.le)).hasDerivWithinAt
    rwa [hφ.derivWithin_zero] at h
  have h := hasDerivWithinAt_iff_tendsto_slope.1 hd
  rw [Icc_sdiff_left] at h
  rw [← nhdsWithin_Ioc_eq_nhdsGT hb]
  refine h.congr fun t ↦ ?_
  rw [slope_def_field, hφ.map_zero, sub_zero, sub_zero]

/-! ### Arcs -/

/-- The trajectory of an arc together with the origin is compact. -/
private theorem IsArc.isCompact_insert_trajectory (hγ : IsArc γ) :
    IsCompact (insert 0 (trajectory γ)) := by
  have h : γ '' Icc 0 1 = insert 0 (trajectory γ) := by
    rw [← insert_left_Ioc zero_le_one, image_insert_eq, hγ.map_zero, trajectory]
  exact h ▸ isCompact_Icc.image_of_continuousOn hγ.contDiffOn.continuousOn

/-- The trajectory of an arc lies in the upper half-plane. -/
private theorem IsArc.trajectory_subset (hγ : IsArc γ) : trajectory γ ⊆ upperHalfPlaneSet := by
  rintro z ⟨t, ht, rfl⟩
  exact hγ.im_pos t ht

/-- A set of the half-plane that is compact together with the origin is relatively closed. -/
private theorem isRelClosed_of_isCompact_insert {S : Set ℂ} (hS : IsCompact (insert 0 S))
    (hsub : S ⊆ upperHalfPlaneSet) : IsRelClosed S upperHalfPlaneSet := by
  refine ⟨insert 0 S, hS.isClosed, Subset.antisymm (subset_inter hsub (subset_insert _ _)) ?_⟩
  rintro z ⟨hz, rfl | h⟩
  · simp [upperHalfPlaneSet] at hz
  · exact h

/-- The trajectory of an arc, without its initial point, is relatively closed in `ℂ⁺`. -/
theorem IsArc.isRelClosed_trajectory (hγ : IsArc γ) :
    IsRelClosed (trajectory γ) upperHalfPlaneSet :=
  isRelClosed_of_isCompact_insert hγ.isCompact_insert_trajectory hγ.trajectory_subset

/-- The closure of the trajectory is the trajectory with the origin. -/
theorem IsArc.closure_trajectory (hγ : IsArc γ) :
    closure (trajectory γ) = insert 0 (trajectory γ) := by
  refine Subset.antisymm
    (closure_minimal (subset_insert _ _) hγ.isCompact_insert_trajectory.isClosed)
    (insert_subset ?_ subset_closure)
  have hc : ContinuousOn γ (closure (Ioc 0 1)) := by
    rw [closure_Ioc zero_ne_one]
    exact hγ.contDiffOn.continuousOn
  refine hc.image_closure ⟨0, ?_, hγ.map_zero⟩
  rw [closure_Ioc zero_ne_one]
  exact left_mem_Icc.2 zero_le_one

/-- The difference of two slopes `Im z / Re z`. -/
private theorem abs_div_sub_div_le {z w : ℂ} {m M : ℝ} (hm : 0 < m) (hz : m ≤ z.re)
    (hw : m ≤ w.re) (hzM : ‖z‖ ≤ M) (hwM : ‖w‖ ≤ M) :
    |z.im / z.re - w.im / w.re| ≤ 2 * M / m ^ 2 * ‖z - w‖ := by
  have hz0 : 0 < z.re := hm.trans_le hz
  have hw0 : 0 < w.re := hm.trans_le hw
  have hM : 0 ≤ M := (norm_nonneg _).trans hzM
  have hnum : |z.im * w.re - z.re * w.im| ≤ 2 * M * ‖z - w‖ := by
    have h1 : |(z - w).im * w.re| ≤ ‖z - w‖ * M := by
      rw [abs_mul]
      exact mul_le_mul (abs_im_le_norm _) ((abs_re_le_norm _).trans hwM) (abs_nonneg _)
        (norm_nonneg _)
    have h2 : |w.im * (z - w).re| ≤ M * ‖z - w‖ := by
      rw [abs_mul]
      exact mul_le_mul ((abs_im_le_norm _).trans hwM) (abs_re_le_norm _) (abs_nonneg _) hM
    have : z.im * w.re - z.re * w.im = (z - w).im * w.re - w.im * (z - w).re := by
      simp only [sub_re, sub_im]; ring
    rw [this]
    exact (abs_sub _ _).trans (by linarith)
  have hden : m ^ 2 ≤ z.re * w.re := by
    rw [sq]; exact mul_le_mul hz hw hm.le hz0.le
  rw [div_sub_div _ _ hz0.ne' hw0.ne', abs_div, abs_of_pos (mul_pos hz0 hw0),
    div_mul_eq_mul_div]
  exact div_le_div₀ (by positivity) hnum (by positivity) hden

/-- A curve `s ↦ ∫_0^s g` with `Re g ≥ m > 0`, `g` bounded and Hölder continuous and `g(0)` real is
the graph of a function `φ` of class `C^{1+ε}` with `φ(0) = φ'(0) = 0`. -/
private theorem exists_graph_primitive {g : ℝ → ℂ} {m M H ε : ℝ} (hg : Continuous g) (hm : 0 < m)
    (hre : ∀ s, m ≤ (g s).re) (hM : ∀ s, ‖g s‖ ≤ M) (hε : 0 < ε) (hH : 0 ≤ H)
    (hhol : ∀ s t, ‖g s - g t‖ ≤ H * |s - t| ^ ε) (h0 : (g 0).im = 0) :
    ∃ (φ : ℝ → ℝ) (C : ℝ), ContDiff ℝ 1 φ ∧ φ 0 = 0 ∧ deriv φ 0 = 0 ∧
      (∀ x y, |deriv φ x - deriv φ y| ≤ C * |x - y| ^ ε) ∧
      StrictMono (fun s ↦ (∫ x in (0 : ℝ)..s, g x).re) ∧
      ∀ s, graphPt φ (∫ x in (0 : ℝ)..s, g x).re = ∫ x in (0 : ℝ)..s, g x := by
  set B : ℝ → ℂ := fun s ↦ ∫ x in (0 : ℝ)..s, g x with hB
  have hBd : ∀ s, HasDerivAt B (g s) s := fun s ↦ hg.integral_hasStrictDerivAt 0 s |>.hasDerivAt
  set U : ℝ → ℝ := fun s ↦ (B s).re with hU
  set V : ℝ → ℝ := fun s ↦ (B s).im with hV
  have hUd : ∀ s, HasDerivAt U (g s).re s := fun s ↦
    reCLM.hasFDerivAt.comp_hasDerivAt s (hBd s)
  have hVd : ∀ s, HasDerivAt V (g s).im s := fun s ↦
    imCLM.hasFDerivAt.comp_hasDerivAt s (hBd s)
  have hU0 : U 0 = 0 := by simp [hU, hB]
  have hV0 : V 0 = 0 := by simp [hV, hB]
  have hUdiff : Differentiable ℝ U := fun s ↦ (hUd s).differentiableAt
  have hUc : Continuous U := hUdiff.continuous
  have hgrow : ∀ s t, s ≤ t → m * (t - s) ≤ U t - U s := fun s t h ↦
    mul_sub_le_image_sub_of_le_deriv hUdiff (fun x ↦ (hUd x).deriv.symm ▸ hre x) h
  have hsm : StrictMono U := fun s t h ↦ by
    have := hgrow s t h.le
    nlinarith [mul_pos hm (sub_pos.2 h)]
  have hsurj : Function.Surjective U := by
    refine hUc.surjective ?_ ?_
    · refine tendsto_atTop_mono' _ ?_ (tendsto_id.const_mul_atTop hm)
      filter_upwards [eventually_ge_atTop 0] with s hs
      simpa [hU0] using hgrow 0 s hs
    · refine tendsto_atBot_mono' _ ?_ (tendsto_id.const_mul_atBot hm)
      filter_upwards [eventually_le_atBot 0] with s hs
      have := hgrow s 0 hs
      rw [hU0] at this
      change U s ≤ m * s
      linarith
  set e : ℝ ≃o ℝ := hsm.orderIsoOfSurjective U hsurj
  set W : ℝ → ℝ := fun y ↦ e.symm y
  have hUW : ∀ y, U (W y) = y := fun y ↦ e.apply_symm_apply y
  have hWU : ∀ s, W (U s) = s := fun s ↦ e.symm_apply_apply s
  have hWc : Continuous W := e.symm.continuous
  have hW0 : W 0 = 0 := by simpa only [hU0] using hWU 0
  have hφd : ∀ y, HasDerivAt (fun y ↦ V (W y)) ((g (W y)).im / (g (W y)).re) y := by
    intro y
    have hWd : HasDerivAt W (g (W y)).re⁻¹ y :=
      (hUd (W y)).of_local_left_inverse hWc.continuousAt (hm.trans_le (hre _)).ne'
        (Eventually.of_forall hUW)
    exact (hVd (W y)).comp y hWd
  have hd : deriv (fun y ↦ V (W y)) = fun y ↦ (g (W y)).im / (g (W y)).re :=
    funext fun y ↦ (hφd y).deriv
  have hWlip : ∀ x y, |W x - W y| ≤ m⁻¹ * |x - y| := by
    intro x y
    rw [le_inv_mul_iff₀ hm]
    wlog h : y ≤ x generalizing x y
    · rw [abs_sub_comm, abs_sub_comm x]
      exact this y x (le_of_not_ge h)
    have hWle : W y ≤ W x := e.symm.monotone h
    have := hgrow _ _ hWle
    rw [hUW, hUW] at this
    rwa [abs_of_nonneg (sub_nonneg.2 hWle), abs_of_nonneg (sub_nonneg.2 h)]
  refine ⟨fun y ↦ V (W y), 2 * M * H / m ^ 2 * m⁻¹ ^ ε, ?_, by simp [hW0, hV0], ?_, ?_, hsm,
    fun s ↦ ?_⟩
  · refine contDiff_one_iff_deriv.2 ⟨fun y ↦ (hφd y).differentiableAt, ?_⟩
    rw [hd]
    exact ((Complex.continuous_im.comp hg).comp hWc).div ((Complex.continuous_re.comp hg).comp hWc)
      fun y ↦ (hm.trans_le (hre _)).ne'
  · simp [hd, hW0, h0]
  · intro x y
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
    rw [hd]
    refine (abs_div_sub_div_le hm (hre _) (hre _) (hM _) (hM _)).trans ?_
    have h1 : ‖g (W x) - g (W y)‖ ≤ H * (m⁻¹ ^ ε * |x - y| ^ ε) := by
      refine (hhol _ _).trans (mul_le_mul_of_nonneg_left ?_ hH)
      rw [← Real.mul_rpow (inv_nonneg.2 hm.le) (abs_nonneg _)]
      exact Real.rpow_le_rpow (abs_nonneg _) (hWlip x y) hε.le
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
    ring
  · apply Complex.ext
    · simp [graphPt]
    · have : V (W (U s)) = V s := by rw [hWU]
      simpa [graphPt, hU, hV] using this

/-- The unit tangent has modulus one. -/
private theorem IsArc.norm_unitTangent (hγ : IsArc γ) : ‖unitTangent γ‖ = 1 := by
  have h := hγ.derivWithin_ne_zero 0 (left_mem_Icc.2 zero_le_one)
  rw [unitTangent, norm_div, norm_real, norm_norm, div_self (norm_ne_zero_iff.2 h)]

/-- The initial piece of an arc on which the derivative, divided by the unit tangent, has real part
bounded below. -/
private theorem IsArc.exists_le_re_derivWithin_div (hγ : IsArc γ) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ ≤ 1 ∧ ∀ s ∈ Icc 0 t₀,
      ‖derivWithin γ (Icc 0 1) 0‖ / 2 ≤ (derivWithin γ (Icc 0 1) s / unitTangent γ).re := by
  set γ' := derivWithin γ (Icc 0 1) with hγ'
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have ha : 0 < ‖γ' 0‖ := norm_pos_iff.2 (hγ.derivWithin_ne_zero 0 h01)
  have hq0 : γ' 0 / unitTangent γ = ‖γ' 0‖ := by
    have hτ0 : unitTangent γ ≠ 0 :=
      norm_ne_zero_iff.1 (hγ.norm_unitTangent ▸ one_ne_zero)
    rw [div_eq_iff hτ0, unitTangent, ← hγ', mul_div_cancel₀]
    exact_mod_cast ha.ne'
  have h : Tendsto (fun s ↦ (γ' s / unitTangent γ).re) (𝓝[Icc 0 1] 0) (𝓝 ‖γ' 0‖) := by
    have hcont : ContinuousOn γ' (Icc 0 1) :=
      hγ.contDiffOn.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
    have := (Complex.continuous_re.tendsto _).comp
      ((hcont 0 h01).tendsto.div_const (unitTangent γ))
    rwa [hq0, ofReal_re] at this
  obtain ⟨d, hd, hsub⟩ := Metric.mem_nhdsWithin_iff.1
    (h.eventually_const_lt (half_lt_self ha))
  refine ⟨min (d / 2) 1, lt_min (half_pos hd) one_pos, min_le_right _ _, fun s hs ↦
    le_of_lt (hsub ⟨?_, hs.1, hs.2.trans (min_le_right _ _)⟩)⟩
  rw [mem_ball, Real.dist_0_eq_abs, abs_of_nonneg hs.1]
  linarith [hs.2.trans (min_le_left _ _)]

/-- The points of an arc with parameter `≥ t₀ > 0` stay away from the origin. -/
private theorem IsArc.exists_pos_le_norm (hγ : IsArc γ) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ Icc t₀ 1, δ ≤ ‖γ s‖ := by
  have hK : IsCompact (γ '' Icc t₀ 1) := isCompact_Icc.image_of_continuousOn
    (hγ.contDiffOn.continuousOn.mono (Icc_subset_Icc_left ht₀.le))
  have h0 : (0 : ℂ) ∉ γ '' Icc t₀ 1 := by
    rintro ⟨s, hs, h⟩
    have := hγ.injOn ⟨ht₀.le.trans hs.1, hs.2⟩ (left_mem_Icc.2 zero_le_one)
      (h.trans hγ.map_zero.symm)
    linarith [hs.1]
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 hK.isClosed.isOpen_compl 0 h0
  refine ⟨δ, hδ, fun s hs ↦ le_of_not_gt fun h ↦ ?_⟩
  exact hsub (mem_ball_zero_iff.2 h) (mem_image_of_mem γ hs)

/-- Near the origin an arc is a graph over its tangent: there are `b > 0` and `φ` with
`φ(0) = φ'(0) = 0` such that, in a disc centred at `0`, the trajectory is
`{τ (t + iφ(t)) : 0 < t ≤ b}`, and the trajectory contains this whole set. -/
theorem IsArc.exists_graph (hγ : IsArc γ) :
    ∃ (b δ : ℝ) (φ : ℝ → ℝ), 0 < b ∧ 0 < δ ∧ IsHolderFlatAtZero φ b ∧
      (∀ t ∈ Ioc 0 b, unitTangent γ * graphPt φ t ∈ trajectory γ) ∧
      ∀ z ∈ trajectory γ ∩ ball 0 δ, ∃ t ∈ Ioc 0 b, z = unitTangent γ * graphPt φ t := by
  set τ := unitTangent γ with hτ
  set γ' := derivWithin γ (Icc 0 1)
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hτ1 : ‖τ‖ = 1 := hγ.norm_unitTangent
  have hτ0 : τ ≠ 0 := norm_ne_zero_iff.1 (hτ1 ▸ one_ne_zero)
  have ha : 0 < ‖γ' 0‖ := norm_pos_iff.2 (hγ.derivWithin_ne_zero 0 h01)
  have hq0 : γ' 0 / τ = ‖γ' 0‖ := by
    rw [div_eq_iff hτ0, hτ, unitTangent, mul_div_cancel₀]
    exact_mod_cast ha.ne'
  have hcont : ContinuousOn γ' (Icc 0 1) :=
    hγ.contDiffOn.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  obtain ⟨t₀, ht₀, ht₀1, hlow⟩ := hγ.exists_le_re_derivWithin_div
  set p : ℝ → ℝ := fun s ↦ projIcc 0 t₀ ht₀.le s with hp
  have hpm : ∀ s, p s ∈ Icc 0 t₀ := fun s ↦ (projIcc 0 t₀ ht₀.le s).property
  have hp1 : ∀ s, p s ∈ Icc (0 : ℝ) 1 := fun s ↦ Icc_subset_Icc_right ht₀1 (hpm s)
  have hpc : Continuous p := continuous_subtypeVal.comp continuous_projIcc
  have hpid : ∀ s ∈ Icc 0 t₀, p s = s := fun s hs ↦ by simp [hp, projIcc_of_mem ht₀.le hs]
  set g : ℝ → ℂ := fun s ↦ γ' (p s) / τ with hg
  have hgc : Continuous g := (hcont.comp_continuous hpc hp1).div_const τ
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  obtain ⟨ε, H, hε, hH⟩ := hγ.holder
  have hghol : ∀ s t, ‖g s - g t‖ ≤ max H 0 * |s - t| ^ ε := by
    intro s t
    rw [hg]
    simp only
    rw [← sub_div, norm_div, hτ1, div_one]
    refine (hH _ (hp1 s) _ (hp1 t)).trans (mul_le_mul (le_max_left _ _) ?_
      (Real.rpow_nonneg (abs_nonneg _) _) (le_max_right _ _))
    refine Real.rpow_le_rpow (abs_nonneg _) ?_ hε.le
    exact abs_projIcc_sub_projIcc ht₀.le
  obtain ⟨φ, C, hφ, hφ0, hφ'0, hφh, hsm, hgr⟩ := exists_graph_primitive (M := M) hgc (half_pos ha)
    (fun s ↦ hlow _ (hpm s))
    (fun s ↦ by rw [hg]; simp only; rw [norm_div, hτ1, div_one]; exact hM _ (hp1 s)) hε
    (le_max_right H 0) hghol
    (by simp only [hg, hpid 0 (left_mem_Icc.2 ht₀.le), hq0, ofReal_im])
  have hB : ∀ s ∈ Icc 0 t₀, ∫ x in (0 : ℝ)..s, g x = γ s / τ := by
    intro s hs
    have h1 : ∫ x in (0 : ℝ)..s, g x = ∫ x in (0 : ℝ)..s, γ' x / τ := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le hs.1] at hx
      simp only [hg, hpid x ⟨hx.1, hx.2.trans hs.2⟩]
    have hs1 : Icc 0 s ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right (hs.2.trans ht₀1)
    have h2 : ∫ x in (0 : ℝ)..s, γ' x = γ s - γ 0 := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1
        (hγ.contDiffOn.continuousOn.mono hs1) (fun x hx ↦ ?_)
        ((hcont.mono hs1).intervalIntegrable_of_Icc hs.1)
      have hx1 : x < 1 := hx.2.trans_le (hs.2.trans ht₀1)
      exact ((hγ.contDiffOn.differentiableOn one_ne_zero x
        ⟨hx.1.le, hx1.le⟩).hasDerivWithinAt).hasDerivAt (Icc_mem_nhds hx.1 hx1)
    rw [h1, intervalIntegral.integral_div, h2, hγ.map_zero, sub_zero]
  have hpt : ∀ s ∈ Icc 0 t₀, τ * graphPt φ (∫ x in (0 : ℝ)..s, g x).re = γ s := fun s hs ↦ by
    rw [hgr, hB s hs, mul_div_cancel₀ _ hτ0]
  set U : ℝ → ℝ := fun s ↦ (∫ x in (0 : ℝ)..s, g x).re with hU
  have hU0 : U 0 = 0 := by simp [hU]
  have hUc : Continuous U := Complex.continuous_re.comp
    (intervalIntegral.continuous_primitive (fun a b ↦ hgc.intervalIntegrable a b) 0)
  have hUpos : ∀ s, 0 < s → 0 < U s := fun s hs ↦ hU0 ▸ hsm hs
  obtain ⟨δ, hδ, hfar⟩ := hγ.exists_pos_le_norm ht₀
  have hflat : IsHolderFlatAtZero φ (U t₀) := by
    have hd : ∀ x ∈ Icc 0 (U t₀), derivWithin φ (Icc 0 (U t₀)) x = deriv φ x := fun x hx ↦
      (hφ.differentiable one_ne_zero x).derivWithin (uniqueDiffOn_Icc (hUpos t₀ ht₀) x hx)
    refine ⟨⟨hφ.contDiffOn, hφ0, ?_⟩, ε, C, hε, fun x hx y hy ↦ ?_⟩
    · rw [hd 0 (left_mem_Icc.2 (hUpos t₀ ht₀).le), hφ'0]
    · rw [hd x hx, hd y hy]
      exact hφh x y
  refine ⟨U t₀, δ, φ, hUpos t₀ ht₀, hδ, hflat, fun t ht ↦ ?_, fun z hz ↦ ?_⟩
  · obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc ht₀.le hUc.continuousOn
      (show t ∈ Icc (U 0) (U t₀) from hU0.symm ▸ Ioc_subset_Icc_self ht)
    have hs0 : 0 < s := hs.1.lt_of_ne fun h ↦ ht.1.ne' (h ▸ hU0)
    exact ⟨s, ⟨hs0, hs.2.trans ht₀1⟩, (hpt s hs).symm⟩
  · obtain ⟨⟨s, hs, rfl⟩, hzδ⟩ := hz
    have hst : s ≤ t₀ := le_of_not_ge fun h ↦
      (mem_ball_zero_iff.1 hzδ).not_ge (hfar s ⟨h, hs.2⟩)
    exact ⟨U s, ⟨hUpos s hs.1, hsm.monotone hst⟩, (hpt s ⟨hs.1.le, hst⟩).symm⟩

/-! ### Germs at the origin -/

/-- Localization at the origin, where the closures of two such sets meet. -/
private theorem isBSPair_of_closedBall {S₁ S₂ : Set ℂ} (h₁ : IsCompact (insert 0 S₁))
    (h₂ : IsCompact (insert 0 S₂)) (hs₁ : S₁ ⊆ upperHalfPlaneSet) (hs₂ : S₂ ⊆ upperHalfPlaneSet)
    (hd : Disjoint S₁ S₂) {r : ℝ} (hr : 0 < r)
    (h : IsBSPair upperHalfPlaneSet (S₁ ∩ closedBall 0 r) (S₂ ∩ closedBall 0 r)) :
    IsBSPair upperHalfPlaneSet S₁ S₂ := by
  refine (isBSPair_inter_iff isOpen_upperHalfPlaneSet
    (isRelClosed_of_isCompact_insert h₁ hs₁) (isRelClosed_of_isCompact_insert h₂ hs₂)
    (h₁.isBounded.subset (subset_insert _ _)) hd isClosed_closedBall ?_).1 h
  rintro z ⟨hz₁, hz₂⟩
  have hz₁' := closure_minimal (subset_insert 0 S₁) h₁.isClosed hz₁
  have hz₂' := closure_minimal (subset_insert 0 S₂) h₂.isClosed hz₂
  have h0 : z = 0 := by
    rcases hz₁' with rfl | hz₁'
    · rfl
    rcases hz₂' with rfl | hz₂'
    · rfl
    exact (Set.disjoint_left.1 hd hz₁' hz₂').elim
  exact h0 ▸ interior_mono ball_subset_closedBall (by
    rw [isOpen_ball.interior_eq]; exact mem_ball_self hr)

/-- A bs-pair stays a bs-pair if the sets are replaced by parts `T_j` that are compact together with
the origin. -/
private theorem isBSPair_germ {S₁ S₂ T₁ T₂ : Set ℂ} (h₁ : IsCompact (insert 0 S₁))
    (h₂ : IsCompact (insert 0 S₂)) (hs₁ : S₁ ⊆ upperHalfPlaneSet) (hs₂ : S₂ ⊆ upperHalfPlaneSet)
    (hd : Disjoint S₁ S₂) (hT₁ : IsCompact (insert 0 T₁)) (hT₂ : IsCompact (insert 0 T₂))
    (hTS₁ : T₁ ⊆ S₁) (hTS₂ : T₂ ⊆ S₂) (h : IsBSPair upperHalfPlaneSet S₁ S₂) :
    IsBSPair upperHalfPlaneSet T₁ T₂ := by
  have h0 : ∀ S : Set ℂ, S ⊆ upperHalfPlaneSet → (0 : ℂ) ∉ S := fun S hS h ↦ by
    simpa [upperHalfPlaneSet] using hS h
  have key : ∀ {S S' T T' : Set ℂ}, T ⊆ S → T' ⊆ S' → Disjoint S S' → (0 : ℂ) ∉ S →
      S ∩ (insert 0 T ∪ insert 0 T') = T := by
    intro S S' T T' hT hT' hd h0
    refine Subset.antisymm ?_ (subset_inter hT fun z hz ↦ Or.inl (Or.inr hz))
    rintro z ⟨hz, (rfl | h) | (rfl | h)⟩
    · exact (h0 hz).elim
    · exact h
    · exact (h0 hz).elim
    · exact (Set.disjoint_left.1 hd hz (hT' h)).elim
  have := h.inter isOpen_upperHalfPlaneSet (isRelClosed_of_isCompact_insert h₁ hs₁)
    (isRelClosed_of_isCompact_insert h₂ hs₂) hd (hT₁.union hT₂).isClosed
  rwa [key hTS₁ hTS₂ hd (h0 _ hs₁), union_comm,
    key hTS₂ hTS₁ hd.symm (h0 _ hs₂)] at this

/-- Only the germs at the origin matter: if the `T_j ⊆ S_j` contain the part of `S_j` in a disc
centred at `0`, then `(S₁, S₂)` is a bs-pair if and only if `(T₁, T₂)` is. -/
private theorem isBSPair_germ_iff {S₁ S₂ T₁ T₂ : Set ℂ} (h₁ : IsCompact (insert 0 S₁))
    (h₂ : IsCompact (insert 0 S₂)) (hs₁ : S₁ ⊆ upperHalfPlaneSet) (hs₂ : S₂ ⊆ upperHalfPlaneSet)
    (hd : Disjoint S₁ S₂) (hT₁ : IsCompact (insert 0 T₁)) (hT₂ : IsCompact (insert 0 T₂))
    (hTS₁ : T₁ ⊆ S₁) (hTS₂ : T₂ ⊆ S₂) {r : ℝ} (hr : 0 < r) (hST₁ : S₁ ∩ closedBall 0 r ⊆ T₁)
    (hST₂ : S₂ ∩ closedBall 0 r ⊆ T₂) :
    IsBSPair upperHalfPlaneSet S₁ S₂ ↔ IsBSPair upperHalfPlaneSet T₁ T₂ := by
  refine ⟨isBSPair_germ h₁ h₂ hs₁ hs₂ hd hT₁ hT₂ hTS₁ hTS₂, fun h ↦ ?_⟩
  have key : ∀ {S T : Set ℂ}, T ⊆ S → S ∩ closedBall 0 r ⊆ T →
      T ∩ closedBall 0 r = S ∩ closedBall 0 r := fun hTS hST ↦
    Subset.antisymm (inter_subset_inter_left _ hTS) (subset_inter hST inter_subset_right)
  refine isBSPair_of_closedBall h₁ h₂ hs₁ hs₂ hd hr ?_
  rw [← key hTS₁ hST₁, ← key hTS₂ hST₂]
  exact h.inter isOpen_upperHalfPlaneSet
    (isRelClosed_of_isCompact_insert hT₁ (hTS₁.trans hs₁))
    (isRelClosed_of_isCompact_insert hT₂ (hTS₂.trans hs₂)) (hd.mono hTS₁ hTS₂) isClosed_closedBall

/-- The image of `(0, b]` under a curve from the origin is compact together with the origin. -/
private theorem isCompact_insert_image {F : ℝ → ℂ} {b : ℝ} (hb : 0 ≤ b)
    (hF : ContinuousOn F (Icc 0 b)) (h0 : F 0 = 0) : IsCompact (insert 0 (F '' Ioc 0 b)) := by
  have h : F '' Icc 0 b = insert 0 (F '' Ioc 0 b) := by
    rw [← insert_left_Ioc hb, image_insert_eq, h0]
  exact h ▸ isCompact_Icc.image_of_continuousOn hF

/-- The graph of a flat function over `(0, b]` is compact together with the origin. -/
private theorem isCompact_insert_graph {φ : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b) (hφ : IsFlatAtZero φ b) :
    IsCompact (insert 0 (graphPt φ '' Ioc 0 b)) :=
  isCompact_insert_image hb
    (continuous_ofReal.continuousOn.add
      ((continuous_ofReal.comp_continuousOn hφ.contDiffOn.continuousOn).mul continuousOn_const))
    (by simp [graphPt, hφ.map_zero])

/-- A positive graph lies in the upper half-plane. -/
private theorem graphPt_image_subset {φ : ℝ → ℝ} {b : ℝ} (h : ∀ t ∈ Ioc 0 b, 0 < φ t) :
    graphPt φ '' Ioc 0 b ⊆ upperHalfPlaneSet := by
  rintro z ⟨t, ht, rfl⟩
  simpa [upperHalfPlaneSet, graphPt] using h t ht

/-- Distinct graphs: one function is below the other one. -/
private theorem forall_lt_or_forall_gt {φ₁ φ₂ : ℝ → ℝ} {b : ℝ} (h₁ : ContinuousOn φ₁ (Icc 0 b))
    (h₂ : ContinuousOn φ₂ (Icc 0 b)) (hne : ∀ t ∈ Ioc 0 b, φ₁ t ≠ φ₂ t) :
    (∀ t ∈ Ioc 0 b, φ₁ t < φ₂ t) ∨ ∀ t ∈ Ioc 0 b, φ₂ t < φ₁ t := by
  refine or_iff_not_imp_left.2 fun h s hs ↦ ?_
  push Not at h
  obtain ⟨t, ht, hle⟩ := h
  by_contra hs'
  have hsub : uIcc s t ⊆ Ioc 0 b := (ordConnected_Ioc).uIcc_subset hs ht
  have hc : ContinuousOn (fun x ↦ φ₂ x - φ₁ x) (uIcc s t) :=
    (h₂.sub h₁).mono (hsub.trans Ioc_subset_Icc_self)
  have h0 : (0 : ℝ) ∈ uIcc (φ₂ s - φ₁ s) (φ₂ t - φ₁ t) :=
    mem_uIcc.2 (Or.inr ⟨sub_nonpos.2 hle, sub_nonneg.2 (not_lt.1 hs')⟩)
  obtain ⟨x, hx, h⟩ := intermediate_value_uIcc hc h0
  exact hne x (hsub hx) (sub_eq_zero.1 h).symm

/-! ### The graphs of two positive functions -/

/-- `liminf (φ₂ - φ₁) / φ₁ = 0` implies `liminf (φ₂ - φ₁) / φ₂ = 0`, in the form needed when the
roles of the two graphs are exchanged: here `f = (φ₁ - φ₂) / φ₁`. -/
private theorem liminf_div_one_sub_eq_zero {f g : ℝ → ℝ} {l : Filter ℝ}
    (h : ∀ᶠ t in l, 0 ≤ f t ∧ f t < 1 ∧ g t = f t / (1 - f t))
    (hf : liminf (fun t ↦ (f t : EReal)) l ≤ 0) :
    liminf (fun t ↦ (g t : EReal)) l = 0 := by
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun a ha ↦ ?_) ?_
  · obtain ⟨q, hq0, hqa⟩ := EReal.exists_between_coe_real ha
    have hq : 0 < q := by exact_mod_cast hq0
    refine le_trans (liminf_le_of_frequently_le ?_) hqa.le
    have hfreq : ∃ᶠ t in l, (f t : EReal) < ((q / (1 + q) : ℝ) : EReal) :=
      frequently_lt_of_liminf_lt (by isBoundedDefault)
        (hf.trans_lt (by exact_mod_cast div_pos hq (by linarith)))
    refine (hfreq.and_eventually h).mono fun t ⟨h1, h2, h3, h4⟩ ↦ ?_
    rw [EReal.coe_lt_coe_iff, lt_div_iff₀ (by linarith)] at h1
    rw [EReal.coe_le_coe_iff, h4, div_le_iff₀ (sub_pos.2 h3)]
    linarith
  · refine le_liminf_of_le (by isBoundedDefault) (h.mono fun t ⟨h1, h2, h3⟩ ↦ ?_)
    exact_mod_cast h3 ▸ div_nonneg h1 (sub_pos.2 h2).le

/-- Two graphs with `liminf |φ₁ - φ₂| / φ₁ ≤ 0` do not form a bs-pair (Theorem 6). -/
private theorem not_isBSPair_graphs {φ₁ φ₂ : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hφ₁ : IsHolderFlatAtZero φ₁ b) (hφ₂ : IsHolderFlatAtZero φ₂ b)
    (hp₁ : ∀ t ∈ Ioc 0 b, 0 < φ₁ t) (hp₂ : ∀ t ∈ Ioc 0 b, 0 < φ₂ t)
    (hne : ∀ t ∈ Ioc 0 b, φ₁ t ≠ φ₂ t)
    (hlim : liminf (fun t ↦ ((|φ₁ t - φ₂ t| / φ₁ t : ℝ) : EReal)) (𝓝[>] 0) ≤ 0) :
    ¬ IsBSPair upperHalfPlaneSet (graphPt φ₁ '' Ioc 0 b) (graphPt φ₂ '' Ioc 0 b) := by
  have h0 : (0 : ℂ) ∉ upperHalfPlaneSet := by simp [upperHalfPlaneSet]
  have hsec : upperSector 1 ∩ ball 0 1 ⊆ upperHalfPlaneSet := fun z hz ↦ hz.1.2.1
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioc 0 b := Ioc_mem_nhdsGT hb
  rcases forall_lt_or_forall_gt hφ₁.contDiffOn.continuousOn hφ₂.contDiffOn.continuousOn hne with
    hlt | hlt
  · refine theorem6 isOpen_upperHalfPlaneSet h0 hb hφ₁ hφ₂ hp₁ hlt ?_ one_pos one_pos hsec
      (graphPt_image_subset hp₁) (graphPt_image_subset hp₂)
    refine le_antisymm (le_trans (le_of_eq (liminf_congr (hev.mono fun t ht ↦ ?_))) hlim)
      (le_liminf_of_le (by isBoundedDefault) (hev.mono fun t ht ↦ ?_))
    · rw [abs_sub_comm, abs_of_pos (sub_pos.2 (hlt t ht))]
    · exact_mod_cast div_nonneg (sub_pos.2 (hlt t ht)).le (hp₁ t ht).le
  · refine fun h ↦ theorem6 isOpen_upperHalfPlaneSet h0 hb hφ₂ hφ₁ hp₂ hlt ?_ one_pos one_pos hsec
      (graphPt_image_subset hp₂) (graphPt_image_subset hp₁) h.symm
    refine liminf_div_one_sub_eq_zero (f := fun t ↦ |φ₁ t - φ₂ t| / φ₁ t) (hev.mono fun t ht ↦ ?_)
      hlim
    have h1 := hp₁ t ht
    have h2 := hp₂ t ht
    have h3 := sub_pos.2 (hlt t ht)
    simp only [abs_of_pos h3]
    refine ⟨div_nonneg h3.le h1.le, (div_lt_one h1).2 (by linarith), ?_⟩
    rw [one_sub_div h1.ne', sub_sub_cancel, div_div_div_cancel_right₀ h1.ne']

/-- Two graphs with `liminf |φ₁ - φ₂| / φ₁ > 0` form a bs-pair (Theorem 4). -/
private theorem isBSPair_graphs {φ₁ φ₂ : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hφ₁ : IsHolderFlatAtZero φ₁ b) (hφ₂ : IsHolderFlatAtZero φ₂ b)
    (hp₁ : ∀ t ∈ Ioc 0 b, 0 < φ₁ t) (hp₂ : ∀ t ∈ Ioc 0 b, 0 < φ₂ t)
    (hne : ∀ t ∈ Ioc 0 b, φ₁ t ≠ φ₂ t)
    (hlim : 0 < liminf (fun t ↦ ((|φ₁ t - φ₂ t| / φ₁ t : ℝ) : EReal)) (𝓝[>] 0)) :
    IsBSPair upperHalfPlaneSet (graphPt φ₁ '' Ioc 0 b) (graphPt φ₂ '' Ioc 0 b) := by
  obtain ⟨a, ha0, ha⟩ := EReal.exists_between_coe_real hlim
  have ha0' : 0 < a := by exact_mod_cast ha0
  set l := min a (1 / 2)
  have hl0 : 0 < l := lt_min ha0' (by norm_num)
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), l < |φ₁ t - φ₂ t| / φ₁ t := by
    refine (eventually_lt_of_lt_liminf ha (by isBoundedDefault)).mono fun t ht ↦ ?_
    exact (min_le_left _ _).trans_lt (EReal.coe_lt_coe_iff.1 ht)
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hev
  set c := min u b
  have hc0 : 0 < c := lt_min hu hb
  have hcb : c ≤ b := min_le_right _ _
  have hIoc : Ioc 0 c ⊆ Ioc 0 b := Ioc_subset_Ioc_right hcb
  have hΔ : ∀ t ∈ Ioc 0 c, l * φ₁ t ≤ |φ₁ t - φ₂ t| := fun t ht ↦ by
    have h : l < |φ₁ t - φ₂ t| / φ₁ t := hsub ⟨ht.1, ht.2.trans (min_le_left _ _)⟩
    rw [lt_div_iff₀ (hp₁ t (hIoc ht))] at h
    exact h.le
  have h₁ := hφ₁.mono hc0 hcb
  have h₂ := hφ₂.mono hc0 hcb
  have hK₁ := isCompact_insert_graph hb.le hφ₁.toIsFlatAtZero
  have hK₂ := isCompact_insert_graph hb.le hφ₂.toIsFlatAtZero
  have hT₁ := isCompact_insert_graph hc0.le h₁.toIsFlatAtZero
  have hT₂ := isCompact_insert_graph hc0.le h₂.toIsFlatAtZero
  have hs₁ := graphPt_image_subset hp₁
  have hs₂ := graphPt_image_subset hp₂
  have hd : Disjoint (graphPt φ₁ '' Ioc 0 b) (graphPt φ₂ '' Ioc 0 b) := by
    rw [Set.disjoint_left]
    rintro z ⟨t, ht, rfl⟩ ⟨s, -, hs⟩
    have h1 : s = t := by simpa [graphPt] using congrArg Complex.re hs
    have h2 : φ₂ t = φ₁ t := by simpa [graphPt, h1] using congrArg Complex.im hs
    exact hne t ht h2.symm
  have hgerm : ∀ φ : ℝ → ℝ, graphPt φ '' Ioc 0 b ∩ closedBall 0 c ⊆ graphPt φ '' Ioc 0 c := by
    rintro φ z ⟨⟨t, ht, rfl⟩, hz⟩
    refine ⟨t, ⟨ht.1, ?_⟩, rfl⟩
    have h1 : (graphPt φ t).re = t := by simp [graphPt]
    exact h1 ▸ (re_le_norm _).trans (mem_closedBall_zero_iff.1 hz)
  refine (isBSPair_germ_iff hK₁ hK₂ hs₁ hs₂ hd hT₁ hT₂ (image_mono hIoc) (image_mono hIoc) hc0
    (hgerm φ₁) (hgerm φ₂)).2 ?_
  obtain ⟨L₁, hL₁⟩ := h₁.contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _)
    isCompact_Icc
  obtain ⟨L₂, hL₂⟩ := h₂.contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _)
    isCompact_Icc
  have hr₁ := isRelClosed_of_isCompact_insert hT₁ ((image_mono hIoc).trans hs₁)
  have hr₂ := isRelClosed_of_isCompact_insert hT₂ ((image_mono hIoc).trans hs₂)
  have hb₁ := hT₁.isBounded.subset (subset_insert _ _)
  have hb₂ := hT₂.isBounded.subset (subset_insert _ _)
  have hbelow : ∀ φ : ℝ → ℝ, ∀ z ∈ graphPt φ '' Ioc 0 c, z.re ∈ Ioc 0 c ∧ z.im = φ z.re := by
    rintro φ z ⟨t, ht, rfl⟩
    simpa [graphPt] using ht
  rcases forall_lt_or_forall_gt h₁.contDiffOn.continuousOn h₂.contDiffOn.continuousOn
    (fun t ht ↦ hne t (hIoc ht)) with hlt | hlt
  · refine isBSPair_of_graphs isOpen_upperHalfPlaneSet Subset.rfl hr₁ hr₂ hb₁ hb₂ (l := l) hc0
      (hL₁.weaken (le_max_left L₁ L₂)) (hL₂.weaken (le_max_right L₁ L₂)) h₁.map_zero h₂.map_zero
      (fun t ht ↦ hp₁ t (hIoc ht)) hl0 (fun t ht ↦ ?_)
      (fun z hz ↦ ⟨(hbelow _ z hz).1, (hbelow _ z hz).2.le⟩)
      (fun z hz ↦ Or.inr ⟨(hbelow _ z hz).1.2, (hbelow _ z hz).2.ge⟩)
    have := hΔ t ht
    rwa [abs_sub_comm, abs_of_pos (sub_pos.2 (hlt t ht))] at this
  · refine (isBSPair_of_graphs isOpen_upperHalfPlaneSet Subset.rfl hr₂ hr₁ hb₂ hb₁ (l := l) hc0
      (hL₂.weaken (le_max_right L₁ L₂)) (hL₁.weaken (le_max_left L₁ L₂)) h₂.map_zero h₁.map_zero
      (fun t ht ↦ hp₂ t (hIoc ht)) hl0 (fun t ht ↦ ?_)
      (fun z hz ↦ ⟨(hbelow _ z hz).1, (hbelow _ z hz).2.le⟩)
      (fun z hz ↦ Or.inr ⟨(hbelow _ z hz).1.2, (hbelow _ z hz).2.ge⟩)).symm
    have := hΔ t ht
    rw [abs_of_pos (sub_pos.2 (hlt t ht))] at this
    exact (mul_le_mul_of_nonneg_left (hlt t ht).le hl0.le).trans this

/-- The criterion for the graphs `{st + iφ_j(t)}`, `s = ±1`: for `s = -1` reflect in the imaginary
axis. -/
private theorem isBSPair_sign_graphs_iff {φ₁ φ₂ : ℝ → ℝ} {s b : ℝ} (hs : |s| = 1) (hb : 0 < b)
    (hφ₁ : IsHolderFlatAtZero φ₁ b) (hφ₂ : IsHolderFlatAtZero φ₂ b)
    (hp₁ : ∀ t ∈ Ioc 0 b, 0 < φ₁ t) (hp₂ : ∀ t ∈ Ioc 0 b, 0 < φ₂ t)
    (hne : ∀ t ∈ Ioc 0 b, φ₁ t ≠ φ₂ t) :
    IsBSPair upperHalfPlaneSet ((fun t : ℝ ↦ ((s * t : ℝ) : ℂ) + φ₁ t * I) '' Ioc 0 b)
        ((fun t : ℝ ↦ ((s * t : ℝ) : ℂ) + φ₂ t * I) '' Ioc 0 b) ↔
      0 < liminf (fun t ↦ ((|φ₁ t - φ₂ t| / φ₁ t : ℝ) : EReal)) (𝓝[>] 0) := by
  have key : IsBSPair upperHalfPlaneSet (graphPt φ₁ '' Ioc 0 b) (graphPt φ₂ '' Ioc 0 b) ↔
      0 < liminf (fun t ↦ ((|φ₁ t - φ₂ t| / φ₁ t : ℝ) : EReal)) (𝓝[>] 0) :=
    ⟨fun h ↦ lt_of_not_ge fun hlim ↦ not_isBSPair_graphs hb hφ₁ hφ₂ hp₁ hp₂ hne hlim h,
      isBSPair_graphs hb hφ₁ hφ₂ hp₁ hp₂ hne⟩
  rcases (abs_eq zero_le_one).1 hs with rfl | rfl
  · simp only [one_mul]
    exact key
  · have himage : ∀ φ : ℝ → ℝ, (fun z ↦ -conj z) ''
        ((fun t : ℝ ↦ (((-1) * t : ℝ) : ℂ) + φ t * I) '' Ioc 0 b) = graphPt φ '' Ioc 0 b := by
      intro φ
      rw [image_image]
      refine image_congr fun t _ ↦ ?_
      apply Complex.ext <;> simp [graphPt]
    have hH : (fun z ↦ -conj z) '' upperHalfPlaneSet = upperHalfPlaneSet := by
      refine Subset.antisymm ?_ fun z hz ↦ ⟨-conj z, ?_, by simp⟩
      · rintro z ⟨w, hw, rfl⟩
        simpa [upperHalfPlaneSet] using hw
      · simpa [upperHalfPlaneSet] using hz
    rw [← isBSPair_neg_conj_image_iff, hH, himage, himage]
    exact key

/-! ### The arcs tangent to the real axis -/

/-- The point `st + iφ(t)`, `s = ±1`, has real part of modulus `t`. -/
private theorem le_norm_of_sign {s t y : ℝ} (hs : |s| = 1) (ht : 0 ≤ t) :
    t ≤ ‖((s * t : ℝ) : ℂ) + y * I‖ := by
  refine le_trans (le_of_eq ?_) (abs_re_le_norm _)
  simp [abs_mul, hs, abs_of_nonneg ht]

/-- A description of a set as a graph near the origin persists on smaller intervals and discs. -/
private theorem germ_restrict {S : Set ℂ} {φ : ℝ → ℝ} {s b b' δ δ' : ℝ} (hs : |s| = 1)
    (hb : b' ≤ b) (hδ : δ' ≤ δ) (hδb : δ' ≤ b')
    (h : S ∩ ball 0 δ =
      (fun t : ℝ ↦ ((s * t : ℝ) : ℂ) + φ t * I) '' Ioc 0 b ∩ ball 0 δ) :
    S ∩ ball 0 δ' =
      (fun t : ℝ ↦ ((s * t : ℝ) : ℂ) + φ t * I) '' Ioc 0 b' ∩ ball 0 δ' := by
  have hsub : ball (0 : ℂ) δ' ⊆ ball 0 δ := ball_subset_ball hδ
  ext z
  constructor
  · rintro ⟨hz, hzδ⟩
    obtain ⟨⟨t, ht, rfl⟩, -⟩ := h.subset ⟨hz, hsub hzδ⟩
    refine ⟨⟨t, ⟨ht.1, ?_⟩, rfl⟩, hzδ⟩
    exact (le_norm_of_sign hs ht.1.le).trans ((mem_ball_zero_iff.1 hzδ).le.trans hδb)
  · rintro ⟨⟨t, ht, rfl⟩, hzδ⟩
    exact ⟨(h.superset ⟨⟨t, ⟨ht.1, ht.2.trans hb⟩, rfl⟩, hsub hzδ⟩).1, hzδ⟩

/-- Multiplication by a sign preserves condition (17). -/
private theorem IsHolderFlatAtZero.sign_mul {φ : ℝ → ℝ} {b s : ℝ} (hb : 0 < b)
    (hφ : IsHolderFlatAtZero φ b) (hs : |s| = 1) : IsHolderFlatAtZero (fun t ↦ s * φ t) b := by
  have hd : ∀ x ∈ Icc 0 b, derivWithin (fun t ↦ s * φ t) (Icc 0 b) x =
      s * derivWithin φ (Icc 0 b) x := fun x _ ↦ derivWithin_const_mul_field s
  have h0 := left_mem_Icc.2 hb.le
  obtain ⟨ε, H, hε, hH⟩ := hφ.holder
  refine ⟨⟨contDiffOn_const.mul hφ.contDiffOn, by simp [hφ.map_zero], ?_⟩, ε, H, hε,
    fun x hx y hy ↦ ?_⟩
  · rw [hd 0 h0, hφ.derivWithin_zero, mul_zero]
  · rw [hd x hx, hd y hy, ← mul_sub, abs_mul, hs, one_mul]
    exact hH x hx y hy

/-- An arc with a real tangent `s` is near the origin a graph `{st + iφ(t)}`. -/
private theorem IsArc.exists_graph_of_real (hγ : IsArc γ) {s : ℝ} (hs : |s| = 1)
    (hτ : unitTangent γ = s) :
    ∃ (b δ : ℝ) (φ : ℝ → ℝ), 0 < b ∧ 0 < δ ∧ IsHolderFlatAtZero φ b ∧
      trajectory γ ∩ ball 0 δ =
        (fun t : ℝ ↦ ((s * t : ℝ) : ℂ) + φ t * I) '' Ioc 0 b ∩ ball 0 δ := by
  obtain ⟨b, δ, φ, hb, hδ, hφ, hmem, hball⟩ := hγ.exists_graph
  have heq : ∀ t : ℝ, unitTangent γ * graphPt φ t =
      ((s * t : ℝ) : ℂ) + ((s * φ t : ℝ) : ℂ) * I := fun t ↦ by
    rw [hτ, graphPt]
    push_cast
    ring
  refine ⟨b, δ, fun t ↦ s * φ t, hb, hδ, hφ.sign_mul hb hs, ?_⟩
  ext z
  constructor
  · rintro ⟨hz, hzδ⟩
    obtain ⟨t, ht, rfl⟩ := hball z ⟨hz, hzδ⟩
    exact ⟨⟨t, ht, (heq t).symm⟩, hzδ⟩
  · rintro ⟨⟨t, ht, rfl⟩, hzδ⟩
    have h := hmem t ht
    rw [heq t] at h
    exact ⟨h, hzδ⟩

/-- The criterion of Theorem 7, II(b), for any descriptions of the arcs as graphs near `0`. -/
private theorem isBSPair_iff_of_germs (hγ₁ : IsArc γ₁) (hγ₂ : IsArc γ₂)
    (hd : Disjoint (trajectory γ₁) (trajectory γ₂)) {s b δ : ℝ} {φ₁ φ₂ : ℝ → ℝ} (hs : |s| = 1)
    (hb : 0 < b) (hδ : 0 < δ) (h₁ : IsHolderFlatAtZero φ₁ b) (h₂ : IsHolderFlatAtZero φ₂ b)
    (e₁ : trajectory γ₁ ∩ ball 0 δ =
      (fun t : ℝ ↦ ((s * t : ℝ) : ℂ) + φ₁ t * I) '' Ioc 0 b ∩ ball 0 δ)
    (e₂ : trajectory γ₂ ∩ ball 0 δ =
      (fun t : ℝ ↦ ((s * t : ℝ) : ℂ) + φ₂ t * I) '' Ioc 0 b ∩ ball 0 δ) :
    IsBSPair upperHalfPlaneSet (trajectory γ₁) (trajectory γ₂) ↔
      0 < liminf (fun t ↦ ((|φ₁ t - φ₂ t| / φ₁ t : ℝ) : EReal)) (𝓝[>] 0) := by
  set F : (ℝ → ℝ) → ℝ → ℂ := fun φ t ↦ ((s * t : ℝ) : ℂ) + φ t * I with hF
  have hFc : ∀ φ : ℝ → ℝ, IsHolderFlatAtZero φ b → ContinuousOn (F φ) (Icc 0 b) := fun φ hφ ↦
    (continuous_ofReal.comp (continuous_const.mul continuous_id)).continuousOn.add
      ((continuous_ofReal.comp_continuousOn hφ.contDiffOn.continuousOn).mul continuousOn_const)
  have hF0 : ∀ φ : ℝ → ℝ, IsHolderFlatAtZero φ b → F φ 0 = 0 := fun φ hφ ↦ by
    simp [hF, hφ.map_zero]
  have hsmall : ∀ φ : ℝ → ℝ, IsHolderFlatAtZero φ b →
      ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioc 0 b ∧ F φ t ∈ ball 0 δ := fun φ hφ ↦ by
    have h := (hFc φ hφ 0 (left_mem_Icc.2 hb.le)).tendsto
    rw [hF0 φ hφ] at h
    have h' := h.mono_left (nhdsWithin_mono 0 Ioc_subset_Icc_self)
    rw [nhdsWithin_Ioc_eq_nhdsGT hb] at h'
    have hI : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioc 0 b := Ioc_mem_nhdsGT hb
    exact hI.and (h'.eventually (ball_mem_nhds 0 hδ))
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1
    ((hsmall φ₁ h₁).and (hsmall φ₂ h₂))
  set c := min u b
  have hc0 : 0 < c := lt_min hu hb
  have hcb : c ≤ b := min_le_right _ _
  have hmem : ∀ t ∈ Ioc 0 c, F φ₁ t ∈ trajectory γ₁ ∧ F φ₂ t ∈ trajectory γ₂ := fun t ht ↦ by
    obtain ⟨⟨htb, a₁⟩, -, a₂⟩ := hsub ⟨ht.1, ht.2.trans (min_le_left _ _)⟩
    exact ⟨(e₁.superset ⟨⟨t, htb, rfl⟩, a₁⟩).1, (e₂.superset ⟨⟨t, htb, rfl⟩, a₂⟩).1⟩
  have hsub₁ : F φ₁ '' Ioc 0 c ⊆ trajectory γ₁ := image_subset_iff.2 fun t ht ↦ (hmem t ht).1
  have hsub₂ : F φ₂ '' Ioc 0 c ⊆ trajectory γ₂ := image_subset_iff.2 fun t ht ↦ (hmem t ht).2
  set r := min (δ / 2) c
  have hr0 : 0 < r := lt_min (half_pos hδ) hc0
  have hgerm : ∀ (S : Set ℂ) (φ : ℝ → ℝ), S ∩ ball 0 δ = F φ '' Ioc 0 b ∩ ball 0 δ →
      S ∩ closedBall 0 r ⊆ F φ '' Ioc 0 c := by
    rintro S φ e z ⟨hz, hzr⟩
    have hzr' := mem_closedBall_zero_iff.1 hzr
    obtain ⟨⟨t, ht, rfl⟩, -⟩ := e.subset ⟨hz, mem_ball_zero_iff.2
      (hzr'.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ)))⟩
    exact ⟨t, ⟨ht.1, (le_norm_of_sign hs ht.1.le).trans (hzr'.trans (min_le_right _ _))⟩, rfl⟩
  have hcpt : ∀ φ : ℝ → ℝ, IsHolderFlatAtZero φ b → IsCompact (insert 0 (F φ '' Ioc 0 c)) :=
    fun φ hφ ↦ isCompact_insert_image hc0.le ((hFc φ hφ).mono (Icc_subset_Icc_right hcb))
      (hF0 φ hφ)
  rw [isBSPair_germ_iff hγ₁.isCompact_insert_trajectory hγ₂.isCompact_insert_trajectory
    hγ₁.trajectory_subset hγ₂.trajectory_subset hd (hcpt φ₁ h₁) (hcpt φ₂ h₂) hsub₁ hsub₂ hr0
    (hgerm _ φ₁ e₁) (hgerm _ φ₂ e₂)]
  have hpos : ∀ (φ : ℝ → ℝ) (γ : ℝ → ℂ), IsArc γ → F φ '' Ioc 0 c ⊆ trajectory γ →
      ∀ t ∈ Ioc 0 c, 0 < φ t := fun φ γ hγ h t ht ↦ by
    have h' : 0 < (F φ t).im := hγ.trajectory_subset (h ⟨t, ht, rfl⟩)
    simpa [hF] using h'
  have hne : ∀ t ∈ Ioc 0 c, φ₁ t ≠ φ₂ t := fun t ht h ↦ by
    refine Set.disjoint_left.1 hd (hmem t ht).1 ?_
    have : F φ₁ t = F φ₂ t := by simp only [hF, h]
    exact this ▸ (hmem t ht).2
  exact isBSPair_sign_graphs_iff hs hc0 (h₁.mono hc0 hcb) (h₂.mono hc0 hcb)
    (hpos φ₁ γ₁ hγ₁ hsub₁) (hpos φ₂ γ₂ hγ₂ hsub₂) hne

/-! ### Theorem 7 -/

/-- The unit tangent points into the closed upper half-plane. -/
private theorem IsArc.unitTangent_im_nonneg (hγ : IsArc γ) : 0 ≤ (unitTangent γ).im := by
  obtain ⟨b, δ, φ, hb, -, hφ, hmem, -⟩ := hγ.exists_graph
  set τ := unitTangent γ
  have hslope := hφ.tendsto_div hb
  have hlim : Tendsto (fun t ↦ τ.im + τ.re * (φ t / t)) (𝓝[>] 0) (𝓝 τ.im) := by
    simpa using (hslope.const_mul τ.re).const_add τ.im
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioc_mem_nhdsGT hb] with t ht
  have h := hγ.trajectory_subset (hmem t ht)
  have him : (τ * graphPt φ t).im = t * (τ.im + τ.re * (φ t / t)) := by
    have := ht.1.ne'
    simp [graphPt]
    field_simp
    ring
  change 0 < (τ * graphPt φ t).im at h
  rw [him] at h
  exact (pos_of_mul_pos_right h ht.1.le).le

/-- Near the origin the points of an arc are `t τ (1 + iρ)` with `ρ` small: a property of this
kind holds for them. -/
private theorem IsArc.exists_closedBall_forall (hγ : IsArc γ) {P : ℂ → Prop}
    (hP : ∀ᶠ ρ : ℝ in 𝓝 0, ∀ t : ℝ, 0 < t → t * (unitTangent γ * (1 + ρ * I)) ∈
      upperHalfPlaneSet → P (t * (unitTangent γ * (1 + ρ * I)))) :
    ∃ r : ℝ, 0 < r ∧ ∀ z ∈ trajectory γ ∩ closedBall 0 r, P z := by
  obtain ⟨b, δ, φ, hb, hδ, hφ, -, hball⟩ := hγ.exists_graph
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1
    ((hφ.tendsto_div hb).eventually hP)
  refine ⟨min u (δ / 2), lt_min hu (half_pos hδ), fun z hz ↦ ?_⟩
  have hzr := mem_closedBall_zero_iff.1 hz.2
  obtain ⟨t, ht, rfl⟩ := hball z ⟨hz.1, mem_ball_zero_iff.2
    (hzr.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ)))⟩
  have htu : t ≤ u := by
    have h1 : (graphPt φ t).re = t := by simp [graphPt]
    rw [norm_mul, hγ.norm_unitTangent, one_mul] at hzr
    exact h1 ▸ (re_le_norm _).trans (hzr.trans (min_le_left _ _))
  have heq : unitTangent γ * graphPt φ t =
      t * (unitTangent γ * (1 + ((φ t / t : ℝ) : ℂ) * I)) := by
    have : (t : ℂ) ≠ 0 := by exact_mod_cast ht.1.ne'
    rw [graphPt, ofReal_div]
    field_simp
  have h := hγ.trajectory_subset hz.1
  rw [heq] at h ⊢
  exact hsub ⟨ht.1, htu⟩ t ht.1 h

/-- A ray that separates two directions of the upper half-plane: the function `ξ ↦ c max(ξ, 0)`
of Theorem 4. -/
private theorem exists_slope {a₁ a₂ b₁ b₂ : ℝ} (hna : a₁ ^ 2 + a₂ ^ 2 = 1)
    (hnb : b₁ ^ 2 + b₂ ^ 2 = 1) (ha₂ : 0 ≤ a₂) (hb₂ : 0 ≤ b₂) (ha₁ : 0 < a₁) (hlt : b₁ < a₁) :
    ∃ c μ : ℝ, 0 < c ∧ 0 < μ ∧ a₂ < c * a₁ ∧ (b₁ < 0 ∨ (1 + μ) * (c * max b₁ 0) < b₂) := by
  have hm : 0 ≤ a₂ / a₁ := div_nonneg ha₂ ha₁.le
  have ha : a₂ / a₁ * a₁ = a₂ := div_mul_cancel₀ _ ha₁.ne'
  rcases lt_trichotomy b₁ 0 with hb | rfl | hb
  · refine ⟨a₂ / a₁ + 1, 1, by linarith, one_pos, by nlinarith, Or.inl hb⟩
  · have : b₂ = 1 := by nlinarith
    exact ⟨a₂ / a₁ + 1, 1, by linarith, one_pos, by nlinarith, Or.inr (by simp [this])⟩
  · have hb₂' : a₂ < b₂ := by nlinarith
    have hlt' : a₂ / a₁ < b₂ / b₁ := by
      rw [div_lt_div_iff₀ ha₁ hb]
      exact (mul_le_mul_of_nonneg_left hlt.le ha₂).trans_lt (mul_lt_mul_of_pos_right hb₂' ha₁)
    set c := (2 * (a₂ / a₁) + b₂ / b₁) / 3 with hc
    have hc0 : 0 < c := by
      have : 0 < b₂ / b₁ := hm.trans_lt hlt'
      positivity
    have h1 : a₂ / a₁ < c := by rw [hc]; linarith
    have h2 : c < b₂ / b₁ := by rw [hc]; linarith
    have h3 : c * b₁ < b₂ := (lt_div_iff₀ hb).1 h2
    refine ⟨c, (b₂ - c * b₁) / (2 * (c * b₁)), hc0, div_pos (sub_pos.2 h3) (by positivity),
      ha ▸ mul_lt_mul_of_pos_right h1 ha₁, Or.inr ?_⟩
    have : (1 + (b₂ - c * b₁) / (2 * (c * b₁))) * (c * b₁) = (b₂ + c * b₁) / 2 := by
      have := hb.ne'
      have := hc0.ne'
      field_simp
      ring
    rw [max_eq_left hb.le, this]
    linarith

/-- Two arcs whose tangents are separated by the graph of `ξ ↦ c max(σξ, 0)`: Theorem 4 and the
localization theorem. -/
private theorem isBSPair_of_slope (hγ₁ : IsArc γ₁) (hγ₂ : IsArc γ₂)
    (hd : Disjoint (trajectory γ₁) (trajectory γ₂)) {σ c μ : ℝ} (hσ : |σ| = 1) (hc : 0 < c)
    (hμ : 0 < μ) (h₁ : (unitTangent γ₁).im < c * (σ * (unitTangent γ₁).re))
    (h₂ : σ * (unitTangent γ₂).re < 0 ∨
      (1 + μ) * (c * max (σ * (unitTangent γ₂).re) 0) < (unitTangent γ₂).im) :
    IsBSPair upperHalfPlaneSet (trajectory γ₁) (trajectory γ₂) := by
  set g : ℝ → ℝ := fun ξ ↦ c * max (σ * ξ) 0 with hg
  have hcont : ∀ τ : ℂ, Tendsto (fun ρ : ℝ ↦ τ * (1 + ρ * I)) (𝓝 0) (𝓝 τ) := fun τ ↦ by
    have : Continuous fun ρ : ℝ ↦ τ * (1 + ρ * I) :=
      continuous_const.mul (continuous_const.add (continuous_ofReal.mul continuous_const))
    simpa using this.tendsto 0
  have hre : ∀ τ : ℂ, Tendsto (fun ρ : ℝ ↦ σ * (τ * (1 + ρ * I)).re) (𝓝 0) (𝓝 (σ * τ.re)) :=
    fun τ ↦ ((Complex.continuous_re.tendsto _).comp (hcont τ)).const_mul σ
  have him : ∀ τ : ℂ, Tendsto (fun ρ : ℝ ↦ (τ * (1 + ρ * I)).im) (𝓝 0) (𝓝 τ.im) :=
    fun τ ↦ (Complex.continuous_im.tendsto _).comp (hcont τ)
  have hhom : ∀ (t : ℝ) (w : ℂ), 0 < t → g (t * w).re = t * (c * max (σ * w.re) 0) := by
    intro t w ht
    have h : max (t * (σ * w.re)) 0 = t * max (σ * w.re) 0 := by
      rw [mul_max_of_nonneg _ _ ht.le, mul_zero]
    simp only [hg, re_ofReal_mul]
    rw [mul_left_comm σ, h, mul_left_comm]
  obtain ⟨r₁, hr₁, hS₁⟩ : ∃ r : ℝ, 0 < r ∧ ∀ z ∈ trajectory γ₁ ∩ closedBall 0 r,
      z.im < g z.re := by
    refine hγ₁.exists_closedBall_forall (P := fun z ↦ z.im < g z.re) ?_
    have h := (him (unitTangent γ₁)).eventually_lt ((hre (unitTangent γ₁)).const_mul c) h₁
    refine h.mono fun ρ hρ t ht _ ↦ ?_
    rw [hhom t _ ht, im_ofReal_mul]
    exact mul_lt_mul_of_pos_left (hρ.trans_le
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hc.le)) ht
  obtain ⟨r₂, hr₂, hS₂⟩ : ∃ r : ℝ, 0 < r ∧ ∀ z ∈ trajectory γ₂ ∩ closedBall 0 r,
      (1 + μ) * g z.re < z.im := by
    refine hγ₂.exists_closedBall_forall (P := fun z ↦ (1 + μ) * g z.re < z.im) ?_
    rcases h₂ with h₂ | h₂
    · refine ((hre (unitTangent γ₂)).eventually_lt_const h₂).mono fun ρ hρ t ht hz ↦ ?_
      rw [hhom t _ ht, max_eq_right hρ.le, mul_zero, mul_zero, mul_zero]
      exact hz
    · have h := ((((hre (unitTangent γ₂)).max (tendsto_const_nhds (x := (0 : ℝ)))).const_mul
        c).const_mul (1 + μ)).eventually_lt (him (unitTangent γ₂)) h₂
      refine h.mono fun ρ hρ t ht _ ↦ ?_
      rw [hhom t _ ht, im_ofReal_mul, mul_left_comm]
      exact mul_lt_mul_of_pos_left hρ ht
  set r := min r₁ r₂
  have hr0 : 0 < r := lt_min hr₁ hr₂
  have hK₁ := hγ₁.isCompact_insert_trajectory
  have hK₂ := hγ₂.isCompact_insert_trajectory
  have hrc : ∀ {γ : ℝ → ℂ}, IsArc γ →
      IsRelClosed (trajectory γ ∩ closedBall 0 r) upperHalfPlaneSet := fun hγ ↦
     hγ.isRelClosed_trajectory.inter_isClosed isClosed_closedBall
  have hbd : ∀ S : Set ℂ, Bornology.IsBounded (S ∩ closedBall 0 r) := fun S ↦
    isBounded_closedBall.subset inter_subset_right
  have hL : LipschitzWith c.toNNReal g := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.coe_toNNReal _ hc.le, Real.dist_eq, Real.dist_eq, hg]
    simp only
    rw [← mul_sub, abs_mul, abs_of_pos hc]
    refine mul_le_mul_of_nonneg_left ((abs_max_sub_max_le_abs _ _ _).trans_eq ?_) hc.le
    rw [← mul_sub, abs_mul, hσ, one_mul]
  refine isBSPair_of_closedBall hK₁ hK₂ hγ₁.trajectory_subset hγ₂.trajectory_subset hd hr0 ?_
  exact theorem4 isOpen_upperHalfPlaneSet Subset.rfl (hrc hγ₁) (hrc hγ₂) (hbd _) (hbd _)
    (fun t ↦ mul_nonneg hc.le (le_max_right _ _)) hL hμ
    (fun z hz ↦ hS₁ z ⟨hz.1, closedBall_subset_closedBall (min_le_left _ _) hz.2⟩)
    (fun z hz ↦ hS₂ z ⟨hz.1, closedBall_subset_closedBall (min_le_right _ _) hz.2⟩)

private theorem IsArc.re_sq_add_im_sq_unitTangent (hγ : IsArc γ) :
    (unitTangent γ).re ^ 2 + (unitTangent γ).im ^ 2 = 1 := by
  rw [sq, sq, ← normSq_apply, normSq_eq_norm_sq, hγ.norm_unitTangent, one_pow]

/-- **Theorem 7, I.** If the unit tangents `τ₁`, `τ₂` at the origin are different, then `(S₁, S₂)`
is a bs-pair in `ℂ⁺`. -/
theorem theorem7_I (hγ₁ : IsArc γ₁) (hγ₂ : IsArc γ₂)
    (hd : Disjoint (trajectory γ₁) (trajectory γ₂)) (hτ : unitTangent γ₁ ≠ unitTangent γ₂) :
    IsBSPair upperHalfPlaneSet (trajectory γ₁) (trajectory γ₂) := by
  wlog hre : (unitTangent γ₂).re < (unitTangent γ₁).re generalizing γ₁ γ₂
  · refine (this hγ₂ hγ₁ hd.symm hτ.symm (lt_of_le_of_ne (not_lt.1 hre) fun h ↦ hτ ?_)).symm
    refine Complex.ext h ((pow_left_inj₀ hγ₁.unitTangent_im_nonneg hγ₂.unitTangent_im_nonneg
      two_ne_zero).1 ?_)
    have h1 := hγ₁.re_sq_add_im_sq_unitTangent
    rw [h] at h1
    linarith [hγ₂.re_sq_add_im_sq_unitTangent]
  have h₁ := hγ₁.unitTangent_im_nonneg
  have h₂ := hγ₂.unitTangent_im_nonneg
  rcases lt_or_ge 0 (unitTangent γ₁).re with h | h
  · obtain ⟨c, μ, hc, hμ, ha, hb⟩ := exists_slope hγ₁.re_sq_add_im_sq_unitTangent
      hγ₂.re_sq_add_im_sq_unitTangent h₁ h₂ h hre
    exact isBSPair_of_slope hγ₁ hγ₂ hd (σ := 1) (by simp) hc hμ (by simpa using ha)
      (by simpa using hb)
  · have ha₁ : 0 < -(unitTangent γ₂).re := by linarith
    obtain ⟨c, μ, hc, hμ, ha, hb⟩ := exists_slope (a₁ := -(unitTangent γ₂).re)
      (b₁ := -(unitTangent γ₁).re) (by rw [neg_sq]; exact hγ₂.re_sq_add_im_sq_unitTangent)
      (by rw [neg_sq]; exact hγ₁.re_sq_add_im_sq_unitTangent)
      h₂ h₁ ha₁ (neg_lt_neg hre)
    exact (isBSPair_of_slope hγ₂ hγ₁ hd.symm (σ := -1) (by simp) hc hμ (by simpa using ha)
      (by simpa using hb)).symm

/-- **Theorem 7, II(a).** If `τ₁ = τ₂` and `Im τ₁ > 0`, then `(S₁, S₂)` is not a bs-pair in `ℂ⁺`. -/
theorem theorem7_IIa (hγ₁ : IsArc γ₁) (hγ₂ : IsArc γ₂)
    (hd : Disjoint (trajectory γ₁) (trajectory γ₂)) (hτ : unitTangent γ₁ = unitTangent γ₂)
    (him : 0 < (unitTangent γ₁).im) :
    ¬ IsBSPair upperHalfPlaneSet (trajectory γ₁) (trajectory γ₂) := by
  set τ := unitTangent γ₁
  obtain ⟨b₁, δ₁, φ₁, hb₁, -, hφ₁, hmem₁, -⟩ := hγ₁.exists_graph
  obtain ⟨b₂, δ₂, φ₂, hb₂, -, hφ₂, hmem₂, -⟩ := hγ₂.exists_graph
  rw [← hτ] at hmem₂
  set b := min b₁ b₂
  have hb : 0 < b := lt_min hb₁ hb₂
  have h₁ := hφ₁.mono hb (min_le_left _ _)
  have h₂ := hφ₂.mono hb (min_le_right _ _)
  set T₁ := (fun t ↦ τ * graphPt φ₁ t) '' Ioc 0 b with hT₁def
  set T₂ := (fun t ↦ τ * graphPt φ₂ t) '' Ioc 0 b with hT₂def
  have hsub₁ : T₁ ⊆ trajectory γ₁ := by
    rintro z ⟨t, ht, rfl⟩
    exact hmem₁ t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩
  have hsub₂ : T₂ ⊆ trajectory γ₂ := by
    rintro z ⟨t, ht, rfl⟩
    exact hmem₂ t ⟨ht.1, ht.2.trans (min_le_right _ _)⟩
  have hne : ∀ t ∈ Ioc 0 b, φ₁ t ≠ φ₂ t := fun t ht h ↦ by
    refine Set.disjoint_left.1 hd (hsub₁ ⟨t, ht, rfl⟩) (hsub₂ ⟨t, ht, ?_⟩)
    simp only [graphPt, h]
  have hcont : ∀ φ : ℝ → ℝ, IsHolderFlatAtZero φ b →
      IsCompact (insert 0 ((fun t ↦ τ * graphPt φ t) '' Ioc 0 b)) := fun φ hφ ↦
    isCompact_insert_image hb.le (continuousOn_const.mul (continuous_ofReal.continuousOn.add
      ((continuous_ofReal.comp_continuousOn hφ.contDiffOn.continuousOn).mul continuousOn_const)))
      (by simp [graphPt, hφ.map_zero])
  intro hbs
  have hT := isBSPair_germ hγ₁.isCompact_insert_trajectory hγ₂.isCompact_insert_trajectory
    hγ₁.trajectory_subset hγ₂.trajectory_subset hd (hcont φ₁ h₁) (hcont φ₂ h₂) hsub₁ hsub₂ hbs
  have hτ0 : τ ≠ 0 := norm_ne_zero_iff.1 (hγ₁.norm_unitTangent ▸ one_ne_zero)
  set O : Set ℂ := {z | 0 < (τ * z).im} with hOdef
  have hO : IsOpen O :=
    isOpen_lt continuous_const (Complex.continuous_im.comp (continuous_const.mul continuous_id))
  have h0 : (0 : ℂ) ∉ O := by simp [hOdef]
  have hsubO : ∀ {T : Set ℂ} {φ : ℝ → ℝ}, T = (fun t ↦ τ * graphPt φ t) '' Ioc 0 b →
      T ⊆ upperHalfPlaneSet → graphPt φ '' Ioc 0 b ⊆ O := by
    rintro T φ rfl h z ⟨t, ht, rfl⟩
    exact h ⟨t, ht, rfl⟩
  have himage : ∀ φ : ℝ → ℝ,
      (fun z ↦ τ * z) '' (graphPt φ '' Ioc 0 b) = (fun t ↦ τ * graphPt φ t) '' Ioc 0 b :=
    fun φ ↦ image_image _ _ _
  have hgO₁ := hsubO hT₁def (hsub₁.trans hγ₁.trajectory_subset)
  have hgO₂ := hsubO hT₂def (hsub₂.trans hγ₂.trajectory_subset)
  have hbsO : IsBSPair O (graphPt φ₁ '' Ioc 0 b) (graphPt φ₂ '' Ioc 0 b) := by
    refine (isBSPair_image_iff (O := O) (O' := upperHalfPlaneSet) (φ := fun z ↦ τ * z)
      (ψ := fun z ↦ τ⁻¹ * z) (differentiableOn_id.const_mul τ) (differentiableOn_id.const_mul τ⁻¹)
      (fun z hz ↦ hz) (fun z hz ↦ ?_) (fun z _ ↦ inv_mul_cancel_left₀ hτ0 z)
      (fun z _ ↦ mul_inv_cancel_left₀ hτ0 z) hgO₁ hgO₂).1 ?_
    · change 0 < (τ * (τ⁻¹ * z)).im
      rwa [mul_inv_cancel_left₀ hτ0]
    · rw [himage, himage]
      exact hT
  have hk : 0 < τ.im / (|τ.re| + 1) := div_pos him (by positivity)
  have hsec : sector (τ.im / (|τ.re| + 1)) ∩ ball 0 1 ⊆ O := by
    rintro z ⟨⟨-, hzk⟩, -⟩
    have h1 : |τ.re * z.im| < τ.im * z.re := by
      rw [abs_mul]
      refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (abs_nonneg _)).trans_lt ?_
      rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)] at hzk
      linarith
    change 0 < (τ * z).im
    rw [mul_im]
    linarith [(abs_lt.1 h1).1]
  rcases forall_lt_or_forall_gt h₁.contDiffOn.continuousOn h₂.contDiffOn.continuousOn hne with
    hlt | hlt
  · exact theorem5 hO h0 hb h₁ h₂ hlt hk one_pos hsec hgO₁ hgO₂ hbsO
  · exact theorem5 hO h0 hb h₂ h₁ hlt hk one_pos hsec hgO₂ hgO₁ hbsO.symm

/-- **Theorem 7, II(b).** Let `τ₁ = τ₂ = s` be real (so `s = ±1`). Near the origin the arcs are
the graphs `{st + iφ_j(t) : 0 < t ≤ b}` of functions with `φ_j(0) = φ_j'(0) = 0`, and for any such
functions `(S₁, S₂)` is a bs-pair in `ℂ⁺` if and only if `liminf_{t → 0} |φ₁ - φ₂| / φ₁ > 0`. -/
theorem theorem7_IIb (hγ₁ : IsArc γ₁) (hγ₂ : IsArc γ₂)
    (hd : Disjoint (trajectory γ₁) (trajectory γ₂)) {s : ℝ}
    (hτ₁ : unitTangent γ₁ = s) (hτ₂ : unitTangent γ₂ = s) :
    (∃ (b δ : ℝ) (φ₁ φ₂ : ℝ → ℝ), 0 < b ∧ 0 < δ ∧ IsHolderFlatAtZero φ₁ b ∧
      IsHolderFlatAtZero φ₂ b ∧
      trajectory γ₁ ∩ ball 0 δ = (fun t : ℝ ↦ ((s * t : ℝ) : ℂ) + φ₁ t * I) '' Ioc 0 b ∩ ball 0 δ ∧
      trajectory γ₂ ∩ ball 0 δ =
        (fun t : ℝ ↦ ((s * t : ℝ) : ℂ) + φ₂ t * I) '' Ioc 0 b ∩ ball 0 δ) ∧
    ∀ (b δ : ℝ) (φ₁ φ₂ : ℝ → ℝ), 0 < b → 0 < δ → IsHolderFlatAtZero φ₁ b →
      IsHolderFlatAtZero φ₂ b →
      trajectory γ₁ ∩ ball 0 δ = (fun t : ℝ ↦ ((s * t : ℝ) : ℂ) + φ₁ t * I) '' Ioc 0 b ∩ ball 0 δ →
      trajectory γ₂ ∩ ball 0 δ =
        (fun t : ℝ ↦ ((s * t : ℝ) : ℂ) + φ₂ t * I) '' Ioc 0 b ∩ ball 0 δ →
      (IsBSPair upperHalfPlaneSet (trajectory γ₁) (trajectory γ₂) ↔
        0 < liminf (fun t ↦ ((|φ₁ t - φ₂ t| / φ₁ t : ℝ) : EReal)) (𝓝[>] 0)) := by
  have hs : |s| = 1 := by
    have := hγ₁.norm_unitTangent
    rwa [hτ₁, norm_real, Real.norm_eq_abs] at this
  refine ⟨?_, fun b δ φ₁ φ₂ hb hδ h₁ h₂ e₁ e₂ ↦
    isBSPair_iff_of_germs hγ₁ hγ₂ hd hs hb hδ h₁ h₂ e₁ e₂⟩
  obtain ⟨b₁, δ₁, φ₁, hb₁, hδ₁, hφ₁, e₁⟩ := hγ₁.exists_graph_of_real hs hτ₁
  obtain ⟨b₂, δ₂, φ₂, hb₂, hδ₂, hφ₂, e₂⟩ := hγ₂.exists_graph_of_real hs hτ₂
  set b := min b₁ b₂
  have hb : 0 < b := lt_min hb₁ hb₂
  set δ := min (min δ₁ δ₂) b
  have hδ : 0 < δ := lt_min (lt_min hδ₁ hδ₂) hb
  refine ⟨b, δ, φ₁, φ₂, hb, hδ, hφ₁.mono hb (min_le_left _ _), hφ₂.mono hb (min_le_right _ _),
    germ_restrict hs (min_le_left _ _) ((min_le_left _ _).trans (min_le_left _ _))
      (min_le_right _ _) e₁,
    germ_restrict hs (min_le_right _ _) ((min_le_left _ _).trans (min_le_right _ _))
      (min_le_right _ _) e₂⟩

end SepSing
