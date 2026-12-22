/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import SeparationOfSingularities.Defs
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Theorem 8: the tools from complex analysis

The singular part of a bounded function at a disc, the Cauchy formula over vertical lines, the
estimate (42) and the weak form of the Phragmén–Lindelöf theorem.

## Main results

* `exists_singular_part`: the decomposition of a bounded function in an annulus, with its bound.
* `eq_integral_verticalLine`, `integral_verticalLine_eq_zero`: the Cauchy formula (38) in a
  half-plane.
* `exists_norm_integral_verticalLine_le`: the estimate (42).
* `norm_le_of_log_growth_sector`: the Phragmén–Lindelöf step.
-/

@[expose] public noncomputable section

open Complex Set MeasureTheory Metric Filter Topology
open scoped ComplexConjugate Real

namespace SepSing

/-! ### The singular part of a function at a disc -/

/-- A Cauchy integral over a circle is analytic off the circle. -/
private lemma differentiableAt_circleIntegral_cauchy {φ : ℂ → ℂ} {c z₀ : ℂ} {s : ℝ} (hs : 0 ≤ s)
    (hφ : ContinuousOn φ (sphere c s)) (hz₀ : z₀ ∉ sphere c s) :
    DifferentiableAt ℂ (fun z ↦ ∮ w in C(c, s), (w - z)⁻¹ * φ w) z₀ := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 isClosed_sphere.isOpen_compl z₀ hz₀
  have hmem : ∀ θ, circleMap c s θ ∈ sphere c s := fun θ ↦ circleMap_mem_sphere c hs θ
  have hdist : ∀ x ∈ ball z₀ (δ / 2), ∀ θ, δ / 2 ≤ ‖circleMap c s θ - x‖ := by
    intro x hx θ
    have h1 : δ ≤ dist (circleMap c s θ) z₀ := by
      by_contra hcon
      exact hball (mem_ball.2 (not_le.1 hcon)) (hmem θ)
    have h2 := dist_triangle (circleMap c s θ) x z₀
    rw [← dist_eq_norm]
    linarith [mem_ball.1 hx]
  have hne : ∀ x ∈ ball z₀ (δ / 2), ∀ θ, circleMap c s θ - x ≠ 0 := fun x hx θ ↦
    norm_pos_iff.1 ((half_pos hδ).trans_le (hdist x hx θ))
  have hφc : Continuous fun θ ↦ φ (circleMap c s θ) :=
    hφ.comp_continuous (continuous_circleMap c s) hmem
  have hdc : Continuous fun θ ↦ deriv (circleMap c s) θ := by
    simp only [deriv_circleMap]
    exact (continuous_circleMap 0 s).mul continuous_const
  have hF : ∀ x ∈ ball z₀ (δ / 2), Continuous fun θ ↦
      deriv (circleMap c s) θ • ((circleMap c s θ - x)⁻¹ * φ (circleMap c s θ)) := fun x hx ↦
    hdc.smul ((((continuous_circleMap c s).sub continuous_const).inv₀ (hne x hx)).mul hφc)
  have hF' : Continuous fun θ ↦ deriv (circleMap c s) θ •
      (((circleMap c s θ - z₀) ^ 2)⁻¹ * φ (circleMap c s θ)) :=
    hdc.smul (((((continuous_circleMap c s).sub continuous_const).pow 2).inv₀
      fun θ ↦ pow_ne_zero 2 (hne z₀ (mem_ball_self (half_pos hδ)) θ)).mul hφc)
  obtain ⟨B, hB⟩ := (isCompact_sphere c s).exists_bound_of_continuousOn hφ
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := 2 * π) (x₀ := z₀) (s := ball z₀ (δ / 2))
    (F := fun x θ ↦ deriv (circleMap c s) θ • ((circleMap c s θ - x)⁻¹ * φ (circleMap c s θ)))
    (F' := fun x θ ↦ deriv (circleMap c s) θ •
      (((circleMap c s θ - x) ^ 2)⁻¹ * φ (circleMap c s θ)))
    (bound := fun _ ↦ s * (((δ / 2) ^ 2)⁻¹ * B))
    (ball_mem_nhds _ (half_pos hδ))
    ((eventually_of_mem (ball_mem_nhds _ (half_pos hδ)) fun x hx ↦
      (hF x hx).aestronglyMeasurable))
    ((hF z₀ (mem_ball_self (half_pos hδ))).intervalIntegrable _ _)
    hF'.aestronglyMeasurable
    (ae_of_all _ fun θ _ x hx ↦ by
      have hd : ‖deriv (circleMap c s) θ‖ = s := by
        rw [deriv_circleMap, norm_mul, norm_circleMap_zero, norm_I, mul_one, abs_of_nonneg hs]
      rw [norm_smul, norm_mul, norm_inv, norm_pow, hd]
      gcongr
      · exact hdist x hx θ
      · exact hB _ (hmem θ))
    intervalIntegrable_const
    (ae_of_all _ fun θ _ x hx ↦ by
      have := (((hasDerivAt_id x).const_sub (circleMap c s θ)).inv (hne x hx θ)).mul_const
        (φ (circleMap c s θ))
      refine (this.const_smul (deriv (circleMap c s) θ)).congr_deriv ?_
      simp [div_eq_mul_inv])
  exact key.2.differentiableAt

/-- The Cauchy integral of `f` over the circle of radius `s` about `c`. -/
private def circleCauchy (f : ℂ → ℂ) (c : ℂ) (s : ℝ) (z : ℂ) : ℂ :=
  (2 * π * I : ℂ)⁻¹ * ∮ w in C(c, s), (w - z)⁻¹ * f w

section Annulus

variable {f : ℂ → ℂ} {c : ℂ} {r R : ℝ}

private lemma mem_annulus_of_mem_Icc {s t : ℝ} (hs : r < s) (ht : t < R) {w : ℂ}
    (hw : ‖w - c‖ ∈ Icc s t) : w ∈ ball c R \ closedBall c r :=
  ⟨mem_ball_iff_norm.2 (hw.2.trans_lt ht),
    fun h ↦ (mem_closedBall_iff_norm.1 h).not_gt (hs.trans_le hw.1)⟩

private lemma differentiableAt_of_annulus (hf : DifferentiableOn ℂ f (ball c R \ closedBall c r))
    {w : ℂ} (hw : w ∈ ball c R \ closedBall c r) : DifferentiableAt ℂ f w :=
  hf.differentiableAt ((isOpen_ball.sdiff isClosed_closedBall).mem_nhds hw)

/-- Cauchy's theorem in an annulus, for a function with a removable point. -/
private lemma circleIntegral_annulus_eq {G : ℂ → ℂ} {s t : ℝ} (hs : 0 < s) (hst : s ≤ t)
    (hGc : ∀ w, ‖w - c‖ ∈ Icc s t → ContinuousAt G w) (z : ℂ)
    (hGd : ∀ w, ‖w - c‖ ∈ Icc s t → w ≠ z → DifferentiableAt ℂ G w) :
    ∮ w in C(c, t), G w = ∮ w in C(c, s), G w := by
  have hsub : ∀ w ∈ closedBall c t \ ball c s, ‖w - c‖ ∈ Icc s t := fun w hw ↦
    ⟨not_lt.1 fun h ↦ hw.2 (mem_ball_iff_norm.2 h), mem_closedBall_iff_norm.1 hw.1⟩
  refine Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable hs hst
    (countable_singleton z) (fun w hw ↦ (hGc w (hsub w hw)).continuousWithinAt) fun w hw ↦ ?_
  refine hGd w ⟨?_, ?_⟩ hw.2
  · exact (not_le.1 fun h ↦ hw.1.2 (mem_closedBall_iff_norm.2 h)).le
  · exact (mem_ball_iff_norm.1 hw.1.1).le

private lemma circleCauchy_eq_of_notMem (hf : DifferentiableOn ℂ f (ball c R \ closedBall c r))
    (hr : 0 < r) {s t : ℝ} (hs : r < s) (ht : t < R) (hst : s ≤ t) {z : ℂ}
    (hz : ‖z - c‖ ∉ Icc s t) : circleCauchy f c t z = circleCauchy f c s z := by
  have hd : ∀ w, ‖w - c‖ ∈ Icc s t → DifferentiableAt ℂ (fun w ↦ (w - z)⁻¹ * f w) w := by
    intro w hw
    have hwz : w - z ≠ 0 := sub_ne_zero.2 (by rintro rfl; exact hz hw)
    exact ((differentiableAt_id.sub_const z).inv hwz).mul
      (differentiableAt_of_annulus hf (mem_annulus_of_mem_Icc hs ht hw))
  exact congrArg _ (circleIntegral_annulus_eq (hr.trans hs) hst
    (fun w hw ↦ (hd w hw).continuousAt) z fun w hw _ ↦ hd w hw)

private lemma differentiableAt_circleCauchy (hf : DifferentiableOn ℂ f (ball c R \ closedBall c r))
    (hr : 0 < r) {s : ℝ} (hs : r < s) (hsR : s < R) {z : ℂ} (hz : ‖z - c‖ ≠ s) :
    DifferentiableAt ℂ (circleCauchy f c s) z := by
  refine (differentiableAt_circleIntegral_cauchy (hr.trans hs).le (fun w hw ↦ ?_)
    (fun h ↦ hz (mem_sphere_iff_norm.1 h))).const_mul _
  have hw' := mem_sphere_iff_norm.1 hw
  exact (differentiableAt_of_annulus hf (mem_annulus_of_mem_Icc hs hsR
    ⟨hw'.ge, hw'.le⟩)).continuousAt.continuousWithinAt

/-- The Cauchy integral formula in an annulus. -/
private lemma circleCauchy_sub_eq (hf : DifferentiableOn ℂ f (ball c R \ closedBall c r))
    (hr : 0 < r) {s t : ℝ} (hs : r < s) (ht : t < R) {z : ℂ} (hsz : s < ‖z - c‖)
    (hzt : ‖z - c‖ < t) : circleCauchy f c t z - circleCauchy f c s z = f z := by
  have hst : s ≤ t := (hsz.trans hzt).le
  have hz : z ∈ ball c R \ closedBall c r := mem_annulus_of_mem_Icc hs ht ⟨hsz.le, hzt.le⟩
  have hfz := differentiableAt_of_annulus hf hz
  have hdne : ∀ w, ‖w - c‖ ∈ Icc s t → w ≠ z → DifferentiableAt ℂ (dslope f z) w :=
    fun w hw hwz ↦ (differentiableAt_dslope_of_ne hwz).2
      (differentiableAt_of_annulus hf (mem_annulus_of_mem_Icc hs ht hw))
  have heq := circleIntegral_annulus_eq (G := dslope f z) (c := c) (hr.trans hs) hst
    (fun w hw ↦ by
      rcases eq_or_ne w z with rfl | hwz
      · exact continuousAt_dslope_same.2 hfz
      · exact (hdne w hw hwz).continuousAt) z hdne
  have split : ∀ u, r < u → u < R → ‖z - c‖ ≠ u →
      ∮ w in C(c, u), dslope f z w =
        (∮ w in C(c, u), (w - z)⁻¹ * f w) - (∮ w in C(c, u), (w - z)⁻¹) * f z := by
    intro u hu huR hzu
    have hu0 : 0 ≤ u := (hr.trans hu).le
    have hne : ∀ w ∈ sphere c u, w ≠ z := by
      rintro w hw rfl
      exact hzu (mem_sphere_iff_norm.1 hw)
    have hinv : ContinuousOn (fun w ↦ (w - z)⁻¹) (sphere c u) :=
      (continuousOn_id.sub continuousOn_const).inv₀ fun w hw ↦ sub_ne_zero.2 (hne w hw)
    have hfc : ContinuousOn f (sphere c u) := fun w hw ↦
      (differentiableAt_of_annulus hf (mem_annulus_of_mem_Icc hu huR
        ⟨(mem_sphere_iff_norm.1 hw).ge, (mem_sphere_iff_norm.1 hw).le⟩)
        ).continuousAt.continuousWithinAt
    have h1 : CircleIntegrable (fun w ↦ (w - z)⁻¹ * f w) c u :=
      (hinv.mul hfc).circleIntegrable hu0
    have h2 : CircleIntegrable (fun w ↦ (w - z)⁻¹ * f z) c u :=
      (hinv.mul continuousOn_const).circleIntegrable hu0
    rw [← smul_eq_mul (a := ∮ w in C(c, u), (w - z)⁻¹), ← circleIntegral.integral_smul_const]
    simp only [smul_eq_mul]
    rw [← circleIntegral.integral_sub h1 h2]
    refine circleIntegral.integral_congr hu0 fun w hw ↦ ?_
    simp only [dslope_of_ne _ (hne w hw), slope_def_module, smul_eq_mul]
    ring
  have hout : ∮ w in C(c, t), (w - z)⁻¹ = 2 * π * I :=
    circleIntegral.integral_sub_inv_of_mem_ball (mem_ball_iff_norm.2 hzt)
  have hin : ∮ w in C(c, s), (w - z)⁻¹ = 0 := by
    refine DiffContOnCl.circleIntegral_eq_zero (hr.trans hs).le ?_
    refine DifferentiableOn.diffContOnCl fun w hw ↦ ?_
    refine ((differentiableAt_id.sub_const z).inv
      (sub_ne_zero.2 ?_)).differentiableWithinAt
    rintro rfl
    exact hsz.not_ge (mem_closedBall_iff_norm.1 (closure_ball_subset_closedBall hw))
  rw [split t (hs.trans_le hst) ht hzt.ne, split s hs (hst.trans_lt ht) hsz.ne', hout, hin,
    zero_mul, sub_zero, sub_eq_iff_eq_add] at heq
  have : (2 * π * I : ℂ) ≠ 0 := two_pi_I_ne_zero
  unfold circleCauchy
  rw [heq]
  field_simp
  ring

end Annulus

/-- **The singular part of a bounded function at a disc.** If `f` is analytic and bounded by `M` in
the annulus `r < |z - c| < R`, then `f = p + q` there, where `q` is analytic in `|z - c| < R` and
`p` is analytic in `|z - c| > r`, vanishes at infinity and satisfies `|p(z)| ≤ M r / (|z - c| - r)`.
-/
theorem exists_singular_part {f : ℂ → ℂ} {c : ℂ} {r R M : ℝ} (hr : 0 < r) (hrR : r < R)
    (hf : DifferentiableOn ℂ f (ball c R \ closedBall c r))
    (hM : ∀ z ∈ ball c R \ closedBall c r, ‖f z‖ ≤ M) :
    ∃ p q : ℂ → ℂ, DifferentiableOn ℂ p (closedBall c r)ᶜ ∧ DifferentiableOn ℂ q (ball c R) ∧
      (∀ z ∈ ball c R \ closedBall c r, f z = p z + q z) ∧
      ∀ z ∈ (closedBall c r)ᶜ, ‖p z‖ ≤ M * r / (‖z - c‖ - r) := by
  have hrad : ∀ z ∈ (closedBall c r)ᶜ, r < ‖z - c‖ := fun z hz ↦
    not_le.1 fun h ↦ hz (mem_closedBall_iff_norm.2 h)
  set σ : ℂ → ℝ := fun z ↦ (r + min ‖z - c‖ R) / 2 with hσ
  set τ : ℂ → ℝ := fun z ↦ (max ‖z - c‖ r + R) / 2 with hτ
  have hσ' : ∀ z ∈ (closedBall c r)ᶜ, r < σ z ∧ σ z < R ∧ σ z < ‖z - c‖ := by
    intro z hz
    have h1 : r < min ‖z - c‖ R := lt_min (hrad z hz) hrR
    have h2 := min_le_left ‖z - c‖ R
    have h3 := min_le_right ‖z - c‖ R
    simp only [hσ]
    exact ⟨by linarith, by linarith, by linarith⟩
  have hτ' : ∀ z ∈ ball c R, r < τ z ∧ τ z < R ∧ ‖z - c‖ < τ z := by
    intro z hz
    have h1 : max ‖z - c‖ r < R := max_lt (mem_ball_iff_norm.1 hz) hrR
    have h2 := le_max_left ‖z - c‖ r
    have h3 := le_max_right ‖z - c‖ r
    simp only [hτ]
    exact ⟨by linarith, by linarith, by linarith⟩
  have hp : ∀ z ∈ (closedBall c r)ᶜ, ∀ s, r < s → s < R → s < ‖z - c‖ →
      circleCauchy f c (σ z) z = circleCauchy f c s z := by
    intro z hz s hs hsR hsz
    obtain ⟨h1, h2, h3⟩ := hσ' z hz
    rcases le_total (σ z) s with hle | hle
    · exact (circleCauchy_eq_of_notMem hf hr h1 hsR hle fun h ↦ h.2.not_gt hsz).symm
    · exact circleCauchy_eq_of_notMem hf hr hs h2 hle fun h ↦ h.2.not_gt h3
  have hq : ∀ z ∈ ball c R, ∀ s, r < s → s < R → ‖z - c‖ < s →
      circleCauchy f c (τ z) z = circleCauchy f c s z := by
    intro z hz s hs hsR hsz
    obtain ⟨h1, h2, h3⟩ := hτ' z hz
    rcases le_total (τ z) s with hle | hle
    · exact (circleCauchy_eq_of_notMem hf hr h1 hsR hle fun h ↦ h.1.not_gt h3).symm
    · exact circleCauchy_eq_of_notMem hf hr hs h2 hle fun h ↦ h.1.not_gt hsz
  refine ⟨fun z ↦ -circleCauchy f c (σ z) z, fun z ↦ circleCauchy f c (τ z) z,
    fun z hz ↦ ?_, fun z hz ↦ ?_, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hσ' z hz
    refine (((differentiableAt_circleCauchy hf hr h1 h2 h3.ne').neg).congr_of_eventuallyEq
      ?_).differentiableWithinAt
    have hev : ∀ᶠ w in 𝓝 z, σ z < ‖w - c‖ :=
      (continuous_id.sub continuous_const).norm.continuousAt.eventually_const_lt h3
    filter_upwards [hev, isClosed_closedBall.isOpen_compl.mem_nhds hz] with w hw hwc
    exact congrArg Neg.neg (hp w hwc _ h1 h2 hw)
  · obtain ⟨h1, h2, h3⟩ := hτ' z hz
    refine ((differentiableAt_circleCauchy hf hr h1 h2 h3.ne).congr_of_eventuallyEq
      ?_).differentiableWithinAt
    have hev : ∀ᶠ w in 𝓝 z, ‖w - c‖ < τ z :=
      (continuous_id.sub continuous_const).norm.continuousAt.eventually_lt_const h3
    filter_upwards [hev, isOpen_ball.mem_nhds hz] with w hw hwc
    exact hq w hwc _ h1 h2 hw
  · have hzr : z ∈ (closedBall c r)ᶜ := hz.2
    obtain ⟨h1, -, h3⟩ := hσ' z hzr
    obtain ⟨-, h5, h6⟩ := hτ' z hz.1
    change f z = -circleCauchy f c (σ z) z + circleCauchy f c (τ z) z
    rw [neg_add_eq_sub, circleCauchy_sub_eq hf hr h1 h5 h3 h6]
  · have hz' := hrad z hz
    have hbound : ∀ s ∈ Ioo r (min ‖z - c‖ R),
        ‖-circleCauchy f c (σ z) z‖ ≤ s * (M / (‖z - c‖ - s)) := by
      intro s hs
      have hsz : s < ‖z - c‖ := hs.2.trans_le (min_le_left _ _)
      have hsR : s < R := hs.2.trans_le (min_le_right _ _)
      rw [norm_neg, hp z hz s hs.1 hsR hsz, circleCauchy, ← smul_eq_mul]
      refine circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const
        (hr.trans hs.1).le fun w hw ↦ ?_
      have hw' := mem_sphere_iff_norm.1 hw
      have hdist : ‖z - c‖ - s ≤ ‖w - z‖ := by
        have := norm_sub_le_norm_sub_add_norm_sub z w c
        rw [norm_sub_rev z w] at this
        linarith
      rw [norm_mul, norm_inv, div_eq_inv_mul]
      gcongr
      exact hM w (mem_annulus_of_mem_Icc hs.1 hsR ⟨hw'.ge, hw'.le⟩)
    have hlim : Tendsto (fun s ↦ s * (M / (‖z - c‖ - s))) (𝓝[>] r)
        (𝓝 (r * (M / (‖z - c‖ - r)))) :=
      (continuousAt_id.mul (continuousAt_const.div (continuousAt_const.sub continuousAt_id)
        (sub_pos.2 hz').ne')).tendsto.mono_left nhdsWithin_le_nhds
    rw [mul_comm M, mul_div_assoc]
    exact ge_of_tendsto hlim (eventually_of_mem (Ioo_mem_nhdsGT (lt_min hz' hrR)) hbound)

/-! ### Cauchy integrals over vertical lines -/

/-- A function analytic in `Re z ≥ e` and `O(|z|⁻²)` is integrable on the line `Re z = e`. -/
private lemma integrable_line_of_decay {G : ℂ → ℂ} {e C R₀ : ℝ}
    (hG : ∀ z : ℂ, e ≤ z.re → DifferentiableAt ℂ G z)
    (hC : ∀ z : ℂ, e ≤ z.re → R₀ ≤ ‖z‖ → ‖G z‖ ≤ C / ‖z‖ ^ 2) :
    Integrable fun y : ℝ ↦ G (e + y * I) := by
  have hcont : Continuous fun y : ℝ ↦ G (e + y * I) :=
    continuous_iff_continuousAt.2 fun y ↦ (hG _ (by simp)).continuousAt.comp
      (f := fun y : ℝ ↦ (e : ℂ) + y * I) (by fun_prop)
  refine hcont.locallyIntegrable.integrable_of_isBigO_cocompact
    (g := fun y : ℝ ↦ (1 + y ^ 2)⁻¹) ?_ (integrable_inv_one_add_sq.integrableAtFilter _)
  refine Asymptotics.IsBigO.of_bound (2 * |C|) ?_
  have hev : ∀ᶠ y : ℝ in cocompact ℝ, max R₀ 1 ≤ ‖y‖ :=
    tendsto_norm_cocompact_atTop.eventually_ge_atTop _
  filter_upwards [hev] with y hy
  have hyz : ‖y‖ ≤ ‖(e : ℂ) + y * I‖ := by
    refine le_trans ?_ (abs_im_le_norm _)
    simp
  have h1 : (1 : ℝ) ≤ ‖y‖ := (le_max_right _ _).trans hy
  have hsq : y ^ 2 = ‖y‖ ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
  refine (hC _ (by simp) (((le_max_left _ _).trans hy).trans hyz)).trans ?_
  have hn : ‖(1 + y ^ 2 : ℝ)⁻¹‖ = (1 + ‖y‖ ^ 2)⁻¹ := by
    rw [Real.norm_of_nonneg (by positivity), hsq]
  have h2 : (1 + ‖y‖ ^ 2) ≤ 2 * ‖(e : ℂ) + y * I‖ ^ 2 := by
    nlinarith [norm_nonneg y]
  rw [hn, ← div_eq_mul_inv]
  have h3 : (0 : ℝ) < ‖(e : ℂ) + y * I‖ ^ 2 := by
    have : (0 : ℝ) < ‖(e : ℂ) + y * I‖ := lt_of_lt_of_le one_pos (h1.trans hyz)
    positivity
  rw [div_le_div_iff₀ h3 (by positivity)]
  calc C * (1 + ‖y‖ ^ 2) ≤ |C| * (2 * ‖(e : ℂ) + y * I‖ ^ 2) :=
        mul_le_mul (le_abs_self C) h2 (by positivity) (abs_nonneg C)
    _ = 2 * |C| * ‖(e : ℂ) + y * I‖ ^ 2 := by ring

/-- A function analytic in `Re z ≥ e` and `O(|z|⁻²)` has integral zero over the line `Re z = e`. -/
private lemma integral_line_eq_zero_of_decay {G : ℂ → ℂ} {e C R₀ : ℝ}
    (hG : ∀ z : ℂ, e ≤ z.re → DifferentiableAt ℂ G z)
    (hC : ∀ z : ℂ, e ≤ z.re → R₀ ≤ ‖z‖ → ‖G z‖ ≤ C / ‖z‖ ^ 2) :
    Integrable (fun y : ℝ ↦ G (e + y * I)) ∧ ∫ y : ℝ, G (e + y * I) = 0 := by
  have hint := integrable_line_of_decay hG hC
  refine ⟨hint, ?_⟩
  have hlim : Tendsto (fun T : ℝ ↦ ∫ y in (-T)..T, G (e + y * I)) atTop
      (𝓝 (∫ y : ℝ, G (e + y * I))) :=
    intervalIntegral_tendsto_integral hint tendsto_neg_atTop_atBot tendsto_id
  refine tendsto_nhds_unique hlim (squeeze_zero_norm' (a := fun T ↦ 6 * |C| / T) ?_
    (tendsto_const_nhds.div_atTop tendsto_id))
  filter_upwards [eventually_ge_atTop (max (max R₀ (2 * |e|)) 1)] with T hT
  have hT1 : (1 : ℝ) ≤ T := (le_max_right _ _).trans hT
  have hTR : R₀ ≤ T := ((le_max_left _ _).trans (le_max_left _ _)).trans hT
  have hT0 : 0 < T := by linarith
  have hside : ∀ z : ℂ, e ≤ z.re → T ≤ ‖z‖ → ‖G z‖ ≤ |C| / T ^ 2 := fun z hz hTz ↦
    (hC z hz (hTR.trans hTz)).trans (by gcongr; exact le_abs_self C)
  have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn G
    ⟨e, -T⟩ ⟨e + 2 * T, T⟩ fun z hz ↦ by
      have h1 := hz.1
      rw [mem_preimage, uIcc_of_le (by linarith : e ≤ e + 2 * T)] at h1
      exact (hG z h1.1).differentiableWithinAt
  dsimp only at hrect
  have hhor : ∀ v : ℝ, |v| = T →
      ‖∫ x in e..e + 2 * T, G (x + v * I)‖ ≤ |C| / T ^ 2 * (2 * T) := by
    intro v hv
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := |C| / T ^ 2)
      fun x hx ↦ ?_).trans_eq
        (by rw [add_sub_cancel_left, abs_of_pos (show 0 < 2 * T by positivity)])
    rw [uIoc_of_le (by linarith)] at hx
    refine hside _ (by simpa using hx.1.le) (le_trans ?_ (abs_im_le_norm _))
    simp [hv]
  have hright : ‖∫ y in (-T)..T, G ((e + 2 * T : ℝ) + y * I)‖ ≤ |C| / T ^ 2 * (2 * T) := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := |C| / T ^ 2)
      fun y _ ↦ ?_).trans_eq
        (by rw [sub_neg_eq_add, ← two_mul, abs_of_pos (show 0 < 2 * T by positivity)])
    refine hside _ (by simp [hT0.le]) (le_trans ?_ (re_le_norm _))
    have h2 : 2 * |e| ≤ T := ((le_max_right _ _).trans (le_max_left _ _)).trans hT
    have h3 : ((e + 2 * T : ℝ) + y * I : ℂ).re = e + 2 * T := by simp
    rw [h3]
    linarith [neg_abs_le e, abs_nonneg e]
  have hbot := hhor (-T) (by rw [abs_neg, abs_of_pos hT0])
  have htop := hhor T (abs_of_pos hT0)
  set A := ∫ x in e..e + 2 * T, G (x + (-T : ℝ) * I)
  set B := ∫ x in e..e + 2 * T, G (x + T * I)
  set D := ∫ y in (-T)..T, G ((e + 2 * T : ℝ) + y * I)
  set E := ∫ y in (-T)..T, G (e + y * I)
  have hE : ‖E‖ = ‖A - B + I • D‖ := by
    rw [sub_eq_zero.1 hrect, norm_smul, norm_I, one_mul]
  rw [hE]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_I, one_mul]
  refine (add_le_add ((norm_sub_le _ _).trans (add_le_add hbot htop)) hright).trans_eq ?_
  field_simp
  ring

/-- `∫ dy / (s² + (y - η)²) = π / s`. -/
private lemma integral_inv_sq_add_sq {s : ℝ} (hs : 0 < s) (η : ℝ) :
    Integrable (fun y : ℝ ↦ (s ^ 2 + (y - η) ^ 2)⁻¹) ∧
      ∫ y : ℝ, (s ^ 2 + (y - η) ^ 2)⁻¹ = π / s := by
  have heq : (fun y : ℝ ↦ (s ^ 2 + (y - η) ^ 2)⁻¹) =
      fun y ↦ (s ^ 2)⁻¹ * (1 + ((y - η) / s) ^ 2)⁻¹ := by
    funext y
    rw [← mul_inv]
    congr 1
    field_simp
  rw [heq]
  refine ⟨((integrable_inv_one_add_sq.comp_div hs.ne').comp_sub_right η).const_mul _, ?_⟩
  rw [integral_const_mul, integral_sub_right_eq_self (fun y : ℝ ↦ (1 + (y / s) ^ 2)⁻¹) η,
    Measure.integral_comp_div (fun y : ℝ ↦ (1 + y ^ 2)⁻¹) s, integral_univ_inv_one_add_sq,
    abs_of_pos hs, smul_eq_mul]
  field_simp

/-- The integrand of the Cauchy formula on the line `Re z = e`, after subtraction of the pole at
the reflected point `a = 2e - conj ζ`. -/
private lemma cauchy_line_identity (k : ℂ → ℂ) {e : ℝ} {ζ : ℂ} (hζ : e < ζ.re)
    (hH0 : k ζ - k ζ * (ζ - (2 * e - conj ζ)) / (ζ - (2 * e - conj ζ)) = 0) (y : ℝ) :
    k (e + y * I) * I / ((e + y * I) - ζ) =
      I * dslope (fun z ↦ k z - k ζ * (ζ - (2 * e - conj ζ)) / (z - (2 * e - conj ζ))) ζ
          (e + y * I) -
        I * (k ζ * (2 * (ζ.re - e : ℝ))) *
          (((ζ.re - e) ^ 2 + (y - ζ.im) ^ 2)⁻¹ : ℝ) := by
  set s : ℝ := ζ.re - e with hs
  have : 0 < s := sub_pos.2 hζ
  set a : ℂ := 2 * e - conj ζ with ha
  have hz1 : (e : ℂ) + y * I - ζ = -s + (y - ζ.im : ℝ) * I := by
    apply Complex.ext <;> simp [hs]
  have hz2 : (e : ℂ) + y * I - a = s + (y - ζ.im : ℝ) * I := by
    apply Complex.ext <;> simp [ha, hs]
    ring
  have hζa : ζ - a = 2 * s := by
    apply Complex.ext <;> simp [ha, hs]
    ring
  have h1 : (e : ℂ) + y * I - ζ ≠ 0 := fun h ↦ by
    have := congrArg re h
    rw [hz1] at this
    simp at this
    linarith
  have h2 : (e : ℂ) + y * I - a ≠ 0 := fun h ↦ by
    have := congrArg re h
    rw [hz2] at this
    simp at this
    linarith
  have hprod : (((s ^ 2 + (y - ζ.im) ^ 2)⁻¹ : ℝ) : ℂ) =
      -(((e : ℂ) + y * I - a) * ((e : ℂ) + y * I - ζ))⁻¹ := by
    rw [ofReal_inv, ← inv_neg, hz1, hz2]
    congr 1
    push_cast
    linear_combination ((y : ℂ) - ζ.im) ^ 2 * I_sq
  have hne : (e : ℂ) + y * I ≠ ζ := sub_ne_zero.1 h1
  rw [dslope_of_ne _ hne, slope_def_module, hH0, sub_zero, smul_eq_mul, hprod, ← hζa]
  field_simp
  ring

/-- **The Cauchy integral formula (38) in a half-plane `Re z > e`.** If `k` is analytic in `Re z >
e'`, `e' < e`, and `|k(z)| ≤ M / (1 + |z|)` there, then `k(ζ) = -(1/2πi) ∫_{Re z = e} k(z) dz / (z -
ζ)` for `Re ζ > e`, where the line is oriented upwards. -/
theorem eq_integral_verticalLine {k : ℂ → ℂ} {e e' M : ℝ} (he : e' < e)
    (hk : DifferentiableOn ℂ k {z | e' < z.re}) (hM : ∀ z : ℂ, e' < z.re → ‖k z‖ ≤ M / (1 + ‖z‖))
    {ζ : ℂ} (hζ : e < ζ.re) :
    k ζ = -(2 * π * I)⁻¹ * ∫ y : ℝ, k (e + y * I) * I / ((e + y * I) - ζ) := by
  set s : ℝ := ζ.re - e with hs
  have hs0 : 0 < s := sub_pos.2 hζ
  set a : ℂ := 2 * e - conj ζ with ha
  have hare : a.re = e - s := by
    simp [ha, hs]
    ring
  set H : ℂ → ℂ := fun z ↦ k z - k ζ * (ζ - a) / (z - a) with hH
  have hHd : ∀ z : ℂ, e' < z.re → e - s < z.re → DifferentiableAt ℂ H z := by
    intro z h1 h2
    have hza : z - a ≠ 0 := sub_ne_zero.2 (by rintro rfl; rw [hare] at h2; exact h2.false)
    exact (hk.differentiableAt ((isOpen_lt continuous_const continuous_re).mem_nhds h1)).sub
      ((differentiableAt_const _).div (differentiableAt_id.sub_const a) hza)
  have hH0 : H ζ = 0 := by
    have : ζ - a ≠ 0 := sub_ne_zero.2 fun h ↦ by
      have := congrArg re h
      rw [hare] at this
      linarith
    simp only [hH]
    rw [mul_div_cancel_right₀ _ this, sub_self]
  set G : ℂ → ℂ := dslope H ζ with hG
  have hGd : ∀ z : ℂ, e ≤ z.re → DifferentiableAt ℂ G z := by
    intro z hz
    have hU : IsOpen {w : ℂ | max e' (e - s) < w.re} := isOpen_lt continuous_const continuous_re
    have hsub : max e' (e - s) < e := max_lt he (by linarith)
    have hHU : DifferentiableOn ℂ H {w : ℂ | max e' (e - s) < w.re} := fun w hw ↦
      (hHd w ((le_max_left _ _).trans_lt hw)
        ((le_max_right _ _).trans_lt hw)).differentiableWithinAt
    exact ((differentiableOn_dslope (hU.mem_nhds (hsub.trans hζ))).2 hHU).differentiableAt
      (hU.mem_nhds (hsub.trans_le hz))
  have hGC : ∀ z : ℂ, e ≤ z.re → max (max (2 * ‖ζ‖) (2 * ‖a‖)) 1 ≤ ‖z‖ →
      ‖G z‖ ≤ (2 * (|M| + 2 * ‖k ζ * (ζ - a)‖)) / ‖z‖ ^ 2 := by
    intro z hz hR
    have h1 : 2 * ‖ζ‖ ≤ ‖z‖ := ((le_max_left _ _).trans (le_max_left _ _)).trans hR
    have h2 : 2 * ‖a‖ ≤ ‖z‖ := ((le_max_right _ _).trans (le_max_left _ _)).trans hR
    have h3 : 0 < ‖z‖ := one_pos.trans_le ((le_max_right _ _).trans hR)
    have hzζ : ‖z‖ / 2 ≤ ‖z - ζ‖ := by linarith [norm_sub_norm_le z ζ]
    have hza : ‖z‖ / 2 ≤ ‖z - a‖ := by linarith [norm_sub_norm_le z a]
    have hne : z ≠ ζ := by
      rintro rfl
      rw [sub_self, norm_zero] at hzζ
      linarith
    have hHz : ‖H z‖ ≤ (|M| + 2 * ‖k ζ * (ζ - a)‖) / ‖z‖ := by
      refine (norm_sub_le _ _).trans ?_
      rw [add_div]
      refine add_le_add ((hM z (he.trans_le hz)).trans ?_) ?_
      · exact (div_le_div_of_nonneg_right (le_abs_self M) (by positivity)).trans
          (div_le_div_of_nonneg_left (abs_nonneg M) h3 (by linarith))
      · rw [norm_div]
        refine (div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hza).trans_eq ?_
        field_simp
    rw [hG, dslope_of_ne _ hne, slope_def_module, hH0, sub_zero, norm_smul, norm_inv]
    refine (mul_le_mul (inv_anti₀ (by positivity) hzζ) hHz (norm_nonneg _)
      (by positivity)).trans_eq ?_
    field_simp
  obtain ⟨hint, hzero⟩ := integral_line_eq_zero_of_decay hGd hGC
  obtain ⟨hPint, hPval⟩ := integral_inv_sq_add_sq hs0 ζ.im
  have hid : ∀ y : ℝ, k (e + y * I) * I / ((e + y * I) - ζ) =
      I * G (e + y * I) - I * (k ζ * (2 * s)) * ((s ^ 2 + (y - ζ.im) ^ 2)⁻¹ : ℝ) :=
    cauchy_line_identity k hζ hH0
  have hval : ∫ y : ℝ, k (e + y * I) * I / ((e + y * I) - ζ) = -(2 * π * I) * k ζ := by
    have hPc : Integrable fun y : ℝ ↦ (((s ^ 2 + (y - ζ.im) ^ 2)⁻¹ : ℝ) : ℂ) := hPint.ofReal
    simp only [hid]
    rw [integral_sub (hint.const_mul _) (hPc.const_mul _), integral_const_mul,
      integral_const_mul, hzero, integral_complex_ofReal, hPval]
    have : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 hs0.ne'
    push_cast
    field_simp
    ring
  have : (2 * π * I : ℂ) ≠ 0 := two_pi_I_ne_zero
  rw [hval]
  field_simp

/-- The Cauchy integral over the line `Re z = e` vanishes for a function that is analytic on the
other side of the line. -/
theorem integral_verticalLine_eq_zero {p : ℂ → ℂ} {e e' M : ℝ} (he : e < e')
    (hp : DifferentiableOn ℂ p {z | z.re < e'}) (hM : ∀ z : ℂ, z.re < e' → ‖p z‖ ≤ M / (1 + ‖z‖))
    {ζ : ℂ} (hζ : e < ζ.re) : ∫ y : ℝ, p (e + y * I) * I / ((e + y * I) - ζ) = 0 := by
  set e₁ : ℝ := min e' ((e + ζ.re) / 2)
  have h1 : e < e₁ := lt_min he (by linarith)
  have h2 : e₁ < ζ.re := (min_le_right _ _).trans_lt (by linarith)
  have h3 : e₁ ≤ e' := min_le_left _ _
  set G : ℂ → ℂ := fun z ↦ p (2 * e - z) / (2 * e - z - ζ) with hG
  have hre : ∀ z : ℂ, e ≤ z.re → (2 * e - z : ℂ).re ≤ e := by
    intro z hz
    simp
    linarith
  have hGd : ∀ z : ℂ, e ≤ z.re → DifferentiableAt ℂ G z := by
    intro z hz
    have hw : (2 * e - z : ℂ).re < e' := (hre z hz).trans_lt (h1.trans_le h3)
    have hinner : DifferentiableAt ℂ (fun z : ℂ ↦ 2 * (e : ℂ) - z) z :=
      differentiableAt_id.const_sub _
    have hpd := hp.differentiableAt ((isOpen_lt continuous_re continuous_const).mem_nhds hw)
    refine (hpd.comp z hinner).div (hinner.sub_const ζ) (sub_ne_zero.2 fun h ↦ ?_)
    have := hre z hz
    rw [h] at this
    linarith
  have hGC : ∀ z : ℂ, e ≤ z.re → max (max (4 * ‖ζ‖) (4 * ‖(e : ℂ)‖)) 1 ≤ ‖z‖ →
      ‖G z‖ ≤ (16 * |M|) / ‖z‖ ^ 2 := by
    intro z hz hR
    have h4 : 4 * ‖ζ‖ ≤ ‖z‖ := ((le_max_left _ _).trans (le_max_left _ _)).trans hR
    have h5 : 4 * ‖(e : ℂ)‖ ≤ ‖z‖ := ((le_max_right _ _).trans (le_max_left _ _)).trans hR
    have h6 : 0 < ‖z‖ := one_pos.trans_le ((le_max_right _ _).trans hR)
    have hw : ‖z‖ / 2 ≤ ‖2 * (e : ℂ) - z‖ := by
      have := norm_sub_norm_le z (2 * (e : ℂ))
      rw [norm_mul, Complex.norm_ofNat, norm_sub_rev] at this
      linarith
    have hwζ : ‖z‖ / 4 ≤ ‖2 * (e : ℂ) - z - ζ‖ := by
      linarith [norm_sub_norm_le (2 * (e : ℂ) - z) ζ]
    have hpb : ‖p (2 * e - z)‖ ≤ 2 * |M| / ‖z‖ := by
      refine (hM _ ((hre z hz).trans_lt (h1.trans_le h3))).trans ?_
      refine (div_le_div_of_nonneg_right (le_abs_self M) (by positivity)).trans ?_
      refine (div_le_div_of_nonneg_left (abs_nonneg M) (half_pos h6) (by linarith)).trans_eq ?_
      field_simp
    rw [hG]
    dsimp only
    rw [norm_div]
    refine (div_le_div₀ (by positivity) hpb (by positivity) hwζ).trans ?_
    rw [div_div_div_eq, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [abs_nonneg M, pow_pos h6 3, mul_nonneg (abs_nonneg M) (pow_pos h6 3).le]
  have hzero := (integral_line_eq_zero_of_decay hGd hGC).2
  have hrefl : ∀ y : ℝ, p (e + y * I) * I / ((e + y * I) - ζ) = I * G (e + (-y : ℝ) * I) := by
    intro y
    have : 2 * (e : ℂ) - (e + (-y : ℝ) * I) = e + y * I := by
      push_cast
      ring
    simp only [hG, this]
    ring
  simp only [hrefl]
  rw [integral_const_mul, integral_neg_eq_self (fun y : ℝ ↦ G (e + y * I)) volume, hzero,
    mul_zero]

/-- `∫_{-1}^{1} dt / max(s, |t|) ≤ 2 (1 + |log s|)`. -/
private lemma integral_inv_max_le {s : ℝ} (hs : 0 < s) :
    ∫ t in (-1 : ℝ)..1, (max s |t|)⁻¹ ≤ 2 * (1 + |Real.log s|) := by
  have hcont : Continuous fun t : ℝ ↦ (max s |t|)⁻¹ :=
    (continuous_const.max continuous_abs).inv₀ fun t ↦ (lt_max_of_lt_left hs).ne'
  have hsym : ∫ t in (-1 : ℝ)..0, (max s |t|)⁻¹ = ∫ t in (0 : ℝ)..1, (max s |t|)⁻¹ := by
    have := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1) fun t : ℝ ↦ (max s |t|)⁻¹
    simpa only [abs_neg, neg_zero] using this.symm
  have hhalf : ∫ t in (0 : ℝ)..1, (max s |t|)⁻¹ ≤ 1 + |Real.log s| := by
    rcases le_total 1 s with h1 | h1
    · have : ∫ t in (0 : ℝ)..1, (max s |t|)⁻¹ ≤ ∫ _ in (0 : ℝ)..1, (1 : ℝ) :=
        intervalIntegral.integral_mono_on zero_le_one (hcont.intervalIntegrable _ _)
          intervalIntegrable_const fun t _ ↦ inv_le_one_of_one_le₀ (h1.trans (le_max_left _ _))
      rw [intervalIntegral.integral_const] at this
      simp only [sub_zero, smul_eq_mul, mul_one] at this
      linarith [abs_nonneg (Real.log s)]
    · have hA : ∫ t in (0 : ℝ)..s, (max s |t|)⁻¹ = 1 := by
        rw [intervalIntegral.integral_congr (g := fun _ ↦ s⁻¹) fun t ht ↦ ?_,
          intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_inv_cancel₀ hs.ne']
        rw [uIcc_of_le hs.le] at ht
        simp only [abs_of_nonneg ht.1, max_eq_left ht.2]
      have hB : ∫ t in s..1, (max s |t|)⁻¹ = -Real.log s := by
        rw [intervalIntegral.integral_congr (g := fun t ↦ t⁻¹) fun t ht ↦ ?_,
          integral_inv_of_pos hs one_pos, one_div, Real.log_inv]
        rw [uIcc_of_le h1] at ht
        simp only [abs_of_nonneg (hs.le.trans ht.1), max_eq_right ht.1]
      rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable 0 s)
        (hcont.intervalIntegrable s 1), hA, hB]
      linarith [neg_le_abs (Real.log s)]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable (-1) 0)
    (hcont.intervalIntegrable 0 1), hsym]
  linarith

/-- **The estimate (42)**: the Cauchy integral over the line `Re z = e` of a function bounded by
`M / |1 + z|` is `O(log(1 / (Re ζ - e)))`, uniformly in `0 ≤ e`. -/
theorem exists_norm_integral_verticalLine_le (R : ℝ) :
    ∃ C : ℝ, ∀ (e : ℝ) (k : ℝ → ℂ) (M : ℝ) (ζ : ℂ), 0 ≤ e → 0 ≤ M →
      (∀ y : ℝ, ‖k y‖ ≤ M / ‖(1 + e + y * I : ℂ)‖) → e < ζ.re → ‖ζ‖ ≤ R →
      ‖∫ y : ℝ, k y * I / ((e + y * I) - ζ)‖ ≤ C * M * (1 + |Real.log (ζ.re - e)|) := by
  refine ⟨2 * (2 + |R|) * π + 4, fun e k M ζ he hM hk hζ hζR ↦ ?_⟩
  set s : ℝ := ζ.re - e
  have hs0 : 0 < s := sub_pos.2 hζ
  set η : ℝ := ζ.im with hη
  have hηR : |η| ≤ |R| := (abs_im_le_norm ζ).trans (hζR.trans (le_abs_self R))
  set m : ℝ → ℝ := fun t ↦ (max s |t|)⁻¹
  have hmc : Continuous m :=
    (continuous_const.max continuous_abs).inv₀ fun t ↦ (lt_max_of_lt_left hs0).ne'
  have hm0 : ∀ t, 0 ≤ m t := fun t ↦ inv_nonneg.2 (le_max_of_le_left hs0.le)
  set J : Set ℝ := Ioc (η - 1) (η + 1)
  set B : ℝ → ℝ := fun y ↦ 2 * M * (2 + |R|) * (1 + y ^ 2)⁻¹ +
    2 * M * J.indicator (fun y ↦ m (y - η)) y with hB
  have hind : Integrable (J.indicator fun y ↦ m (y - η)) :=
    ((hmc.comp (continuous_id.sub continuous_const)).integrableOn_Ioc).integrable_indicator
      measurableSet_Ioc
  have hBint : Integrable B :=
    (integrable_inv_one_add_sq.const_mul _).add (hind.const_mul _)
  have hbound : ∀ y : ℝ, ‖k y * I / ((e + y * I) - ζ)‖ ≤ B y := by
    intro y
    have h1 : (1 + |y|) / 2 ≤ ‖(1 + e + y * I : ℂ)‖ := by
      have h1a : (1 : ℝ) ≤ ‖(1 + e + y * I : ℂ)‖ := by
        refine le_trans ?_ (re_le_norm _)
        simp [he]
      have h1b : |y| ≤ ‖(1 + e + y * I : ℂ)‖ := by
        refine le_trans ?_ (abs_im_le_norm _)
        simp
      linarith
    have h2 : max s |y - η| ≤ ‖(e : ℂ) + y * I - ζ‖ := by
      refine max_le (le_trans ?_ (abs_re_le_norm _)) (le_trans ?_ (abs_im_le_norm _))
      · simp only [sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_self, add_zero]
        rw [abs_sub_comm]
        exact le_abs_self _
      · simp [hη]
    have h3 : ‖k y * I / ((e + y * I) - ζ)‖ ≤ 2 * M / (1 + |y|) * m (y - η) := by
      rw [norm_div, norm_mul, norm_I, mul_one, div_eq_mul_inv]
      refine mul_le_mul ((hk y).trans ?_) (inv_anti₀ (lt_max_of_lt_left hs0) h2)
        (by positivity) (by positivity)
      refine (div_le_div_of_nonneg_left hM (by positivity) h1).trans_eq ?_
      field_simp
    refine h3.trans ?_
    simp only [hB]
    by_cases hy : y ∈ J
    · rw [indicator_of_mem hy]
      have : 2 * M / (1 + |y|) ≤ 2 * M :=
        div_le_self (by positivity) (by linarith [abs_nonneg y])
      refine (mul_le_mul_of_nonneg_right this (hm0 _)).trans (le_add_of_nonneg_left ?_)
      positivity
    · rw [indicator_of_notMem hy, mul_zero, add_zero]
      have hy1 : 1 ≤ |y - η| := by
        by_contra hcon
        have := abs_lt.1 (not_le.1 hcon)
        exact hy ⟨by linarith, by linarith⟩
      have hy2 : 1 + |y| ≤ (2 + |R|) * |y - η| := by
        have h4 : |y| ≤ |y - η| + |η| := by simpa using abs_add_le (y - η) η
        nlinarith [abs_nonneg R, mul_le_mul_of_nonneg_left hy1 (abs_nonneg R)]
      have hmle : m (y - η) ≤ (2 + |R|) / (1 + |y|) := by
        refine (inv_anti₀ (one_pos.trans_le hy1) (le_max_right _ _)).trans ?_
        rw [inv_eq_one_div, div_le_div_iff₀ (one_pos.trans_le hy1) (by positivity), one_mul]
        exact hy2
      refine (mul_le_mul_of_nonneg_left hmle (by positivity)).trans ?_
      have hsq : 1 + y ^ 2 ≤ (1 + |y|) ^ 2 := by nlinarith [sq_abs y, abs_nonneg y]
      calc 2 * M / (1 + |y|) * ((2 + |R|) / (1 + |y|))
          = 2 * M * (2 + |R|) * ((1 + |y|) ^ 2)⁻¹ := by
            field_simp
        _ ≤ 2 * M * (2 + |R|) * (1 + y ^ 2)⁻¹ := by gcongr
  refine (norm_integral_le_of_norm_le hBint (ae_of_all _ hbound)).trans ?_
  have hmJ : ∫ y, J.indicator (fun y ↦ m (y - η)) y = ∫ t in (-1 : ℝ)..1, m t := by
    rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_comp_sub_right]
    congr 1 <;> ring
  have hBval : ∫ y, B y = 2 * M * (2 + |R|) * π + 2 * M * ∫ t in (-1 : ℝ)..1, m t := by
    rw [hB, integral_add (integrable_inv_one_add_sq.const_mul _) (hind.const_mul _),
      integral_const_mul, integral_const_mul, integral_univ_inv_one_add_sq, hmJ]
  rw [hBval]
  have h5 := mul_le_mul_of_nonneg_left (integral_inv_max_le hs0) (show 0 ≤ 2 * M by positivity)
  have h6 : 0 ≤ 2 * M * (2 + |R|) * π * |Real.log s| := by positivity
  nlinarith [h5, h6]

/-- The sector `A_k` is open. -/
lemma isOpen_sector (k : ℝ) : IsOpen (sector k) :=
  (isOpen_lt continuous_const continuous_re).inter
    (isOpen_lt continuous_im.abs (continuous_const.mul continuous_re))

/-- A nonzero point of the closed sector `|Im z| ≤ k Re z`, divided by `R > 0`, is in the slit
plane. -/
private lemma div_mem_slitPlane_of_abs_im_le {k R : ℝ} (hk : 0 < k) (hR : 0 < R) {z : ℂ}
    (h1 : |z.im| ≤ k * z.re) (hz0 : z ≠ 0) : z / R ∈ slitPlane := by
  refine Or.inl ?_
  rw [div_ofReal_re]
  refine div_pos (lt_of_not_ge fun hre ↦ hz0 ?_) hR
  have h2 : k * z.re ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hk.le hre
  have h3 : z.im = 0 := abs_nonpos_iff.1 (h1.trans h2)
  have h4 : z.re = 0 :=
    le_antisymm hre (nonneg_of_mul_nonneg_right ((abs_nonneg _).trans h1) hk)
  exact Complex.ext h4 h3

/-- A function of logarithmic growth at the origin, multiplied by `(w/R)^δ`, tends to `0`. -/
private lemma tendsto_cpow_mul_of_log_growth {F : ℂ → ℂ} {S : Set ℂ} {R δ C B : ℝ} (hR : 0 < R)
    (hδ : 0 < δ)
    (hF : ∀ w ∈ S, w ≠ 0 → ‖F w‖ ≤ C + B * |Real.log ‖w‖|) :
    Tendsto (fun w : ℂ ↦ (w / R) ^ (δ : ℂ) * F w) (𝓝[S] 0) (𝓝 0) := by
  have hδ0 : (δ : ℂ) ≠ 0 := ofReal_ne_zero.2 hδ.ne'
  set u : ℝ → ℝ := fun t ↦ (t / R) ^ δ * (C + B * |Real.log t|) with hu
  have hu0 : Tendsto u (𝓝[≥] 0) (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ t ^ δ) (𝓝[>] 0) (𝓝 0) := by
      have := (Real.continuousAt_rpow_const 0 δ (Or.inr hδ.le)).tendsto
      rw [Real.zero_rpow hδ.ne'] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h2 := (tendsto_log_mul_rpow_nhdsGT_zero hδ).abs
    rw [abs_zero] at h2
    have h3 := ((h1.const_mul C).add (h2.const_mul B)).const_mul (R ^ δ)⁻¹
    simp only [mul_zero, add_zero] at h3
    have h4 : Tendsto u (𝓝[>] 0) (𝓝 0) := by
      refine h3.congr' (eventually_of_mem self_mem_nhdsWithin fun t (ht : 0 < t) ↦ ?_)
      simp only [hu, Real.div_rpow ht.le hR.le, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg ht.le δ)]
      ring
    have h5 : u 0 = 0 := by simp [hu, Real.zero_rpow hδ.ne']
    rw [← insert_Ioi, nhdsWithin_insert, tendsto_sup]
    exact ⟨by simpa only [h5] using tendsto_pure_nhds u 0, h4⟩
  have hnorm : Tendsto (fun w : ℂ ↦ ‖w‖) (𝓝[S] 0) (𝓝[≥] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_norm_zero.mono_left nhdsWithin_le_nhds)
      (Eventually.of_forall fun w ↦ norm_nonneg w)
  refine squeeze_zero_norm' ?_ (hu0.comp hnorm)
  filter_upwards [self_mem_nhdsWithin] with w hw
  rcases eq_or_ne w 0 with rfl | hw0
  · simp [hu, zero_cpow hδ0, Real.zero_rpow hδ.ne']
  rw [norm_mul, norm_cpow_real, norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le]
  exact mul_le_mul_of_nonneg_left (hF w hw hw0) (by positivity)

/-- The point `R` of the boundary of the truncated sector shows that the boundary bound is
nonnegative. -/
private lemma nonneg_of_frontier_sector {k R M : ℝ} (hk : 0 < k) (hR : 0 < R) {F : ℂ → ℂ}
    (hM : ∀ z ∈ frontier (sector k ∩ ball 0 R) \ {0}, ‖F z‖ ≤ M) : 0 ≤ M := by
  have hQo : IsOpen (sector k ∩ ball 0 R) := (isOpen_sector k).inter isOpen_ball
  have hRcl : (R : ℂ) ∈ closure (sector k ∩ ball 0 R) := by
    have h1 : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[<] R) (𝓝 (R : ℂ)) :=
      continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto h1 ?_
    filter_upwards [Ioo_mem_nhdsLT hR] with t ht
    refine ⟨⟨by simpa using ht.1, ?_⟩, ?_⟩
    · simpa using mul_pos hk ht.1
    · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
      exact ht.2
  have hRQ : (R : ℂ) ∉ sector k ∩ ball 0 R := fun h ↦ by
    have := mem_ball_zero_iff.1 h.2
    rw [Complex.norm_real, Real.norm_of_nonneg hR.le] at this
    exact this.false
  refine (norm_nonneg _).trans (hM R ⟨?_, ofReal_ne_zero.2 hR.ne'⟩)
  rw [hQo.frontier_eq]
  exact ⟨hRcl, hRQ⟩

/-- **The weak form of the Phragmén–Lindelöf theorem** used in Section 3.3: a function analytic in
the truncated sector `A_k ∩ {|ζ| < R}`, continuous up to the boundary off the origin, bounded by `M`
on the boundary off the origin and `O(log(1/|ζ|))` at the origin is bounded by `M`. -/
theorem norm_le_of_log_growth_sector {k R M A B : ℝ} (hk : 0 < k) (hR : 0 < R) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (sector k ∩ ball 0 R))
    (hFc : ContinuousOn F (closure (sector k ∩ ball 0 R) \ {0}))
    (hM : ∀ z ∈ frontier (sector k ∩ ball 0 R) \ {0}, ‖F z‖ ≤ M)
    (hlog : ∀ z ∈ sector k ∩ ball 0 R, ‖F z‖ ≤ A + B * |Real.log ‖z‖|) :
    ∀ z ∈ sector k ∩ ball 0 R, ‖F z‖ ≤ M := by
  set Q : Set ℂ := sector k ∩ ball 0 R
  have hQo : IsOpen Q := (isOpen_sector k).inter isOpen_ball
  have hQb : Bornology.IsBounded Q := isBounded_ball.subset inter_subset_right
  have hQR : closure Q ⊆ closedBall 0 R :=
    closure_minimal (inter_subset_right.trans ball_subset_closedBall) isClosed_closedBall
  have hQs : closure Q ⊆ {z : ℂ | |z.im| ≤ k * z.re} :=
    closure_minimal (fun z hz ↦ hz.1.2.le)
      (isClosed_le continuous_im.abs (continuous_const.mul continuous_re))
  have hslit : ∀ z ∈ closure Q, z ≠ 0 → z / R ∈ slitPlane := fun z hz hz0 ↦
    div_mem_slitPlane_of_abs_im_le hk hR (hQs hz) hz0
  have hM0 : 0 ≤ M := nonneg_of_frontier_sector hk hR hM
  have main : ∀ δ : ℝ, 0 < δ → ∀ z ∈ Q, (‖z‖ / R) ^ δ * ‖F z‖ ≤ M := by
    intro δ hδ z hz
    set G : ℂ → ℂ := fun w ↦ (w / R) ^ (δ : ℂ) * F w with hG
    have hGn : ∀ w, ‖G w‖ = (‖w‖ / R) ^ δ * ‖F w‖ := by
      intro w
      simp only [hG, norm_mul, norm_cpow_real, norm_div, Complex.norm_real,
        Real.norm_of_nonneg hR.le]
    have hδ0 : (δ : ℂ) ≠ 0 := ofReal_ne_zero.2 hδ.ne'
    have hG0 : G 0 = 0 := by simp [hG, zero_cpow hδ0]
    have hfr : ∀ w ∈ closure Q, w ≠ 0 → w ∉ Q → ‖F w‖ ≤ M := fun w hw hw0 hwQ ↦
      hM w ⟨by rw [hQo.frontier_eq]; exact ⟨hw, hwQ⟩, hw0⟩
    have hGd : DifferentiableOn ℂ G Q := fun w hw ↦ by
      have hw0 : w ≠ 0 := by
        rintro rfl
        exact lt_irrefl _ hw.1.1
      exact ((differentiableAt_id.div_const _).cpow_const
        (hslit w (subset_closure hw) hw0)).differentiableWithinAt.mul (hF w hw)
    have hGc : ContinuousOn G (closure Q) := by
      intro w hw
      rcases eq_or_ne w 0 with rfl | hw0
      · rw [ContinuousWithinAt, hG0]
        refine tendsto_cpow_mul_of_log_growth (C := M + |A|) (B := |B|) hR hδ fun w hw hw0 ↦ ?_
        by_cases hwQ : w ∈ Q
        · refine (hlog w hwQ).trans ?_
          have := mul_le_mul_of_nonneg_right (le_abs_self B) (abs_nonneg (Real.log ‖w‖))
          linarith [le_abs_self A]
        · have := mul_nonneg (abs_nonneg B) (abs_nonneg (Real.log ‖w‖))
          linarith [hfr w hw hw0 hwQ, abs_nonneg A]
      · have h1 : ContinuousAt (fun w : ℂ ↦ (w / R) ^ (δ : ℂ)) w :=
          (continuousAt_id.div_const _).cpow continuousAt_const (hslit w hw hw0)
        have h2 : ContinuousWithinAt F (closure Q) w := by
          refine (hFc w ⟨hw, hw0⟩).mono_of_mem_nhdsWithin ?_
          exact inter_mem_nhdsWithin _ (isOpen_compl_singleton.mem_nhds hw0)
        exact h1.continuousWithinAt.mul h2
    have hfront : ∀ w ∈ frontier Q, ‖G w‖ ≤ M := by
      intro w hw
      rcases eq_or_ne w 0 with rfl | hw0
      · rwa [hG0, norm_zero]
      rw [hQo.frontier_eq] at hw
      have hwR : ‖w‖ / R ≤ 1 := (div_le_one hR).2 (mem_closedBall_zero_iff.1 (hQR hw.1))
      rw [hGn]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        (Real.rpow_le_one (by positivity) hwR hδ.le)).trans (hfr w hw.1 hw0 hw.2)
    rw [← hGn]
    exact Complex.norm_le_of_forall_mem_frontier_norm_le hQb ⟨hGd, hGc⟩ hfront (subset_closure hz)
  intro z hz
  have hz0 : 0 < ‖z‖ := by
    refine norm_pos_iff.2 ?_
    rintro rfl
    exact lt_irrefl _ hz.1.1
  have hlim : Tendsto (fun δ : ℝ ↦ (‖z‖ / R) ^ δ * ‖F z‖) (𝓝[>] 0) (𝓝 ‖F z‖) := by
    have := ((Real.continuousAt_const_rpow (b := 0) (div_pos hz0 hR).ne').tendsto.mul_const
      ‖F z‖).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    rwa [Real.rpow_zero, one_mul] at this
  exact le_of_tendsto hlim (eventually_of_mem self_mem_nhdsWithin fun δ hδ ↦ main δ hδ z hz)

end SepSing
