/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import SeparationOfSingularities.Defs

/-!
# The Poincaré pair

The two half-lines `(-∞, 0]` and `[0, ∞)`, for which Poincaré proved the first theorem on the
separation of singularities, are not a bs-pair in `ℂ`. The paper quotes this fact from [HN01]. The
function that does not split is `1` in the upper half-plane and `-1` in the lower one.
-/

public section

open Complex Set MeasureTheory Metric Filter Topology
open scoped Real

namespace SepSing

/-- An entire function, up to an isolated singularity at the origin, with
`|h(z)| ≤ A + B |log |z||` is constant. -/
theorem exists_eq_const_of_norm_le_log {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h {0}ᶜ) {A B : ℝ}
    (hb : ∀ z ≠ 0, ‖h z‖ ≤ A + B * |Real.log ‖z‖|) : ∃ c, ∀ z ≠ 0, h z = c := by
  -- the singularity at the origin is removable
  have h0 : Tendsto (fun z : ℂ ↦ z * h z) (𝓝[≠] 0) (𝓝 0) := by
    have hlim : Tendsto (fun z : ℂ ↦ |A| * ‖z‖ + |B| * |‖z‖ * Real.log ‖z‖|) (𝓝 0) (𝓝 0) := by
      have hc : Continuous fun z : ℂ ↦ |A| * ‖z‖ + |B| * |‖z‖ * Real.log ‖z‖| :=
        (continuous_norm.const_mul _).add
          ((Real.continuous_mul_log.comp continuous_norm).abs.const_mul _)
      simpa using hc.tendsto 0
    refine squeeze_zero_norm' ?_ (hlim.mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [norm_mul, abs_mul, abs_norm]
    have h1 : ‖h z‖ ≤ |A| + |B| * |Real.log ‖z‖| := (hb z hz).trans
      (add_le_add (le_abs_self A) (mul_le_mul_of_nonneg_right (le_abs_self B) (abs_nonneg _)))
    exact (mul_le_mul_of_nonneg_left h1 (norm_nonneg z)).trans_eq (by ring)
  set H := Function.update h 0 (limUnder (𝓝[≠] 0) h)
  have hHh : ∀ z ≠ 0, H z = h z := fun z hz ↦ Function.update_of_ne hz _ _
  have hHd : Differentiable ℂ H := by
    rw [← differentiableOn_univ]
    refine Complex.differentiableOn_update_limUnder_of_isLittleO univ_mem
      (hh.mono fun z hz ↦ hz.2) ?_
    refine (Asymptotics.isLittleO_iff_tendsto' ?_).2 ?_
    · filter_upwards [self_mem_nhdsWithin] with z hz h
      exact absurd (inv_eq_zero.1 h) (by simpa using hz)
    · have h1 : Tendsto (fun z : ℂ ↦ z * h z - z * h 0) (𝓝[≠] 0) (𝓝 (0 - 0 * h 0)) :=
        h0.sub ((tendsto_id.mono_left nhdsWithin_le_nhds).mul_const _)
      rw [zero_mul, sub_zero] at h1
      refine h1.congr fun z ↦ ?_
      rw [sub_zero, div_inv_eq_mul]
      ring
  -- Cauchy's estimate on large circles
  have hder : ∀ w, deriv H w = 0 := fun w ↦ by
    have hlim : Tendsto (fun T : ℝ ↦ (|A| + |B| * Real.log (2 * T)) / T) atTop (𝓝 0) := by
      have h1 : Tendsto (fun T : ℝ ↦ (|A| + |B| * Real.log 2) / T + |B| * (Real.log T / T))
          atTop (𝓝 (0 + |B| * 0)) :=
        (tendsto_const_nhds.div_atTop tendsto_id).add
          (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.const_mul _)
      rw [mul_zero, add_zero] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with T hT
      rw [Real.log_mul two_ne_zero hT.ne']
      ring
    refine norm_le_zero_iff.1 (ge_of_tendsto hlim ?_)
    filter_upwards [eventually_ge_atTop (‖w‖ + 1)] with T hT
    have hT0 : 0 < T := by linarith [norm_nonneg w]
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hT0 hHd.diffContOnCl fun z hz ↦ ?_
    rw [mem_sphere_iff_norm] at hz
    have h1 : 1 ≤ ‖z‖ := by
      have := norm_sub_le z w
      linarith
    have h2 : ‖z‖ ≤ 2 * T := by
      have := norm_le_norm_add_norm_sub' z w
      linarith
    have h3 : z ≠ 0 := norm_pos_iff.1 (one_pos.trans_le h1)
    rw [hHh z h3]
    refine (hb z h3).trans (add_le_add (le_abs_self A) ?_)
    rw [abs_of_nonneg (Real.log_nonneg h1)]
    exact mul_le_mul (le_abs_self B) (Real.log_le_log (one_pos.trans_le h1) h2)
      (Real.log_nonneg h1) (abs_nonneg B)
  exact ⟨H 0, fun z hz ↦ (hHh z hz).symm.trans (is_const_of_deriv_eq_zero hHd hder z 0)⟩

/-- `f = a - c` off the real line, for `a(z) = log z / (πi)`, `c(z) = log(-z) / (πi)`. -/
private theorem sign_im_eq_log_sub_log_neg {z : ℂ} (hz : z.im ≠ 0) :
    (if 0 < z.im then 1 else -1 : ℂ) = log z / (π * I) - log (-z) / (π * I) := by
  have hπ : (π : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) I_ne_zero
  rw [← sub_div, eq_div_iff hπ]
  simp only [log, norm_neg]
  rcases hz.lt_or_gt with h | h
  · rw [ite_eq_right h.not_gt, arg_neg_eq_arg_add_pi_of_im_neg h]
    push_cast
    ring
  · rw [ite_eq_left h, arg_neg_eq_arg_sub_pi_of_im_pos h]
    push_cast
    ring

/-- The growth of `log w / (πi)`. -/
private theorem norm_log_div_le (w : ℂ) : ‖log w / (π * I)‖ ≤ 1 + |Real.log ‖w‖| := by
  rw [norm_div, norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg Real.pi_pos.le,
    div_le_iff₀ Real.pi_pos]
  have h3 : ‖log w‖ ≤ |Real.log ‖w‖| + π := by
    refine (norm_le_abs_re_add_abs_im _).trans ?_
    rw [log_re, log_im]
    exact add_le_add le_rfl (abs_arg_le_pi w)
  nlinarith [Real.pi_gt_three, abs_nonneg (Real.log ‖w‖)]

/-- The function `f₁ - a` on the slit plane, continued by `-c - f₂` on the reflected slit plane,
is analytic off the origin, hence constant. -/
private theorem exists_eq_log_add_const {f₁ f₂ : ℂ → ℂ} (hd₁ : DifferentiableOn ℂ f₁ slitPlane)
    (hd₂ : DifferentiableOn ℂ f₂ (Neg.neg ⁻¹' slitPlane)) {M₁ M₂ : ℝ}
    (hM₁ : ∀ z ∈ slitPlane, ‖f₁ z‖ ≤ M₁) (hM₂ : ∀ z, -z ∈ slitPlane → ‖f₂ z‖ ≤ M₂)
    (hsum : ∀ z : ℂ, z.im ≠ 0 → (if 0 < z.im then 1 else -1 : ℂ) = f₁ z + f₂ z) :
    ∃ κ : ℂ, ∀ z ∈ slitPlane, f₁ z = log z / (π * I) + κ := by
  classical
  set a : ℂ → ℂ := fun z ↦ log z / (π * I) with ha
  set c : ℂ → ℂ := fun z ↦ log (-z) / (π * I) with hc
  have hagree : ∀ z : ℂ, z ∈ slitPlane → -z ∈ slitPlane → f₁ z - a z = -c z - f₂ z := by
    intro z hz hz'
    have him : z.im ≠ 0 := fun h ↦ by
      rw [mem_slitPlane_iff] at hz hz'
      simp only [h, neg_re, neg_im, neg_zero, ne_eq, not_true_eq_false, or_false] at hz hz'
      linarith
    simp only [ha, hc]
    linear_combination sign_im_eq_log_sub_log_neg him - hsum z him
  set h : ℂ → ℂ := fun z ↦ if z ∈ slitPlane then f₁ z - a z else -c z - f₂ z with hh
  have hneg : ∀ z : ℂ, z ≠ 0 → z ∉ slitPlane → -z ∈ slitPlane := fun z hz hs ↦ by
    rw [mem_slitPlane_iff] at hs ⊢
    push Not at hs
    exact Or.inl (neg_pos.2 (hs.1.lt_of_ne fun h ↦ hz (Complex.ext h hs.2)))
  have ho₂ : IsOpen (Neg.neg ⁻¹' slitPlane) := isOpen_slitPlane.preimage continuous_neg
  have hhd : DifferentiableOn ℂ h {0}ᶜ := by
    intro z hz
    refine DifferentiableAt.differentiableWithinAt ?_
    by_cases hs : z ∈ slitPlane
    · have hd : DifferentiableAt ℂ (fun w ↦ f₁ w - a w) z :=
        (hd₁.differentiableAt (isOpen_slitPlane.mem_nhds hs)).sub
          ((differentiableAt_log hs).div_const _)
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_slitPlane.mem_nhds hs] with w hw
      exact ite_eq_left hw
    · have hs' := hneg z hz hs
      have hd : DifferentiableAt ℂ (fun w ↦ -c w - f₂ w) z :=
        (((differentiableAt_id.neg.clog hs').div_const _).neg).sub
          (hd₂.differentiableAt (ho₂.mem_nhds hs'))
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [ho₂.mem_nhds hs'] with w hw
      simp only [hh]
      split_ifs with hw'
      · exact hagree w hw' hw
      · rfl
  have hbound : ∀ z ≠ 0, ‖h z‖ ≤ (max M₁ M₂ + 1) + 1 * |Real.log ‖z‖| := fun z hz ↦ by
    rw [one_mul, add_assoc]
    simp only [hh]
    split_ifs with hs
    · exact (norm_sub_le _ _).trans
        (add_le_add ((hM₁ z hs).trans (le_max_left _ _)) (norm_log_div_le z))
    · refine (norm_sub_le _ _).trans ?_
      rw [norm_neg, add_comm (max M₁ M₂)]
      refine add_le_add ?_ ((hM₂ z (hneg z hz hs)).trans (le_max_right _ _))
      simpa only [norm_neg] using norm_log_div_le (-z)
  obtain ⟨κ, hκ⟩ := exists_eq_const_of_norm_le_log hhd hbound
  refine ⟨κ, fun z hz ↦ ?_⟩
  have := hκ z (slitPlane_ne_zero hz)
  simp only [hh, ite_eq_left hz, ha] at this
  linear_combination this

/-- **The Poincaré pair** `S₁ = (-∞, 0]`, `S₂ = [0, ∞)` is not a bs-pair in `ℂ`. -/
theorem poincare_not_isBSPair :
    ¬ IsBSPair univ {z : ℂ | z.im = 0 ∧ z.re ≤ 0} {z : ℂ | z.im = 0 ∧ 0 ≤ z.re} := by
  intro hbs
  set f : ℂ → ℂ := fun z ↦ if 0 < z.im then 1 else -1 with hf
  set S₁ : Set ℂ := {z : ℂ | z.im = 0 ∧ z.re ≤ 0} with hS₁
  set S₂ : Set ℂ := {z : ℂ | z.im = 0 ∧ 0 ≤ z.re} with hS₂
  have hU : ∀ z : ℂ, z ∈ univ \ (S₁ ∪ S₂) ↔ z.im ≠ 0 := fun z ↦ by
    simp only [hS₁, hS₂, Set.mem_sdiff, mem_univ, true_and, mem_union, mem_ofPred_eq]
    exact ⟨fun h h0 ↦ h ((le_total z.re 0).imp (⟨h0, ·⟩) (⟨h0, ·⟩)),
      fun h h' ↦ h (h'.elim And.left And.left)⟩
  have h1 : ∀ z : ℂ, z ∈ univ \ S₁ ↔ z ∈ slitPlane := fun z ↦ by
    simp only [hS₁, Set.mem_sdiff, mem_univ, true_and, mem_ofPred_eq, mem_slitPlane_iff,
      not_and', ne_eq, or_iff_not_imp_left, not_lt]
  have h2 : ∀ z : ℂ, z ∈ univ \ S₂ ↔ -z ∈ slitPlane := fun z ↦ by
    simp only [hS₂, Set.mem_sdiff, mem_univ, true_and, mem_ofPred_eq, mem_slitPlane_iff,
      neg_re, neg_im, neg_pos, ne_eq, neg_eq_zero, not_and', or_iff_not_imp_left, not_lt]
  have hfH : IsHInf f (univ \ (S₁ ∪ S₂)) := by
    refine ⟨fun z hz ↦ ?_, 1, fun z _ ↦ ?_⟩
    · have hz' := (hU z).1 hz
      refine DifferentiableAt.differentiableWithinAt ?_
      rcases hz'.lt_or_gt with h | h
      · refine (differentiableAt_const (-1 : ℂ)).congr_of_eventuallyEq ?_
        filter_upwards [(isOpen_lt continuous_im continuous_const).mem_nhds h] with w hw
        exact ite_eq_right (not_lt.2 (le_of_lt hw))
      · refine (differentiableAt_const (1 : ℂ)).congr_of_eventuallyEq ?_
        filter_upwards [(isOpen_lt continuous_const continuous_im).mem_nhds h] with w hw
        exact ite_eq_left hw
    · simp only [hf]
      split_ifs <;> simp
  obtain ⟨f₁, f₂, ⟨hd₁, M₁, hM₁⟩, ⟨hd₂, M₂, hM₂⟩, hsum⟩ := hbs f hfH
  have hS : univ \ S₁ = slitPlane := Set.ext h1
  have hS' : univ \ S₂ = Neg.neg ⁻¹' slitPlane := Set.ext h2
  rw [hS] at hd₁ hM₁
  rw [hS'] at hd₂ hM₂
  obtain ⟨κ, hκ⟩ := exists_eq_log_add_const hd₁ hd₂ hM₁ hM₂
    fun z hz ↦ hsum z ((hU z).2 hz)
  -- so `f₁ = a + κ` on the positive half-line, and it is not bounded there
  set L : ℝ := π * (M₁ + ‖κ‖) + 1
  have hx : (Real.exp L : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.2 (Real.exp_pos L)
  have h3 : ‖log (Real.exp L) / (π * I)‖ ≤ M₁ + ‖κ‖ := by
    rw [show log (Real.exp L) / (π * I) = f₁ (Real.exp L) - κ by rw [hκ _ hx]; ring]
    exact (norm_sub_le _ _).trans (add_le_add (hM₁ _ hx) le_rfl)
  have h4 : ‖log (Real.exp L) / (π * I)‖ = |L| / π := by
    rw [← ofReal_log (Real.exp_pos L).le, Real.log_exp, norm_div, norm_mul, norm_I, mul_one,
      norm_real, norm_real, Real.norm_eq_abs, Real.norm_of_nonneg Real.pi_pos.le]
  rw [h4, div_le_iff₀ Real.pi_pos] at h3
  have h5 := le_abs_self L
  linarith

end SepSing
