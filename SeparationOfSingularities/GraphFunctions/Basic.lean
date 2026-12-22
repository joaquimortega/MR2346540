/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import SeparationOfSingularities.Defs
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The Cauchy integrals over arcs of graphs (Section 2.4)

The definitions, the elementary facts on the trapezoid and on the parametrization of a graph, the
logarithm as a primitive of `z' / (z - ζ)`, and the limit of the Cauchy integral at an end point.
-/

@[expose] public noncomputable section

open Complex Set MeasureTheory Metric Filter Topology
open scoped Interval Real

namespace SepSing

/-- `φ` is of class `C^{1+ε}` on the line, with constant `H`, and `|φ'| ≤ 1/2` (condition (18)). -/
structure IsHolderC1 (φ : ℝ → ℝ) (ε H : ℝ) : Prop where
  /-- `φ` is of class `C¹`. -/
  contDiff : ContDiff ℝ 1 φ
  /-- `φ'` is Hölder continuous. -/
  holder : ∀ s t : ℝ, |deriv φ s - deriv φ t| ≤ H * |s - t| ^ ε
  /-- `|φ'| ≤ 1/2`. -/
  abs_deriv_le : ∀ t, |deriv φ t| ≤ 1 / 2

/-- A `C^{1+ε}` function on `[0, b]` with `φ(0) = φ'(0) = 0` agrees near `0` with a `C^{1+ε}`
function on the line with `|φ'| ≤ 1/2`. -/
theorem exists_isHolderC1_eqOn {φ : ℝ → ℝ} {b : ℝ} (hb : 0 < b) (hφ : IsHolderFlatAtZero φ b) :
    ∃ (ψ : ℝ → ℝ) (b' ε H : ℝ), 0 < b' ∧ b' ≤ b ∧ 0 < ε ∧ IsHolderC1 ψ ε H ∧ deriv ψ 0 = 0 ∧
      EqOn ψ φ (Icc 0 b') := by
  obtain ⟨ε, H, hε, hH⟩ := hφ.holder
  set p := derivWithin φ (Icc 0 b)
  have hH0 : 0 ≤ H := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans
    (hH b (right_mem_Icc.2 hb.le) 0 (left_mem_Icc.2 hb.le)))
    (Real.rpow_pos_of_pos (by simpa [abs_of_pos hb]) _)
  set b' := min b ((1 / (2 * (H + 1))) ^ ε⁻¹)
  have hb' : 0 < b' := lt_min hb (Real.rpow_pos_of_pos (by positivity) _)
  have hb'b : b' ≤ b := min_le_left _ _
  have hsmall : H * b' ^ ε ≤ 1 / 2 := by
    have h1 : b' ^ ε ≤ 1 / (2 * (H + 1)) := by
      refine (Real.rpow_le_rpow hb'.le (min_le_right _ _) hε.le).trans_eq ?_
      rw [Real.rpow_inv_rpow (by positivity) hε.ne']
    refine (mul_le_mul_of_nonneg_left h1 hH0).trans ?_
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    linarith
  set c : ℝ → ℝ := fun t ↦ max 0 (min t b') with hc
  have hcmem : ∀ t, c t ∈ Icc (0 : ℝ) b' := fun t ↦
    ⟨le_max_left _ _, max_le hb'.le (min_le_right _ _)⟩
  have hcmem' : ∀ t, c t ∈ Icc (0 : ℝ) b := fun t ↦ Icc_subset_Icc_right hb'b (hcmem t)
  have hpc : ContinuousOn p (Icc 0 b) :=
    hφ.contDiffOn.continuousOn_derivWithin (uniqueDiffOn_Icc hb) le_rfl
  set P : ℝ → ℝ := fun t ↦ p (c t) with hP
  have hPc : Continuous P := hpc.comp_continuous (by fun_prop) hcmem'
  set ψ : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, P s with hψ
  have hder : ∀ t, HasDerivAt ψ (P t) t := fun t ↦ (hPc.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hderiv : deriv ψ = P := funext fun t ↦ (hder t).deriv
  have hp0 : p 0 = 0 := hφ.derivWithin_zero
  refine ⟨ψ, b', ε, H, hb', hb'b, hε, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · exact contDiff_one_iff_deriv.2 ⟨fun t ↦ (hder t).differentiableAt, hderiv ▸ hPc⟩
  · intro s t
    rw [hderiv]
    refine (hH _ (hcmem' s) _ (hcmem' t)).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg _) ?_ hε.le) hH0)
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) ?_)
    exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le le_rfl (by simp))
  · intro t
    rw [hderiv]
    have h1 := hH _ (hcmem' t) 0 (left_mem_Icc.2 hb.le)
    rw [hp0, sub_zero, sub_zero, abs_of_nonneg (hcmem t).1] at h1
    exact h1.trans ((mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (hcmem t).1 (hcmem t).2 hε.le) hH0).trans hsmall)
  · have h0 : c 0 = 0 := by simp [hc, hb'.le]
    rw [hderiv, hP]
    simp only [h0, hp0]
  · intro t ht
    have htb : Icc (0 : ℝ) t ⊆ Icc 0 b := Icc_subset_Icc_right (ht.2.trans hb'b)
    have h1 : ∫ s in (0 : ℝ)..t, P s = ∫ s in (0 : ℝ)..t, p s := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht.1] at hs
      have : c s = s := by simp [hc, min_eq_left (hs.2.trans ht.2), hs.1]
      simp only [hP, this]
    have h2 : ∫ s in (0 : ℝ)..t, p s = φ t - φ 0 := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
        (hφ.contDiffOn.continuousOn.mono htb) (fun s hs ↦ ?_)
        ((hpc.mono htb).intervalIntegrable_of_Icc ht.1)
      have hsb : s < b := hs.2.trans_le (ht.2.trans hb'b)
      exact ((hφ.contDiffOn.differentiableOn one_ne_zero s
        ⟨hs.1.le, hsb.le⟩).hasDerivWithinAt).hasDerivAt (Icc_mem_nhds hs.1 hsb)
    simp only [hψ, h1, h2, hφ.map_zero, sub_zero]

/-- The Hölder exponent can be decreased. -/
theorem IsHolderC1.mono {φ : ℝ → ℝ} {ε ε' H : ℝ} (hφ : IsHolderC1 φ ε H) (h0 : 0 < ε')
    (h : ε' ≤ ε) : IsHolderC1 φ ε' (max H 1) := by
  refine ⟨hφ.contDiff, fun s t ↦ ?_, hφ.abs_deriv_le⟩
  have ha := abs_nonneg (s - t)
  rcases le_total |s - t| 1 with h1 | h1
  · rcases ha.eq_or_lt with h2 | h2
    · have : s = t := by simpa [sub_eq_zero] using h2.symm
      subst this
      simp [Real.zero_rpow h0.ne']
    · refine (hφ.holder s t).trans ?_
      have h3 := Real.rpow_le_rpow_of_exponent_ge h2 h1 h
      have h4 := Real.rpow_nonneg ha ε
      nlinarith [le_max_left H 1, le_max_right H 1]
  · have h3 := Real.one_le_rpow h1 h0.le
    have h4 : |deriv φ s - deriv φ t| ≤ 1 := by
      have := abs_sub (deriv φ s) (deriv φ t)
      linarith [hφ.abs_deriv_le s, hφ.abs_deriv_le t]
    nlinarith [le_max_right H 1]

/-- The piecewise linear function `f^x` of Section 2.4 (Figure 5): `0` outside `(x, X)`, `1` on
`[x + h, X - h]`, linear on `[x, x + h]` and on `[X - h, X]`. -/
def trapezoid (x X h t : ℝ) : ℝ := max 0 (min 1 (min ((t - x) / h) ((X - t) / h)))

/-- The arc `{t + iφ(t) : x ≤ t ≤ X}` of the graph of `φ` (formula (19)). -/
def graphArc (φ : ℝ → ℝ) (x X : ℝ) : Set ℂ := graphPt φ '' Icc x X

/-- The derivative `1 + iφ'(t)` of the parametrization of the graph. -/
def graphDeriv (φ : ℝ → ℝ) (t : ℝ) : ℂ := 1 + ((deriv φ t : ℝ) : ℂ) * I

/-- The Cauchy integral `(1/2πi) ∫_x^X f^x(t) (1 + iφ'(t)) / (t + iφ(t) - ζ) dt` of formula (20). -/
def graphCauchy (φ : ℝ → ℝ) (x X h : ℝ) (ζ : ℂ) : ℂ :=
  (2 * π * I)⁻¹ * ∫ t in x..X, (trapezoid x X h t : ℂ) * graphDeriv φ t / (graphPt φ t - ζ)

variable {φ φ₁ φ₂ : ℝ → ℝ} {x X h ε H : ℝ}

/-! ### Elementary facts on the trapezoid and on the parametrization -/

private lemma continuous_trapezoid (x X h : ℝ) : Continuous (trapezoid x X h) := by
  unfold trapezoid; fun_prop

private lemma trapezoid_nonneg (x X h t : ℝ) : 0 ≤ trapezoid x X h t := le_max_left _ _

private lemma trapezoid_le_one (x X h t : ℝ) : trapezoid x X h t ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private lemma abs_trapezoid_le_one (x X h t : ℝ) : |trapezoid x X h t| ≤ 1 := by
  rw [abs_of_nonneg (trapezoid_nonneg ..)]; exact trapezoid_le_one ..

private lemma trapezoid_le_left {x X h t : ℝ} (hh : 0 < h) (ht : x ≤ t) :
    trapezoid x X h t ≤ (t - x) / h :=
  max_le (div_nonneg (sub_nonneg.2 ht) hh.le) ((min_le_right _ _).trans (min_le_left _ _))

private lemma trapezoid_le_right {x X h t : ℝ} (hh : 0 < h) (ht : t ≤ X) :
    trapezoid x X h t ≤ (X - t) / h :=
  max_le (div_nonneg (sub_nonneg.2 ht) hh.le) ((min_le_right _ _).trans (min_le_right _ _))

private lemma trapezoid_left {h : ℝ} (hh : 0 < h) (x X : ℝ) : trapezoid x X h x = 0 :=
  le_antisymm ((trapezoid_le_left hh le_rfl).trans_eq (by simp)) (trapezoid_nonneg ..)

private lemma trapezoid_right {h : ℝ} (hh : 0 < h) (x X : ℝ) : trapezoid x X h X = 0 :=
  le_antisymm ((trapezoid_le_right hh le_rfl).trans_eq (by simp)) (trapezoid_nonneg ..)

private lemma trapezoid_eq_one {x X h t : ℝ} (hh : 0 < h) (h1 : x + h ≤ t) (h2 : t ≤ X - h) :
    trapezoid x X h t = 1 := by
  have e1 : 1 ≤ (t - x) / h := by rw [le_div_iff₀ hh]; linarith
  have e2 : 1 ≤ (X - t) / h := by rw [le_div_iff₀ hh]; linarith
  rw [trapezoid, min_eq_left (le_min e1 e2), max_eq_right zero_le_one]

private lemma abs_trapezoid_sub_le {h : ℝ} (hh : 0 < h) (x X s t : ℝ) :
    |trapezoid x X h s - trapezoid x X h t| ≤ |s - t| / h := by
  have e1 : |(s - x) / h - (t - x) / h| = |s - t| / h := by
    rw [div_sub_div_same, sub_sub_sub_cancel_right, abs_div, abs_of_pos hh]
  have e2 : |(X - s) / h - (X - t) / h| = |s - t| / h := by
    rw [div_sub_div_same, sub_sub_sub_cancel_left, abs_div, abs_of_pos hh, abs_sub_comm]
  unfold trapezoid
  have h0 : |(0 : ℝ) - 0| ≤ |s - t| / h := by
    rw [sub_self, abs_zero]; positivity
  have h1 : |(1 : ℝ) - 1| ≤ |s - t| / h := by
    rw [sub_self, abs_zero]; positivity
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le h0 ?_)
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le h1 ?_)
  exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le e1.le e2.le)

private lemma continuous_graphPt {φ : ℝ → ℝ} (hφ : Continuous φ) : Continuous (graphPt φ) := by
  unfold graphPt; fun_prop

private lemma continuous_graphDeriv {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) :
    Continuous (graphDeriv φ) := by
  have := hφ.continuous_deriv le_rfl
  unfold graphDeriv; fun_prop

private lemma hasDerivAt_graphPt {φ : ℝ → ℝ} {t : ℝ} (hφ : DifferentiableAt ℝ φ t) :
    HasDerivAt (graphPt φ) (graphDeriv φ t) t := by
  have h1 := (hasDerivAt_id t).ofReal_comp.add (hφ.hasDerivAt.ofReal_comp.mul_const I)
  rw [ofReal_one] at h1
  exact h1

private lemma norm_graphDeriv_le {φ : ℝ → ℝ} (hd : ∀ t, |deriv φ t| ≤ 1 / 2) (t : ℝ) :
    ‖graphDeriv φ t‖ ≤ 3 / 2 := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_one, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs]
  linarith [hd t]

private lemma graphPt_sub_re (φ ψ : ℝ → ℝ) (s t : ℝ) : (graphPt φ s - graphPt ψ t).re = s - t := by
  simp [graphPt]

private lemma graphPt_sub_im (φ ψ : ℝ → ℝ) (s t : ℝ) :
    (graphPt φ s - graphPt ψ t).im = φ s - ψ t := by
  simp [graphPt]

private lemma abs_sub_le_norm_graphPt_sub (φ : ℝ → ℝ) (s t : ℝ) {ψ : ℝ → ℝ} :
    |s - t| ≤ ‖graphPt φ s - graphPt ψ t‖ := by
  simpa only [graphPt_sub_re] using abs_re_le_norm (graphPt φ s - graphPt ψ t)

private lemma graphPt_sub_graphPt_ne {φ ψ : ℝ → ℝ} {s t : ℝ} (h : s ≠ t) :
    graphPt φ s - graphPt ψ t ≠ 0 := fun e ↦
  h (sub_eq_zero.1 (by rw [← graphPt_sub_re φ ψ s t, e, zero_re]))

private lemma norm_graphPt_sub_le {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hd : ∀ t, |deriv φ t| ≤ 1 / 2) (s t : ℝ) :
    ‖graphPt φ s - graphPt φ t‖ ≤ 3 / 2 * |s - t| := by
  have hdiff := hφ.differentiable one_ne_zero
  exact convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u _ ↦ (hasDerivAt_graphPt (hdiff u)).hasDerivWithinAt)
    (fun u _ ↦ norm_graphDeriv_le hd u) (mem_univ t) (mem_univ s)

/-- An arc of a graph is compact. -/
theorem isCompact_graphArc (hφ : Continuous φ) (x X : ℝ) : IsCompact (graphArc φ x X) := by
  refine isCompact_Icc.image ?_
  unfold graphPt
  fun_prop

/-- The Cauchy integral is analytic off the arc. -/
theorem differentiableOn_graphCauchy (hφ : ContDiff ℝ 1 φ) (hx : x < X) :
    DifferentiableOn ℂ (graphCauchy φ x X h) (graphArc φ x X)ᶜ := by
  intro ζ₀ hζ₀
  refine DifferentiableAt.differentiableWithinAt ?_
  have hK := isCompact_graphArc hφ.continuous x X
  obtain ⟨d, hd, hball⟩ := Metric.isOpen_iff.1 hK.isClosed.isOpen_compl ζ₀ hζ₀
  set g : ℝ → ℂ := fun t ↦ (trapezoid x X h t : ℂ) * graphDeriv φ t
  have hgc : Continuous g :=
    (continuous_ofReal.comp (continuous_trapezoid x X h)).mul (continuous_graphDeriv hφ)
  have hzc := continuous_graphPt hφ.continuous
  have hsub : ∀ t ∈ Ι x X, ∀ ζ ∈ ball ζ₀ (d / 2), d / 2 ≤ ‖graphPt φ t - ζ‖ := by
    intro t ht ζ hζ
    rw [uIoc_of_le hx.le] at ht
    have h1 : d ≤ dist (graphPt φ t) ζ₀ := by
      by_contra hcon
      exact hball (mem_ball.2 (not_le.1 hcon)) ⟨t, Ioc_subset_Icc_self ht, rfl⟩
    have h2 := dist_triangle (graphPt φ t) ζ ζ₀
    rw [mem_ball] at hζ
    rw [← dist_eq_norm]
    linarith
  have hne : ∀ t ∈ Ι x X, ∀ ζ ∈ ball ζ₀ (d / 2), graphPt φ t - ζ ≠ 0 := fun t ht ζ hζ ↦
    norm_pos_iff.1 ((half_pos hd).trans_le (hsub t ht ζ hζ))
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (𝕜 := ℂ) (μ := volume) (a := x) (b := X) (x₀ := ζ₀) (s := ball ζ₀ (d / 2))
    (F := fun ζ t ↦ g t / (graphPt φ t - ζ)) (F' := fun ζ t ↦ g t / (graphPt φ t - ζ) ^ 2)
    (bound := fun t ↦ ‖g t‖ / (d / 2) ^ 2) (ball_mem_nhds _ (half_pos hd))
    (Eventually.of_forall fun ζ ↦ (hgc.measurable.div
      (hzc.measurable.sub_const ζ)).aestronglyMeasurable)
    (by
      refine ContinuousOn.intervalIntegrable ?_
      refine hgc.continuousOn.div (hzc.sub continuous_const).continuousOn fun t ht he ↦ ?_
      rw [uIcc_of_le hx.le] at ht
      exact hζ₀ ⟨t, ht, sub_eq_zero.1 he⟩)
    (hgc.measurable.div ((hzc.measurable.sub_const ζ₀).pow_const 2)).aestronglyMeasurable
    (ae_of_all _ fun t ht ζ hζ ↦ by
      rw [norm_div, norm_pow]
      gcongr
      exact hsub t ht ζ hζ)
    ((hgc.norm.div_const _).intervalIntegrable _ _)
    (ae_of_all _ fun t ht ζ hζ ↦ by
      have h1 := ((hasDerivAt_id ζ).const_sub (graphPt φ t)).inv (hne t ht ζ hζ)
      simp only [id_eq, neg_neg, one_div] at h1
      have h2 := h1.const_mul (g t)
      simpa [div_eq_mul_inv] using h2)
  exact (key.2.differentiableAt.const_mul _)

/-- The Cauchy integral vanishes at infinity. -/
theorem tendsto_graphCauchy_cocompact (hφ : ContDiff ℝ 1 φ) (hx : x < X) :
    Tendsto (graphCauchy φ x X h) (cocompact ℂ) (𝓝 0) := by
  obtain ⟨R, hR⟩ := (isCompact_graphArc hφ.continuous x X).isBounded.exists_norm_le
  set g : ℝ → ℂ := fun t ↦ (trapezoid x X h t : ℂ) * graphDeriv φ t
  have hgc : Continuous g :=
    (continuous_ofReal.comp (continuous_trapezoid x X h)).mul (continuous_graphDeriv hφ)
  have hlim : Tendsto (fun ζ : ℂ ↦ ‖(2 * π * I)⁻¹‖ * ((∫ t in x..X, ‖g t‖) * (‖ζ‖ - R)⁻¹))
      (cocompact ℂ) (𝓝 0) := by
    have h1 : Tendsto (fun ζ : ℂ ↦ ‖ζ‖ - R) (cocompact ℂ) atTop := by
      simpa only [sub_eq_add_neg] using
        tendsto_atTop_add_const_right _ (-R) (tendsto_norm_cocompact_atTop (E := ℂ))
    simpa using (h1.inv_tendsto_atTop.const_mul (∫ t in x..X, ‖g t‖)).const_mul
      ‖(2 * π * I)⁻¹‖
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [(tendsto_norm_cocompact_atTop (E := ℂ)).eventually_gt_atTop R] with ζ hζ
  rw [graphCauchy, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [← intervalIntegral.integral_mul_const]
  refine intervalIntegral.norm_integral_le_of_norm_le hx.le (ae_of_all _ fun t ht ↦ ?_)
    ((hgc.norm.mul continuous_const).intervalIntegrable _ _)
  rw [norm_div, div_eq_mul_inv]
  have h1 := norm_sub_norm_le ζ (graphPt φ t)
  rw [norm_sub_rev] at h1
  have h2 := hR _ ⟨t, Ioc_subset_Icc_self ht, rfl⟩
  have h3 : 0 < ‖ζ‖ - R := by linarith
  exact mul_le_mul_of_nonneg_left (inv_anti₀ h3 (by linarith)) (norm_nonneg _)

/-! ### The logarithm as a primitive -/

/-- `log (σ (z - ζ))` is a primitive of `z' / (z - ζ)` where `σ (z - ζ)` avoids the cut. -/
private lemma integral_graphDeriv_div {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) {σ ζ : ℂ} {a c : ℝ}
    (hs : ∀ t ∈ uIcc a c, σ * (graphPt φ t - ζ) ∈ slitPlane) :
    ∫ t in a..c, graphDeriv φ t / (graphPt φ t - ζ) =
      log (σ * (graphPt φ c - ζ)) - log (σ * (graphPt φ a - ζ)) := by
  have hne : ∀ t ∈ uIcc a c, σ ≠ 0 ∧ graphPt φ t - ζ ≠ 0 := fun t ht ↦
    mul_ne_zero_iff.1 (slitPlane_ne_zero (hs t ht))
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t ↦ log (σ * (graphPt φ t - ζ))) (fun t ht ↦ ?_) ?_
  · have h1 := ((hasDerivAt_graphPt (hφ.differentiable one_ne_zero t)).sub_const ζ).const_mul σ
    have h2 := h1.clog_real (hs t ht)
    rwa [mul_div_mul_left _ _ (hne t ht).1] at h2
  · exact ((continuous_graphDeriv hφ).continuousOn.div
      ((continuous_graphPt hφ.continuous).sub continuous_const).continuousOn
      fun t ht ↦ (hne t ht).2).intervalIntegrable

private lemma norm_log_mul_sub_log_mul_le {σ u v : ℂ} (hσ : ‖σ‖ = 1) :
    ‖log (σ * u) - log (σ * v)‖ ≤ |Real.log ‖u‖| + |Real.log ‖v‖| + 2 * π := by
  refine (norm_le_abs_re_add_abs_im _).trans ?_
  rw [sub_re, sub_im, log_re, log_re, log_im, log_im, norm_mul, norm_mul, hσ, one_mul, one_mul]
  have h1 := abs_sub (Real.log ‖u‖) (Real.log ‖v‖)
  have h2 := abs_sub (arg (σ * u)) (arg (σ * v))
  linarith [abs_arg_le_pi (σ * u), abs_arg_le_pi (σ * v)]

/-- The formula for `Λ(ζ)` above the graph (`σ = i`) and below it (`σ = -i`). -/
private lemma integral_graphDeriv_div_of_side {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) {σ ζ : ℂ}
    {x X : ℝ} (hx : x ≤ X)
    (hs : (σ = I ∧ (ζ.re ∈ Icc x X → φ ζ.re < ζ.im)) ∨
      (σ = -I ∧ (ζ.re ∈ Icc x X → ζ.im < φ ζ.re))) :
    ∫ t in x..X, graphDeriv φ t / (graphPt φ t - ζ) =
      log (σ * (graphPt φ X - ζ)) - log (σ * (graphPt φ x - ζ)) := by
  refine integral_graphDeriv_div hφ fun t ht ↦ ?_
  rw [uIcc_of_le hx] at ht
  rw [mem_slitPlane_iff]
  by_cases h : t = ζ.re
  · subst h
    refine Or.inl ?_
    rcases hs with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ <;> simp [graphPt] <;> linarith [h1 ht]
  · refine Or.inr ?_
    rcases hs with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [graphPt, sub_eq_zero, h, Ne.symm h]

private lemma norm_integral_graphDeriv_div_le {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) {ζ : ℂ}
    {x X : ℝ} (hx : x ≤ X) (hζ : ζ ∉ graphArc φ x X) :
    ‖∫ t in x..X, graphDeriv φ t / (graphPt φ t - ζ)‖ ≤
      |Real.log ‖graphPt φ X - ζ‖| + |Real.log ‖graphPt φ x - ζ‖| + 2 * π := by
  have hne : ζ.re ∈ Icc x X → ζ.im ≠ φ ζ.re := fun h e ↦
    hζ ⟨ζ.re, h, by apply Complex.ext <;> simp [graphPt, e]⟩
  obtain ⟨σ, hσ, hs⟩ : ∃ σ : ℂ, ‖σ‖ = 1 ∧
      ((σ = I ∧ (ζ.re ∈ Icc x X → φ ζ.re < ζ.im)) ∨
        (σ = -I ∧ (ζ.re ∈ Icc x X → ζ.im < φ ζ.re))) := by
    by_cases h : φ ζ.re < ζ.im
    · exact ⟨I, norm_I, Or.inl ⟨rfl, fun _ ↦ h⟩⟩
    · exact ⟨-I, by simp, Or.inr ⟨rfl, fun hm ↦ lt_of_le_of_ne (not_lt.1 h) (hne hm)⟩⟩
  rw [integral_graphDeriv_div_of_side hφ hx hs]
  exact norm_log_mul_sub_log_mul_le hσ

/-! ### The limit at a point of the arc -/

private lemma norm_sub_trapezoid_kernel_le {φ : ℝ → ℝ} {h : ℝ}
    (hd : ∀ t, |deriv φ t| ≤ 1 / 2) (hh : 0 < h) (x X t₀ t : ℝ) :
    ‖((trapezoid x X h t - trapezoid x X h t₀ : ℝ) : ℂ) * graphDeriv φ t /
      (graphPt φ t - graphPt φ t₀)‖ ≤ 3 / 2 / h := by
  rw [norm_div, norm_mul, norm_real, Real.norm_eq_abs]
  refine div_le_of_le_mul₀ (norm_nonneg _) (by positivity) ?_
  refine (mul_le_mul ((abs_trapezoid_sub_le hh x X t t₀).trans
    (div_le_div_of_nonneg_right (abs_sub_le_norm_graphPt_sub φ t t₀ (ψ := φ)) hh.le))
    (norm_graphDeriv_le hd t) (norm_nonneg _) (by positivity)).trans_eq ?_
  ring

private lemma measurable_kernel {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) {f : ℝ → ℝ} (hf : Continuous f)
    (ζ : ℂ) : Measurable fun t ↦ (f t : ℂ) * graphDeriv φ t / (graphPt φ t - ζ) :=
  ((continuous_ofReal.comp hf).mul (continuous_graphDeriv hφ)).measurable.div
    ((continuous_graphPt hφ.continuous).measurable.sub_const ζ)

private lemma intervalIntegrable_sub_trapezoid_kernel {φ : ℝ → ℝ} {h : ℝ} (hφ : ContDiff ℝ 1 φ)
    (hd : ∀ t, |deriv φ t| ≤ 1 / 2) (hh : 0 < h) (x X t₀ a c : ℝ) :
    IntervalIntegrable (fun t ↦ ((trapezoid x X h t - trapezoid x X h t₀ : ℝ) : ℂ) *
      graphDeriv φ t / (graphPt φ t - graphPt φ t₀)) volume a c :=
  (intervalIntegrable_const (c := 3 / 2 / h)).mono_fun'
    (measurable_kernel hφ ((continuous_trapezoid x X h).sub continuous_const)
      _).aestronglyMeasurable
    (ae_of_all _ fun t ↦ norm_sub_trapezoid_kernel_le hd hh x X t₀ t)

/-- The regular part of the Cauchy integral is continuous up to the arc (dominated convergence). -/
private lemma tendsto_integral_sub_trapezoid {φ : ℝ → ℝ} {x X h t₀ : ℝ} (hφ : ContDiff ℝ 1 φ)
    (hd : ∀ t, |deriv φ t| ≤ 1 / 2) (hh : 0 < h) (hx : x ≤ X) (ht₀ : t₀ ∈ Icc x X) :
    Tendsto (fun ζ : ℂ ↦ ∫ t in x..X,
        ((trapezoid x X h t - trapezoid x X h (max x (min ζ.re X)) : ℝ) : ℂ) *
          graphDeriv φ t / (graphPt φ t - ζ))
      (𝓝[(graphArc φ x X)ᶜ] (graphPt φ t₀))
      (𝓝 (∫ t in x..X, ((trapezoid x X h t - trapezoid x X h t₀ : ℝ) : ℂ) *
          graphDeriv φ t / (graphPt φ t - graphPt φ t₀))) := by
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ ↦ 3 / 2 / h) (Eventually.of_forall fun ζ ↦ (measurable_kernel hφ
      ((continuous_trapezoid x X h).sub continuous_const) ζ).aestronglyMeasurable)
    ?_ intervalIntegrable_const ?_
  · refine Eventually.of_forall fun ζ ↦ ae_of_all _ fun t ht ↦ ?_
    rw [uIoc_of_le hx] at ht
    have h1 : |t - max x (min ζ.re X)| ≤ ‖graphPt φ t - ζ‖ := by
      have e : max x (min t X) = t := by rw [min_eq_left ht.2, max_eq_right ht.1.le]
      have h2 : |max x (min t X) - max x (min ζ.re X)| ≤ |t - ζ.re| := by
        refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) ?_)
        exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le le_rfl (by simp))
      rw [e] at h2
      refine h2.trans (le_of_eq_of_le ?_ (abs_re_le_norm _))
      simp [graphPt]
    rw [norm_div, norm_mul, norm_real, Real.norm_eq_abs]
    refine div_le_of_le_mul₀ (norm_nonneg _) (by positivity) ?_
    refine (mul_le_mul ((abs_trapezoid_sub_le hh x X t _).trans
      (div_le_div_of_nonneg_right h1 hh.le)) (norm_graphDeriv_le hd t) (norm_nonneg _)
      (by positivity)).trans_eq ?_
    ring
  · filter_upwards [volume.ae_ne t₀] with t ht _
    have hc : Continuous fun ζ : ℂ ↦ trapezoid x X h (max x (min ζ.re X)) :=
      (continuous_trapezoid x X h).comp (by fun_prop)
    have hv : max x (min (graphPt φ t₀).re X) = t₀ := by
      have : (graphPt φ t₀).re = t₀ := by simp [graphPt]
      rw [this, min_eq_left ht₀.2, max_eq_right ht₀.1]
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    have hne : graphPt φ t - graphPt φ t₀ ≠ 0 := graphPt_sub_graphPt_ne ht
    have hcc : Continuous fun ζ : ℂ ↦
        ((trapezoid x X h t - trapezoid x X h (max x (min ζ.re X)) : ℝ) : ℂ) :=
      continuous_ofReal.comp (continuous_const.sub hc)
    have h1 := hcc.tendsto (graphPt φ t₀)
    simp only [hv] at h1
    exact (h1.mul_const _).div (tendsto_const_nhds.sub tendsto_id) hne

/-- The decomposition `∫ f z'/(z - ζ) = ∫ (f - f(ξ)) z'/(z - ζ) + f(ξ) Λ(ζ)`. -/
private lemma integral_trapezoid_split {φ : ℝ → ℝ} {x X h : ℝ} (hφ : ContDiff ℝ 1 φ) (hx : x ≤ X)
    {ζ : ℂ} (hζ : ζ ∉ graphArc φ x X) (ξ : ℝ) :
    ∫ t in x..X, (trapezoid x X h t : ℂ) * graphDeriv φ t / (graphPt φ t - ζ) =
      (∫ t in x..X, ((trapezoid x X h t - trapezoid x X h ξ : ℝ) : ℂ) *
          graphDeriv φ t / (graphPt φ t - ζ)) +
        (trapezoid x X h ξ : ℂ) * ∫ t in x..X, graphDeriv φ t / (graphPt φ t - ζ) := by
  have hne : ∀ t ∈ uIcc x X, graphPt φ t - ζ ≠ 0 := fun t ht he ↦ by
    rw [uIcc_of_le hx] at ht
    exact hζ ⟨t, ht, sub_eq_zero.1 he⟩
  have hz : ContinuousOn (fun t ↦ graphPt φ t - ζ) (uIcc x X) :=
    ((continuous_graphPt hφ.continuous).sub continuous_const).continuousOn
  have hi : IntervalIntegrable (fun t ↦ ((trapezoid x X h t - trapezoid x X h ξ : ℝ) : ℂ) *
      graphDeriv φ t / (graphPt φ t - ζ)) volume x X :=
    (((continuous_ofReal.comp ((continuous_trapezoid x X h).sub continuous_const)).mul
      (continuous_graphDeriv hφ)).continuousOn.div hz hne).intervalIntegrable
  have hj : IntervalIntegrable (fun t ↦ graphDeriv φ t / (graphPt φ t - ζ)) volume x X :=
    ((continuous_graphDeriv hφ).continuousOn.div hz hne).intervalIntegrable
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hi (hj.const_mul _)]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  push_cast
  ring

private lemma tendsto_norm_mul_abs_log {φ : ℝ → ℝ} (t₀ e : ℝ) :
    Tendsto (fun ζ ↦ ‖graphPt φ t₀ - ζ‖ * |Real.log ‖graphPt φ e - ζ‖|)
      (𝓝 (graphPt φ t₀)) (𝓝 0) := by
  have h0 : Tendsto (fun ζ ↦ ‖graphPt φ t₀ - ζ‖) (𝓝 (graphPt φ t₀)) (𝓝 0) := by
    have := (show Continuous fun ζ ↦ ‖graphPt φ t₀ - ζ‖ by fun_prop).tendsto (graphPt φ t₀)
    simpa using this
  by_cases he : e = t₀
  · subst he
    have h1 := (Real.continuous_mul_log.tendsto 0).comp h0
    simp only [zero_mul] at h1
    have h2 := h1.abs
    rw [abs_zero] at h2
    refine h2.congr fun ζ ↦ ?_
    rw [Function.comp_apply, abs_mul, abs_norm]
  · have h1 : ContinuousAt (fun ζ ↦ |Real.log ‖graphPt φ e - ζ‖|) (graphPt φ t₀) := by
      refine (ContinuousAt.log (by fun_prop) ?_).abs
      exact norm_ne_zero_iff.2 (graphPt_sub_graphPt_ne he)
    simpa using h0.mul h1.tendsto

/-- The limit of the Cauchy integral at an end point of the arc. -/
private lemma tendsto_graphCauchy_end {φ : ℝ → ℝ} {x X h t₀ : ℝ} (hφ : ContDiff ℝ 1 φ)
    (hd : ∀ t, |deriv φ t| ≤ 1 / 2) (hh : 0 < h) (hx : x < X) (ht₀ : t₀ = x ∨ t₀ = X) :
    Tendsto (graphCauchy φ x X h) (𝓝[(graphArc φ x X)ᶜ] (graphPt φ t₀))
      (𝓝 (graphCauchy φ x X h (graphPt φ t₀))) := by
  have hmem : t₀ ∈ Icc x X := by
    rcases ht₀ with rfl | rfl
    exacts [left_mem_Icc.2 hx.le, right_mem_Icc.2 hx.le]
  have hf0 : trapezoid x X h t₀ = 0 := by
    rcases ht₀ with rfl | rfl
    exacts [trapezoid_left hh _ _, trapezoid_right hh _ _]
  set ξ : ℂ → ℝ := fun ζ ↦ max x (min ζ.re X)
  have h2 : Tendsto (fun ζ ↦ (trapezoid x X h (ξ ζ) : ℂ) *
      ∫ t in x..X, graphDeriv φ t / (graphPt φ t - ζ))
      (𝓝[(graphArc φ x X)ᶜ] (graphPt φ t₀)) (𝓝 0) := by
    have h0 := (show Continuous fun ζ ↦ ‖graphPt φ t₀ - ζ‖ * (2 * π) by fun_prop).tendsto
      (graphPt φ t₀)
    have hlim := ((((tendsto_norm_mul_abs_log (φ := φ) t₀ X).add
      (tendsto_norm_mul_abs_log t₀ x)).add h0).div_const h).mono_left
      (nhdsWithin_le_nhds (s := (graphArc φ x X)ᶜ))
    simp only [sub_self, norm_zero, zero_mul, add_zero, zero_div] at hlim
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with ζ hζ
    have hfξ : trapezoid x X h (ξ ζ) ≤ ‖graphPt φ t₀ - ζ‖ / h := by
      have h3 := abs_trapezoid_sub_le hh x X (ξ ζ) t₀
      rw [hf0, sub_zero, abs_of_nonneg (trapezoid_nonneg ..)] at h3
      refine h3.trans (div_le_div_of_nonneg_right ?_ hh.le)
      have e : max x (min t₀ X) = t₀ := by rw [min_eq_left hmem.2, max_eq_right hmem.1]
      have h4 : |max x (min ζ.re X) - max x (min t₀ X)| ≤ |ζ.re - t₀| := by
        refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) ?_)
        exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le le_rfl (by simp))
      rw [e] at h4
      refine h4.trans (le_of_eq_of_le ?_ (abs_re_le_norm _))
      simp [graphPt, abs_sub_comm]
    rw [norm_mul, norm_real, Real.norm_of_nonneg (trapezoid_nonneg ..)]
    refine (mul_le_mul hfξ (norm_integral_graphDeriv_div_le hφ hx.le hζ) (norm_nonneg _)
      (by positivity)).trans_eq ?_
    ring
  have h1 := tendsto_integral_sub_trapezoid hφ hd hh hx.le hmem
  have h3 := h1.add h2
  simp only [hf0, sub_zero, add_zero] at h3
  refine Tendsto.const_mul _ (h3.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with ζ hζ
  exact (integral_trapezoid_split hφ hx.le hζ (ξ ζ)).symm

end SepSing
