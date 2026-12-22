/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import SeparationOfSingularities.GraphFunctions.Kernels
import all SeparationOfSingularities.GraphFunctions.Basic
import all SeparationOfSingularities.GraphFunctions.Kernels

/-!
# The test functions of a pair of graphs (Sections 2.4 and 2.5)

For a real function `φ`, `graphCauchy φ x X h` is the Cauchy integral
`(1/2πi) ∫_x^X f(t) (1 + iφ'(t)) / (t + iφ(t) - ζ) dt`, where `f` is the trapezoid that is `1` on
`[x + h, X - h]`, `0` outside `[x, X]` and linear in between. In the notation of the paper,
`φ₁^x = graphCauchy φ₁ x X h` and `φ₂^x = -graphCauchy φ₂ x X h`.

The functions `φ_j` are defined on the whole line here: a function of class `C^{1+ε}` on `[0, b]`
extends to the line (`exists_isHolderC1_eqOn`), and the arcs only use the values on `[0, b]`.
-/

@[expose] public noncomputable section

open Complex Set MeasureTheory Metric Filter Topology
open scoped Interval Real

namespace SepSing

variable {φ φ₁ φ₂ : ℝ → ℝ} {x X h ε H : ℝ}

/-! ### The Sokhotski--Plemelj formulas and the maximum principle -/

/-- The truncated integrals of a function integrable on `[x, X]` tend to its integral. -/
private lemma tendsto_setIntegral_truncated {x X t₀ : ℝ} (hx : x ≤ X) {g : ℝ → ℂ}
    (hg : IntegrableOn g (Icc x X)) :
    Tendsto (fun δ ↦ ∫ t in Icc x X ∩ {t | δ < |t - t₀|}, g t) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ t in x..X, g t)) := by
  have hm : ∀ δ : ℝ, MeasurableSet {t : ℝ | δ < |t - t₀|} := fun δ ↦
    (isOpen_lt continuous_const (by fun_prop)).measurableSet
  rw [intervalIntegral.integral_of_le hx, ← integral_Icc_eq_integral_Ioc]
  simp only [← setIntegral_indicator (hm _)]
  refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖g t‖)
    (Eventually.of_forall fun δ ↦ hg.aestronglyMeasurable.indicator (hm δ))
    (Eventually.of_forall fun δ ↦ ae_of_all _ fun t ↦ norm_indicator_le_norm_self _ _)
    hg.norm ?_
  filter_upwards [ae_restrict_of_ae (volume.ae_ne t₀)] with t ht
  refine tendsto_const_nhds.congr' ?_
  have h0 : 0 < |t - t₀| := abs_pos.2 (sub_ne_zero.2 ht)
  filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds h0)] with δ hδ
  exact (indicator_of_mem (s := {t : ℝ | δ < |t - t₀|}) hδ g).symm

private lemma log_I_mul {u : ℂ} (hu : 0 < u.re) : log (I * u) = log u + (π / 2 : ℝ) * I := by
  have h1 := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl hu))
  have hu0 : u ≠ 0 := fun e ↦ by simp [e] at hu
  rw [log_mul I_ne_zero hu0, log_I, add_comm]
  · push_cast; ring
  · rw [arg_I]
    exact ⟨by linarith [Real.pi_pos], by linarith⟩

private lemma log_neg_I_mul {u : ℂ} (hu : 0 < u.re) :
    log (-I * u) = log u - (π / 2 : ℝ) * I := by
  have h1 := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl hu))
  have hu0 : u ≠ 0 := fun e ↦ by simp [e] at hu
  rw [log_mul (neg_ne_zero.2 I_ne_zero) hu0, log_neg_I, add_comm]
  · push_cast; ring
  · rw [arg_neg_I]
    exact ⟨by linarith, by linarith [Real.pi_pos]⟩

/-- `log (-w (t₀ - δ)) - log (w (t₀ + δ)) → 0`, where `w = z - z (t₀)`. -/
private lemma tendsto_log_sub_log {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (t₀ : ℝ) :
    Tendsto (fun δ : ℝ ↦ log (-1 * (graphPt φ (t₀ - δ) - graphPt φ t₀)) -
      log (1 * (graphPt φ (t₀ + δ) - graphPt φ t₀))) (𝓝[>] 0) (𝓝 0) := by
  have hz := hasDerivAt_graphPt (hφ.differentiable one_ne_zero t₀)
  have hslit : graphDeriv φ t₀ ∈ slitPlane :=
    mem_slitPlane_iff.2 (Or.inl (by simp [graphDeriv]))
  have hR : Tendsto (fun δ : ℝ ↦ (δ : ℂ)⁻¹ * (graphPt φ (t₀ + δ) - graphPt φ t₀))
      (𝓝[>] 0) (𝓝 (graphDeriv φ t₀)) := by
    refine (hz.tendsto_slope_zero_right).congr fun δ ↦ ?_
    rw [real_smul, ofReal_inv]
  have hL : Tendsto (fun δ : ℝ ↦ (δ : ℂ)⁻¹ * (-1 * (graphPt φ (t₀ - δ) - graphPt φ t₀)))
      (𝓝[>] 0) (𝓝 (graphDeriv φ t₀)) := by
    have h1 := hz.tendsto_slope_zero_left.comp
      (show Tendsto (Neg.neg : ℝ → ℝ) (𝓝[>] 0) (𝓝[<] 0) by
        simpa using tendsto_neg_nhdsGT (a := (0 : ℝ)))
    refine h1.congr fun δ ↦ ?_
    rw [Function.comp_apply, real_smul, ← sub_eq_add_neg, inv_neg, ofReal_neg, ofReal_inv]
    ring
  have h := (hL.clog hslit).sub (hR.clog hslit)
  rw [sub_self] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
  have hδ' : 0 < δ⁻¹ := inv_pos.2 hδ
  have h1 : graphPt φ (t₀ + δ) - graphPt φ t₀ ≠ 0 := graphPt_sub_graphPt_ne (by linarith)
  have h2 : -1 * (graphPt φ (t₀ - δ) - graphPt φ t₀) ≠ 0 :=
    mul_ne_zero (by norm_num) (graphPt_sub_graphPt_ne (by linarith))
  rw [← ofReal_inv, log_ofReal_mul hδ' h2, log_ofReal_mul hδ' h1, one_mul]
  ring

/-- The principal value `PV = log (w X) - log (-w x)`, where `w = z - z (t₀)`. -/
private lemma tendsto_setIntegral_graphDeriv_div {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    {x X t₀ : ℝ} (ht₀ : t₀ ∈ Ioo x X) :
    Tendsto (fun δ ↦ ∫ t in Icc x X ∩ {t | δ < |t - t₀|},
        graphDeriv φ t / (graphPt φ t - graphPt φ t₀)) (𝓝[>] (0 : ℝ))
      (𝓝 (log (1 * (graphPt φ X - graphPt φ t₀)) -
        log (-1 * (graphPt φ x - graphPt φ t₀)))) := by
  have h := (tendsto_log_sub_log hφ t₀).add_const
    (log (1 * (graphPt φ X - graphPt φ t₀)) - log (-1 * (graphPt φ x - graphPt φ t₀)))
  rw [zero_add] at h
  refine h.congr' ?_
  have hm : 0 < min (t₀ - x) (X - t₀) := lt_min (sub_pos.2 ht₀.1) (sub_pos.2 ht₀.2)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_lt_nhds hm)]
    with δ (hδ : 0 < δ) hδm
  obtain ⟨h1, h2⟩ := lt_min_iff.1 hδm
  set g : ℝ → ℂ := fun t ↦ graphDeriv φ t / (graphPt φ t - graphPt φ t₀)
  have hset : Icc x X ∩ {t | δ < |t - t₀|} = Ico x (t₀ - δ) ∪ Ioc (t₀ + δ) X := by
    ext t
    simp only [mem_inter_iff, mem_Icc, mem_ofPred_eq, mem_union, mem_Ico, mem_Ioc, lt_abs]
    constructor
    · rintro ⟨⟨a, b⟩, c | c⟩
      · exact Or.inr ⟨by linarith, b⟩
      · exact Or.inl ⟨a, by linarith⟩
    · rintro (⟨a, b⟩ | ⟨a, b⟩)
      · exact ⟨⟨a, by linarith⟩, Or.inr (by linarith)⟩
      · exact ⟨⟨by linarith, b⟩, Or.inl (by linarith)⟩
  have hgi : IntegrableOn g (Icc x X ∩ {t | δ < |t - t₀|}) := by
    refine integrableOn_truncated ((continuous_graphDeriv hφ).continuousOn.div
      ((continuous_graphPt hφ.continuous).sub continuous_const).continuousOn fun t ht ↦ ?_)
    refine graphPt_sub_graphPt_ne fun e ↦ ?_
    have h3 : δ ≤ |t - t₀| := ht.2
    rw [e, sub_self, abs_zero] at h3
    linarith
  have hdisj : Disjoint (Ico x (t₀ - δ)) (Ioc (t₀ + δ) X) :=
    disjoint_left.2 fun t a b ↦ by linarith [a.2, b.1]
  have hR : ∫ t in Ioc (t₀ + δ) X, g t = log (1 * (graphPt φ X - graphPt φ t₀)) -
      log (1 * (graphPt φ (t₀ + δ) - graphPt φ t₀)) := by
    rw [← intervalIntegral.integral_of_le (by linarith)]
    refine integral_graphDeriv_div hφ fun t ht ↦ mem_slitPlane_iff.2 (Or.inl ?_)
    rw [uIcc_of_le (by linarith)] at ht
    rw [one_mul, graphPt_sub_re]
    linarith [ht.1]
  have hL : ∫ t in Ico x (t₀ - δ), g t = log (-1 * (graphPt φ (t₀ - δ) - graphPt φ t₀)) -
      log (-1 * (graphPt φ x - graphPt φ t₀)) := by
    rw [integral_Ico_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith)]
    refine integral_graphDeriv_div hφ fun t ht ↦ mem_slitPlane_iff.2 (Or.inl ?_)
    rw [uIcc_of_le (by linarith)] at ht
    rw [neg_one_mul, neg_re, graphPt_sub_re]
    linarith [ht.2]
  rw [hset, setIntegral_union hdisj measurableSet_Ioc (hgi.mono_set (hset ▸ subset_union_left))
    (hgi.mono_set (hset ▸ subset_union_right)), hL, hR]
  ring

/-- The limit of `2πi` times the Cauchy integral, plus `w`, from one side of the arc. -/
private lemma eventually_norm_le_of_side {φ : ℝ → ℝ} {x X h t₀ : ℝ} (hφ : ContDiff ℝ 1 φ)
    (hd : ∀ t, |deriv φ t| ≤ 1 / 2) (hh : 0 < h) (ht₀ : t₀ ∈ Ioo x X) {w : ℂ → ℂ}
    (hw : ContinuousAt w (graphPt φ t₀)) {C η : ℝ} (hη : 0 < η) {σ : ℂ} {s : Set ℂ}
    (hs : ∀ ζ ∈ s, (σ = I ∧ (ζ.re ∈ Icc x X → φ ζ.re < ζ.im)) ∨
      (σ = -I ∧ (ζ.re ∈ Icc x X → ζ.im < φ ζ.re))) {J : ℂ}
    (hlog : Tendsto (fun ζ ↦ log (σ * (graphPt φ X - ζ)) - log (σ * (graphPt φ x - ζ)))
      (𝓝 (graphPt φ t₀)) (𝓝 J))
    (hJ : ‖(∫ t in x..X, ((trapezoid x X h t - trapezoid x X h t₀ : ℝ) : ℂ) *
          graphDeriv φ t / (graphPt φ t - graphPt φ t₀)) + trapezoid x X h t₀ * J +
        w (graphPt φ t₀)‖ ≤ C + π) :
    ∀ᶠ ζ in 𝓝[(graphArc φ x X)ᶜ] (graphPt φ t₀),
      ζ ∈ s → ‖2 * π * I * graphCauchy φ x X h ζ + w ζ‖ ≤ C + π + η := by
  have hx : x ≤ X := (ht₀.1.trans ht₀.2).le
  rw [← eventually_inf_principal]
  have hle : 𝓝[(graphArc φ x X)ᶜ] (graphPt φ t₀) ⊓ 𝓟 s ≤ 𝓝 (graphPt φ t₀) :=
    inf_le_left.trans nhdsWithin_le_nhds
  have h1 := (tendsto_integral_sub_trapezoid hφ hd hh hx (Ioo_subset_Icc_self ht₀)).mono_left
    (inf_le_left (b := 𝓟 s))
  have hξ : Continuous fun ζ : ℂ ↦ (trapezoid x X h (max x (min ζ.re X)) : ℂ) :=
    continuous_ofReal.comp ((continuous_trapezoid x X h).comp (by fun_prop))
  have h2 := hξ.tendsto (graphPt φ t₀)
  have hv : max x (min (graphPt φ t₀).re X) = t₀ := by
    have : (graphPt φ t₀).re = t₀ := by simp [graphPt]
    rw [this, min_eq_left ht₀.2.le, max_eq_right ht₀.1.le]
  simp only [hv] at h2
  have h3 := (h1.add ((h2.mono_left hle).mul (hlog.mono_left hle))).add
    (hw.tendsto.mono_left hle)
  filter_upwards [h3.norm.eventually_le_const (lt_of_le_of_lt hJ (lt_add_of_pos_right _ hη)),
    (mem_inf_of_left self_mem_nhdsWithin :
      (graphArc φ x X)ᶜ ∈ 𝓝[(graphArc φ x X)ᶜ] (graphPt φ t₀) ⊓ 𝓟 s),
    (mem_inf_of_right (mem_principal_self s) :
      s ∈ 𝓝[(graphArc φ x X)ᶜ] (graphPt φ t₀) ⊓ 𝓟 s)] with ζ hζ hζK hζs
  refine le_of_eq_of_le (congrArg (fun u ↦ ‖u + w ζ‖) ?_) hζ
  have e : 2 * π * I * graphCauchy φ x X h ζ =
      ∫ t in x..X, (trapezoid x X h t : ℂ) * graphDeriv φ t / (graphPt φ t - ζ) := by
    rw [graphCauchy, mul_inv_cancel_left₀ two_pi_I_ne_zero]
  rw [e, integral_trapezoid_split hφ hx hζK (max x (min ζ.re X)),
    integral_graphDeriv_div_of_side hφ hx (hs ζ hζs)]

/-- The bound for the principal value: `|J| ≤ C`. -/
private lemma norm_principalValue_le {φ : ℝ → ℝ} {x X h t₀ : ℝ} (hφ : ContDiff ℝ 1 φ)
    (hd : ∀ t, |deriv φ t| ≤ 1 / 2) (hh : 0 < h) (ht₀ : t₀ ∈ Ioo x X) {c : ℂ} {C : ℝ}
    (hC : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ‖(∫ t in Icc x X ∩ {t | δ < |t - t₀|},
      (trapezoid x X h t : ℂ) * graphDeriv φ t / (graphPt φ t - graphPt φ t₀)) + c‖ ≤ C) :
    ‖(∫ t in x..X, ((trapezoid x X h t - trapezoid x X h t₀ : ℝ) : ℂ) * graphDeriv φ t /
          (graphPt φ t - graphPt φ t₀)) +
        trapezoid x X h t₀ * (log (1 * (graphPt φ X - graphPt φ t₀)) -
          log (-1 * (graphPt φ x - graphPt φ t₀))) + c‖ ≤ C := by
  have hx : x ≤ X := (ht₀.1.trans ht₀.2).le
  set z₀ := graphPt φ t₀
  set f₀ := trapezoid x X h t₀
  have h1 := tendsto_setIntegral_truncated (t₀ := t₀) hx
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hx).1
      (intervalIntegrable_sub_trapezoid_kernel hφ hd hh x X t₀ x X))
  have h2 := (tendsto_setIntegral_graphDeriv_div hφ ht₀).const_mul (f₀ : ℂ)
  refine le_of_tendsto ((h1.add h2).add_const (c)).norm ?_
  filter_upwards [hC, self_mem_nhdsWithin] with δ hδ (hδ0 : 0 < δ)
  refine le_of_eq_of_le (congrArg (fun u ↦ ‖u + c‖) ?_) hδ
  have hne : ∀ t ∈ Icc x X ∩ {t | δ ≤ |t - t₀|}, graphPt φ t - z₀ ≠ 0 := fun t ht ↦ by
    refine graphPt_sub_graphPt_ne fun e ↦ ?_
    have h3 : δ ≤ |t - t₀| := ht.2
    rw [e, sub_self, abs_zero] at h3
    linarith
  have hz : ContinuousOn (fun t ↦ graphPt φ t - z₀) (Icc x X ∩ {t | δ ≤ |t - t₀|}) :=
    ((continuous_graphPt hφ.continuous).sub continuous_const).continuousOn
  have hi : IntegrableOn (fun t ↦ ((trapezoid x X h t - f₀ : ℝ) : ℂ) * graphDeriv φ t /
      (graphPt φ t - z₀)) (Icc x X ∩ {t | δ < |t - t₀|}) :=
    integrableOn_truncated ((((continuous_ofReal.comp ((continuous_trapezoid x X h).sub
      continuous_const)).mul (continuous_graphDeriv hφ)).continuousOn).div hz hne)
  have hj : IntegrableOn (fun t ↦ graphDeriv φ t / (graphPt φ t - z₀))
      (Icc x X ∩ {t | δ < |t - t₀|}) :=
    integrableOn_truncated ((continuous_graphDeriv hφ).continuousOn.div hz hne)
  rw [← integral_const_mul, ← integral_add hi (hj.const_mul _)]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  push_cast
  ring

/-- The Sokhotski--Plemelj estimate at an interior point of the arc. -/
private lemma eventually_norm_le_of_mem_Ioo {φ : ℝ → ℝ} {x X h t₀ : ℝ} (hφ : ContDiff ℝ 1 φ)
    (hd : ∀ t, |deriv φ t| ≤ 1 / 2) (hh : 0 < h) (ht₀ : t₀ ∈ Ioo x X) {w : ℂ → ℂ}
    (hw : ContinuousAt w (graphPt φ t₀)) {C : ℝ}
    (hC : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ‖(∫ t in Icc x X ∩ {t | δ < |t - t₀|},
      (trapezoid x X h t : ℂ) * graphDeriv φ t / (graphPt φ t - graphPt φ t₀)) +
        w (graphPt φ t₀)‖ ≤ C) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ζ in 𝓝[(graphArc φ x X)ᶜ] (graphPt φ t₀),
      ‖2 * π * I * graphCauchy φ x X h ζ + w ζ‖ ≤ C + π + η := by
  set z₀ := graphPt φ t₀ with hz₀
  set f₀ := trapezoid x X h t₀
  set M := ∫ t in x..X, ((trapezoid x X h t - f₀ : ℝ) : ℂ) * graphDeriv φ t /
    (graphPt φ t - z₀)
  set PV := log (1 * (graphPt φ X - z₀)) - log (-1 * (graphPt φ x - z₀)) with hPV
  have hT : ‖M + f₀ * PV + w z₀‖ ≤ C := norm_principalValue_le hφ hd hh ht₀ hC
  have hf : ‖(f₀ : ℂ)‖ ≤ 1 := by
    rw [norm_real, Real.norm_eq_abs]
    exact abs_trapezoid_le_one ..
  have hbound : ∀ c : ℂ, ‖c‖ = π → ‖M + f₀ * (PV + c) + w z₀‖ ≤ C + π := by
    intro c hc
    rw [show M + f₀ * (PV + c) + w z₀ = (M + f₀ * PV + w z₀) + f₀ * c by ring]
    refine (norm_add_le _ _).trans (add_le_add hT ?_)
    rw [norm_mul, hc]
    exact mul_le_of_le_one_left Real.pi_pos.le hf
  have hXre : 0 < (graphPt φ X - z₀).re := by
    rw [hz₀, graphPt_sub_re]; linarith [ht₀.2]
  have hxre : 0 < (-(graphPt φ x - z₀)).re := by
    rw [neg_re, hz₀, graphPt_sub_re]; linarith [ht₀.1]
  have hlog : ∀ σ : ℂ, σ * (graphPt φ X - z₀) ∈ slitPlane →
      σ * (graphPt φ x - z₀) ∈ slitPlane →
      Tendsto (fun ζ ↦ log (σ * (graphPt φ X - ζ)) - log (σ * (graphPt φ x - ζ))) (𝓝 z₀)
        (𝓝 (log (σ * (graphPt φ X - z₀)) - log (σ * (graphPt φ x - z₀)))) := by
    intro σ h1 h2
    exact ((continuousAt_const.mul (continuousAt_const.sub continuousAt_id)).clog h1).sub
      ((continuousAt_const.mul (continuousAt_const.sub continuousAt_id)).clog h2)
  have hslit : ∀ σ : ℂ, σ = I ∨ σ = -I →
      σ * (graphPt φ X - z₀) ∈ slitPlane ∧ σ * (graphPt φ x - z₀) ∈ slitPlane := by
    intro σ hσ
    have h1 := hXre.ne'
    have h2 : (graphPt φ x - z₀).re ≠ 0 := by
      rw [neg_re] at hxre; linarith
    constructor <;> refine mem_slitPlane_iff.2 (Or.inr ?_) <;> rcases hσ with rfl | rfl <;>
      simp only [mul_im, I_re, I_im, neg_im, zero_mul, one_mul, neg_mul, zero_add] <;>
      first
        | exact h1
        | exact h2
        | exact neg_ne_zero.2 h1
        | exact neg_ne_zero.2 h2
  have hup := eventually_norm_le_of_side hφ hd hh ht₀ hw hη (σ := I)
    (s := {ζ | ζ.re ∈ Icc x X → φ ζ.re < ζ.im}) (C := C) (fun ζ hζ ↦ Or.inl ⟨rfl, hζ⟩)
    (hlog I (hslit I (Or.inl rfl)).1 (hslit I (Or.inl rfl)).2) (by
      have e : log (I * (graphPt φ X - z₀)) - log (I * (graphPt φ x - z₀)) =
          PV + (π : ℂ) * I := by
        rw [show I * (graphPt φ x - z₀) = -I * -(graphPt φ x - z₀) by ring,
          log_I_mul hXre, log_neg_I_mul hxre, hPV, one_mul, neg_one_mul]
        push_cast; ring
      rw [← hz₀, e]
      exact hbound _ (by simp [abs_of_pos Real.pi_pos]))
  have hdn := eventually_norm_le_of_side hφ hd hh ht₀ hw hη (σ := -I)
    (s := {ζ | ζ.re ∈ Icc x X → ζ.im < φ ζ.re}) (C := C) (fun ζ hζ ↦ Or.inr ⟨rfl, hζ⟩)
    (hlog (-I) (hslit (-I) (Or.inr rfl)).1 (hslit (-I) (Or.inr rfl)).2) (by
      have e : log (-I * (graphPt φ X - z₀)) - log (-I * (graphPt φ x - z₀)) =
          PV + -((π : ℂ) * I) := by
        rw [show -I * (graphPt φ x - z₀) = I * -(graphPt φ x - z₀) by ring,
          log_neg_I_mul hXre, log_I_mul hxre, hPV, one_mul, neg_one_mul]
        push_cast; ring
      rw [← hz₀, e]
      exact hbound _ (by simp [abs_of_pos Real.pi_pos]))
  have hre : ∀ᶠ ζ : ℂ in 𝓝 z₀, ζ.re ∈ Ioo x X := by
    refine continuous_re.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds ?_)
    have : z₀.re = t₀ := by simp [z₀, graphPt]
    rwa [this]
  filter_upwards [hup, hdn, nhdsWithin_le_nhds hre, self_mem_nhdsWithin] with ζ h1 h2 h3 h4
  rcases lt_trichotomy (φ ζ.re) ζ.im with h5 | h5 | h5
  · exact h1 fun _ ↦ h5
  · exact absurd ⟨ζ.re, Ioo_subset_Icc_self h3, by apply Complex.ext <;> simp [graphPt, h5]⟩ h4
  · exact h2 fun _ ↦ h5

/-- **The Sokhotski–Plemelj formulas**, as an estimate. At a point `z₀ = z(t₀)` of the arc the
limits of `2πi` times the Cauchy integral from both sides are the principal value plus or minus `πi
f(t₀)`. So if the truncated integrals (with a perturbation `w` continuous at `z₀`) are bounded by
`C`, the limsup at `z₀` is at most `C + π`. -/
theorem limsup_norm_graphCauchy_le (hφ : ContDiff ℝ 1 φ) (hd : ∀ t, |deriv φ t| ≤ 1 / 2)
    (hh : 0 < h) (hx : x < X) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc x X) {w : ℂ → ℂ}
    (hw : ContinuousAt w (graphPt φ t₀)) {C : ℝ}
    (hC : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ‖(∫ t in Icc x X ∩ {t | δ < |t - t₀|}, (trapezoid x X h t : ℂ) *
      graphDeriv φ t / (graphPt φ t - graphPt φ t₀)) + w (graphPt φ t₀)‖ ≤ C) :
    ∀ η : ℝ, 0 < η → ∀ᶠ ζ in 𝓝[(graphArc φ x X)ᶜ] (graphPt φ t₀),
      ‖2 * π * I * graphCauchy φ x X h ζ + w ζ‖ ≤ C + π + η := by
  intro η hη
  by_cases hend : t₀ = x ∨ t₀ = X
  · have hf0 : trapezoid x X h t₀ = 0 := by
      rcases hend with rfl | rfl
      exacts [trapezoid_left hh _ _, trapezoid_right hh _ _]
    set V := ∫ t in x..X, (trapezoid x X h t : ℂ) * graphDeriv φ t /
      (graphPt φ t - graphPt φ t₀)
    have hVi : IntegrableOn (fun t ↦ (trapezoid x X h t : ℂ) * graphDeriv φ t /
        (graphPt φ t - graphPt φ t₀)) (Icc x X) := by
      refine (intervalIntegrable_iff_integrableOn_Icc_of_le hx.le).1 ?_
      simpa only [hf0, sub_zero] using
        intervalIntegrable_sub_trapezoid_kernel hφ hd hh x X t₀ x X
    have hVC : ‖V + w (graphPt φ t₀)‖ ≤ C :=
      le_of_tendsto ((tendsto_setIntegral_truncated hx.le hVi).add_const _).norm hC
    have e : ∀ ζ, 2 * π * I * graphCauchy φ x X h ζ =
        ∫ t in x..X, (trapezoid x X h t : ℂ) * graphDeriv φ t / (graphPt φ t - ζ) := fun ζ ↦ by
      rw [graphCauchy, mul_inv_cancel_left₀ two_pi_I_ne_zero]
    have h1 := ((tendsto_graphCauchy_end hφ hd hh hx hend).const_mul (2 * π * I)).add
      (hw.tendsto.mono_left nhdsWithin_le_nhds)
    rw [e] at h1
    refine h1.norm.eventually_le_const (lt_of_le_of_lt hVC ?_)
    linarith [Real.pi_pos]
  · obtain ⟨h1, h2⟩ := not_or.1 hend
    exact eventually_norm_le_of_mem_Ioo hφ hd hh
      ⟨lt_of_le_of_ne ht₀.1 (Ne.symm h1), lt_of_le_of_ne ht₀.2 h2⟩ hw hC hη

/-- **The maximum principle** in the complement of a compact set, for a function that vanishes at
infinity. -/
theorem norm_le_of_forall_eventually_le {K : Set ℂ} (hK : IsCompact K) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F Kᶜ) (hF₀ : Tendsto F (cocompact ℂ) (𝓝 0)) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ z₀ ∈ K, ∀ η : ℝ, 0 < η → ∀ᶠ ζ in 𝓝[Kᶜ] z₀, ‖F ζ‖ ≤ C + η) :
    ∀ ζ ∈ Kᶜ, ‖F ζ‖ ≤ C := by
  intro ζ₁ hζ₁
  by_contra hcon
  rw [not_le] at hcon
  set m := ‖F ζ₁‖
  set E : Set ℂ := {ζ | ζ ∈ Kᶜ ∧ m ≤ ‖F ζ‖}
  have hopen : IsOpen Kᶜ := hK.isClosed.isOpen_compl
  have hEc : IsClosed E := by
    refine isClosed_of_closure_subset fun z hz ↦ ?_
    have hfreq : ∃ᶠ ζ in 𝓝 z, ζ ∈ E := mem_closure_iff_frequently.1 hz
    have hzK : z ∈ Kᶜ := by
      intro hzK
      have h1 := hb z hzK ((m - C) / 2) (by linarith)
      rw [eventually_nhdsWithin_iff] at h1
      obtain ⟨ζ, hζ, h2⟩ := (hfreq.and_eventually h1).exists
      have := h2 hζ.1
      linarith [hζ.2]
    refine ⟨hzK, ?_⟩
    have hc := (hF.differentiableAt (hopen.mem_nhds hzK)).continuousAt.norm
    by_contra h
    obtain ⟨ζ, hζ, h2⟩ := (hfreq.and_eventually (hc.eventually_lt_const (not_le.1 h))).exists
    exact absurd hζ.2 (not_le.2 h2)
  have hm0 : 0 < m := hC.trans_lt hcon
  have hEcomp : IsCompact E := by
    have h1 : ∀ᶠ ζ in cocompact ℂ, ‖F ζ‖ < m := by
      have h2 := hF₀.norm
      rw [norm_zero] at h2
      exact h2.eventually_lt_const hm0
    obtain ⟨L, hL, hsub⟩ := mem_cocompact.1 h1
    refine hL.of_isClosed_subset hEc fun ζ hζ ↦ ?_
    by_contra h
    exact absurd hζ.2 (not_le.2 (hsub h))
  obtain ⟨ζ, hζE, hmax⟩ := hEcomp.exists_isMaxOn ⟨ζ₁, hζ₁, le_rfl⟩
    (hF.continuousOn.norm.mono fun z (hz : z ∈ E) ↦ hz.1)
  have hglob : IsMaxOn (norm ∘ F) Kᶜ ζ := by
    intro z hz
    by_cases h : m ≤ ‖F z‖
    · exact hmax ⟨hz, h⟩
    · exact (not_le.1 h).le.trans hζE.2
  set V := connectedComponentIn Kᶜ ζ
  have hVsub : V ⊆ Kᶜ := connectedComponentIn_subset _ _
  have hζV : ζ ∈ V := mem_connectedComponentIn hζE.1
  have hVo : IsOpen V := hopen.connectedComponentIn
  have heq : EqOn (norm ∘ F) (Function.const ℂ ‖F ζ‖) V :=
    Complex.norm_eqOn_of_isPreconnected_of_isMaxOn isPreconnected_connectedComponentIn hVo
      (hF.mono hVsub) hζV (hglob.of_subset hVsub)
  have hVE : V ⊆ E := fun z hz ↦ ⟨hVsub hz, hζE.2.trans (le_of_eq (heq hz).symm)⟩
  have hclos : closure V ⊆ V :=
    isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
      (subset_closure hζV) ((closure_minimal hVE hEc).trans fun z (hz : z ∈ E) ↦ hz.1)
  have huniv : V = univ :=
    IsClopen.eq_univ ⟨isClosed_of_closure_subset hclos, hVo⟩ ⟨ζ, hζV⟩
  exact NormedSpace.unbounded_univ ℝ ℂ
    (huniv ▸ hEcomp.isBounded.subset hVE)

/-- The boundary estimate for the difference of the two Cauchy integrals at a point of the first
arc. -/
private lemma eventually_norm_sub_le {φ₁ φ₂ : ℝ → ℝ} {ε H x X h t₀ C : ℝ}
    (hφ₁ : IsHolderC1 φ₁ ε H) (hφ₂ : IsHolderC1 φ₂ ε H) (hh : 0 < h) (hx : x < X)
    (hsep : ∀ t ∈ Icc x X, φ₁ t ≠ φ₂ t) (ht₀ : t₀ ∈ Icc x X)
    (hC : ∀ δ : ℝ, 0 < δ → ‖∫ t in Icc x X ∩ {t | δ < |t - t₀|},
      (trapezoid x X h t : ℂ) * pairKernel φ₁ φ₂ t₀ t‖ ≤ C) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ζ in 𝓝[(graphArc φ₁ x X ∪ graphArc φ₂ x X)ᶜ] (graphPt φ₁ t₀),
      ‖2 * π * I * graphCauchy φ₁ x X h ζ - 2 * π * I * graphCauchy φ₂ x X h ζ‖ ≤
        C + π + η := by
  set z₀ := graphPt φ₁ t₀
  have hz₂ : z₀ ∉ graphArc φ₂ x X := by
    rintro ⟨s, -, e⟩
    have h1 : s = t₀ := by
      have := congrArg re e
      simpa [z₀, graphPt] using this
    have h2 := congrArg im e
    simp only [z₀, h1] at h2
    exact hsep t₀ ht₀ (by simpa [graphPt] using h2.symm)
  set w : ℂ → ℂ := fun ζ ↦ -(2 * π * I * graphCauchy φ₂ x X h ζ) with hw
  have hwc : ContinuousAt w z₀ :=
    (((differentiableOn_graphCauchy hφ₂.contDiff hx).differentiableAt
      ((isCompact_graphArc hφ₂.contDiff.continuous x X).isClosed.isOpen_compl.mem_nhds
        hz₂)).continuousAt.const_mul _).neg
  set g : (ℝ → ℝ) → ℝ → ℂ := fun φ t ↦
    (trapezoid x X h t : ℂ) * graphDeriv φ t / (graphPt φ t - z₀) with hg
  have hne : ∀ t ∈ Icc x X, graphPt φ₂ t - z₀ ≠ 0 := fun t ht e ↦
    hz₂ ⟨t, ht, sub_eq_zero.1 e⟩
  have hg₂ : IntegrableOn (g φ₂) (Icc x X) :=
    ((((continuous_ofReal.comp (continuous_trapezoid x X h)).mul
      (continuous_graphDeriv hφ₂.contDiff)).continuousOn).div
      ((continuous_graphPt hφ₂.contDiff.continuous).sub continuous_const).continuousOn
      hne).integrableOn_Icc
  have hwz : w z₀ = -∫ t in x..X, g φ₂ t := by
    simp only [hw, hg, graphCauchy, mul_inv_cancel_left₀ two_pi_I_ne_zero]
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ‖(∫ t in Icc x X ∩ {t | δ < |t - t₀|}, g φ₁ t) + w z₀‖ ≤ C + η / 2 := by
    have h1 := tendsto_setIntegral_truncated (t₀ := t₀) hx.le hg₂
    filter_upwards [Metric.tendsto_nhds.1 h1 (η / 2) (half_pos hη), self_mem_nhdsWithin]
      with δ hδ (hδ0 : 0 < δ)
    have hg₁ : IntegrableOn (g φ₁) (Icc x X ∩ {t | δ < |t - t₀|}) := by
      refine integrableOn_truncated ((((continuous_ofReal.comp
        (continuous_trapezoid x X h)).mul (continuous_graphDeriv hφ₁.contDiff)).continuousOn).div
        ((continuous_graphPt hφ₁.contDiff.continuous).sub continuous_const).continuousOn
        fun t ht ↦ graphPt_sub_graphPt_ne fun e ↦ ?_)
      have h3 : δ ≤ |t - t₀| := ht.2
      rw [e, sub_self, abs_zero] at h3
      linarith
    have hsub : (∫ t in Icc x X ∩ {t | δ < |t - t₀|}, g φ₁ t) -
        (∫ t in Icc x X ∩ {t | δ < |t - t₀|}, g φ₂ t) =
        ∫ t in Icc x X ∩ {t | δ < |t - t₀|},
          (trapezoid x X h t : ℂ) * pairKernel φ₁ φ₂ t₀ t := by
      rw [← integral_sub hg₁ (hg₂.mono_set inter_subset_left)]
      refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      simp only [g, pairKernel, z₀]
      ring
    rw [dist_eq_norm] at hδ
    rw [hwz, ← sub_eq_add_neg]
    have h4 := norm_sub_le_norm_sub_add_norm_sub (∫ t in Icc x X ∩ {t | δ < |t - t₀|}, g φ₁ t)
      (∫ t in Icc x X ∩ {t | δ < |t - t₀|}, g φ₂ t) (∫ t in x..X, g φ₂ t)
    rw [hsub] at h4
    linarith [hC δ hδ0]
  have h := limsup_norm_graphCauchy_le hφ₁.contDiff hφ₁.abs_deriv_le hh hx ht₀ hwc hev
    (η / 2) (half_pos hη)
  refine (h.filter_mono (nhdsWithin_mono _
    (compl_subset_compl.2 subset_union_left))).mono fun ζ hζ ↦ ?_
  simp only [hw, ← sub_eq_add_neg] at hζ
  linarith

/-- **The upper estimate of Section 2.5.** If `0 < |φ₂ - φ₁| ≤ h` on `[x, X]`, the difference of the
two Cauchy integrals is bounded by a constant that depends only on `ε`, `H` and on a bound for `X -
x`. -/
theorem exists_norm_graphCauchy_sub_le (hε : 0 < ε) (L : ℝ) :
    ∃ C : ℝ, ∀ (φ₁ φ₂ : ℝ → ℝ) (x X h : ℝ), IsHolderC1 φ₁ ε H → IsHolderC1 φ₂ ε H →
      0 < h → 2 * h < X - x → X - x ≤ L →
      (∀ t ∈ Icc x X, φ₁ t ≠ φ₂ t ∧ |φ₂ t - φ₁ t| ≤ h) →
      ∀ ζ ∈ (graphArc φ₁ x X ∪ graphArc φ₂ x X)ᶜ,
        ‖graphCauchy φ₁ x X h ζ - graphCauchy φ₂ x X h ζ‖ ≤ C := by
  obtain ⟨C₀, hC₀⟩ := exists_norm_truncated_pairKernel_le (H := H) hε L
  refine ⟨(max C₀ 0 + π) / (2 * π), fun φ₁ φ₂ x X h hφ₁ hφ₂ hh hx hL hsep ζ hζ ↦ ?_⟩
  have hxX : x < X := by linarith
  set K := graphArc φ₁ x X ∪ graphArc φ₂ x X with hK
  set F : ℂ → ℂ := fun ζ ↦ 2 * π * I * graphCauchy φ₁ x X h ζ -
    2 * π * I * graphCauchy φ₂ x X h ζ with hF
  have hKc : IsCompact K := (isCompact_graphArc hφ₁.contDiff.continuous x X).union
    (isCompact_graphArc hφ₂.contDiff.continuous x X)
  have hFd : DifferentiableOn ℂ F Kᶜ :=
    (((differentiableOn_graphCauchy hφ₁.contDiff hxX).mono
      (compl_subset_compl.2 subset_union_left)).const_mul _).sub
    (((differentiableOn_graphCauchy hφ₂.contDiff hxX).mono
      (compl_subset_compl.2 subset_union_right)).const_mul _)
  have hF₀ : Tendsto F (cocompact ℂ) (𝓝 0) := by
    have h1 := ((tendsto_graphCauchy_cocompact (h := h) hφ₁.contDiff hxX).const_mul
      (2 * π * I)).sub ((tendsto_graphCauchy_cocompact (h := h) hφ₂.contDiff hxX).const_mul
      (2 * π * I))
    rwa [mul_zero, sub_zero] at h1
  have hsep' : ∀ t ∈ Icc x X, φ₂ t ≠ φ₁ t ∧ |φ₁ t - φ₂ t| ≤ h := fun t ht ↦
    ⟨(hsep t ht).1.symm, abs_sub_comm (φ₁ t) (φ₂ t) ▸ (hsep t ht).2⟩
  have hbd : ∀ z₀ ∈ K, ∀ η : ℝ, 0 < η →
      ∀ᶠ ζ in 𝓝[Kᶜ] z₀, ‖F ζ‖ ≤ max C₀ 0 + π + η := by
    rintro z₀ (⟨t₀, ht₀, rfl⟩ | ⟨t₀, ht₀, rfl⟩) η hη
    · exact eventually_norm_sub_le hφ₁ hφ₂ hh hxX (fun t ht ↦ (hsep t ht).1) ht₀
        (C := max C₀ 0) (fun δ hδ ↦ (hC₀ φ₁ φ₂ x X h t₀ δ hφ₁ hφ₂ hh hx hL hsep ht₀ hδ).trans
          (le_max_left _ _)) hη
    · have h1 := eventually_norm_sub_le hφ₂ hφ₁ hh hxX (fun t ht ↦ (hsep' t ht).1) ht₀
        (C := max C₀ 0) (fun δ hδ ↦ (hC₀ φ₂ φ₁ x X h t₀ δ hφ₂ hφ₁ hh hx hL hsep' ht₀ hδ).trans
          (le_max_left _ _)) hη
      rw [union_comm] at hK
      rw [← hK] at h1
      simpa only [hF, norm_sub_rev] using h1
  have hC : 0 ≤ max C₀ 0 + π := add_nonneg (le_max_right _ _) Real.pi_pos.le
  have key := norm_le_of_forall_eventually_le hKc hFd hF₀ hC hbd ζ hζ
  have e : F ζ = 2 * π * I * (graphCauchy φ₁ x X h ζ - graphCauchy φ₂ x X h ζ) := by
    simp only [hF, mul_sub]
  have hn : ‖(2 * π * I : ℂ)‖ = 2 * π := by simp [abs_of_pos Real.pi_pos]
  rw [e, norm_mul, hn] at key
  rw [le_div_iff₀' (by positivity)]
  exact key

end SepSing
