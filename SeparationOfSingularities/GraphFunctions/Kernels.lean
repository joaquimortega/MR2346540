/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import SeparationOfSingularities.GraphFunctions.Basic
import all SeparationOfSingularities.GraphFunctions.Basic

/-!
# The kernels of Section 2.5

The lower estimate at the initial point of the arc (Section 2.4), the identity (22)-(23) and the
estimates (24)-(31) of the truncated integrals.

## Main results

* `SepSing.le_norm_graphCauchy_left`: the lower estimate of Section 2.4.
* `SepSing.pairKernel_eq`: the identity (22)-(23).
* `SepSing.exists_norm_truncated_pairKernel_le`: the estimates (24)-(31).
-/

@[expose] public noncomputable section

open Complex Set MeasureTheory Metric Filter Topology
open scoped Interval Real

namespace SepSing

variable {φ φ₁ φ₂ : ℝ → ℝ} {x X h ε H : ℝ}

/-! ### The lower estimate at `A` -/

/-- The value of the Cauchy integral at the initial point `A = x + iφ(x)` is its limit at `A`. -/
theorem tendsto_graphCauchy_left (hφ : ContDiff ℝ 1 φ) (hd : ∀ t, |deriv φ t| ≤ 1 / 2)
    (hh : 0 < h) (hx : x < X) :
    Tendsto (graphCauchy φ x X h) (𝓝[(graphArc φ x X)ᶜ] (graphPt φ x))
      (𝓝 (graphCauchy φ x X h (graphPt φ x))) :=
  tendsto_graphCauchy_end hφ hd hh hx (Or.inl rfl)

/-- **The lower estimate of Section 2.4**, the sum of the integrals I, II, III:
`|φ₁(A)| ≥ (1/2π) log((X - x - 2h) / 2h) - 2`. -/
theorem le_norm_graphCauchy_left (hφ : ContDiff ℝ 1 φ) (hd : ∀ t, |deriv φ t| ≤ 1 / 2)
    (hh : 0 < h) (hx : 2 * h < X - x) :
    1 / (2 * π) * Real.log ((X - x - 2 * h) / (2 * h)) - 2 ≤
      ‖graphCauchy φ x X h (graphPt φ x)‖ := by
  set g : ℝ → ℂ := fun t ↦
    (trapezoid x X h t : ℂ) * graphDeriv φ t / (graphPt φ t - graphPt φ x)
  have hf0 : trapezoid x X h x = 0 := trapezoid_left hh x X
  have hgb : ∀ t, ‖g t‖ ≤ 3 / 2 / h := fun t ↦ by
    simpa [g, hf0] using norm_sub_trapezoid_kernel_le hd hh x X x t
  have hgi : ∀ a c : ℝ, IntervalIntegrable g volume a c := fun a c ↦ by
    simpa [g, hf0] using intervalIntegrable_sub_trapezoid_kernel hφ hd hh x X x a c
  have hsplit : ∫ t in x..X, g t =
      (∫ t in x..(x + h), g t) + (∫ t in (x + h)..(X - h), g t) + ∫ t in (X - h)..X, g t := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hgi _ _) (hgi _ _),
      intervalIntegral.integral_add_adjacent_intervals (hgi _ _) (hgi _ _)]
  have hend : ∀ a c : ℝ, c - a = h → ‖∫ t in a..c, g t‖ ≤ 3 / 2 := by
    intro a c hac
    refine (intervalIntegral.norm_integral_le_of_norm_le_const fun t _ ↦ hgb t).trans_eq ?_
    rw [hac, abs_of_pos hh, div_mul_cancel₀ _ hh.ne']
  have hII : Real.log ((X - x - 2 * h) / (2 * h)) ≤ ‖∫ t in (x + h)..(X - h), g t‖ := by
    have hle : x + h ≤ X - h := by linarith
    have h1 : ∫ t in (x + h)..(X - h), g t =
        ∫ t in (x + h)..(X - h), graphDeriv φ t / (graphPt φ t - graphPt φ x) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hle] at ht
      simp only [g, trapezoid_eq_one hh ht.1 ht.2, ofReal_one, one_mul]
    have h2 := integral_graphDeriv_div hφ (σ := 1) (ζ := graphPt φ x) (a := x + h) (c := X - h)
      fun t ht ↦ by
        rw [uIcc_of_le hle] at ht
        refine Or.inl ?_
        simp [graphPt]
        linarith [ht.1]
    simp only [one_mul] at h2
    rw [h1, h2]
    refine le_trans ?_ (re_le_norm _)
    rw [sub_re, log_re, log_re]
    have hlo : X - h - x ≤ ‖graphPt φ (X - h) - graphPt φ x‖ :=
      (le_abs_self _).trans (abs_sub_le_norm_graphPt_sub φ _ _)
    have hhi : ‖graphPt φ (x + h) - graphPt φ x‖ ≤ 3 / 2 * h := by
      simpa [abs_of_pos hh] using norm_graphPt_sub_le hφ hd (x + h) x
    have hlo' : h ≤ ‖graphPt φ (x + h) - graphPt φ x‖ := by
      simpa [abs_of_pos hh] using abs_sub_le_norm_graphPt_sub φ (x + h) x
    have hpos : 0 < X - h - x := by linarith
    rw [← Real.log_div (hpos.trans_le hlo).ne' (hh.trans_le hlo').ne']
    refine Real.log_le_log (div_pos (by linarith) (by linarith)) ?_
    refine le_trans ?_ (div_le_div₀ (norm_nonneg _) hlo (hh.trans_le hlo') hhi)
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have htot : Real.log ((X - x - 2 * h) / (2 * h)) - 3 ≤ ‖∫ t in x..X, g t‖ := by
    have h1 := hend x (x + h) (by ring)
    have h3 := hend (X - h) X (by ring)
    have := norm_le_add_norm_add (∫ t in (x + h)..(X - h), g t)
      ((∫ t in x..(x + h), g t) + ∫ t in (X - h)..X, g t)
    have h4 := norm_add_le (∫ t in x..(x + h), g t) (∫ t in (X - h)..X, g t)
    have e : ∫ t in x..X, g t = (∫ t in (x + h)..(X - h), g t) +
        ((∫ t in x..(x + h), g t) + ∫ t in (X - h)..X, g t) := by rw [hsplit]; ring
    rw [e]
    linarith
  have hn : ‖(2 * π * I : ℂ)⁻¹‖ = 1 / (2 * π) := by
    simp [abs_of_pos Real.pi_pos]
  rw [graphCauchy, norm_mul, hn]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left htot (by positivity))
  have h6 : 1 / (2 * π) * 3 ≤ 2 := by
    rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
    linarith [Real.pi_gt_three]
  rw [mul_sub]
  linarith

/-! ### The kernels of Section 2.5 -/

/-- `R_{t₀}(λ)(t) = λ(t) - λ(t₀) - λ'(t)(t - t₀)`. -/
def taylorRest (l : ℝ → ℝ) (t₀ t : ℝ) : ℝ := l t - l t₀ - deriv l t * (t - t₀)

/-- The kernel `K(t, z₀) = z₁'(t) / (z₁(t) - z₀) - z₂'(t) / (z₂(t) - z₀)` at `z₀ = z₁(t₀)`. -/
def pairKernel (φ₁ φ₂ : ℝ → ℝ) (t₀ t : ℝ) : ℂ :=
  graphDeriv φ₁ t / (graphPt φ₁ t - graphPt φ₁ t₀) -
    graphDeriv φ₂ t / (graphPt φ₂ t - graphPt φ₁ t₀)

/-- **The identity (22)–(23)**: `K = K₁ + K₂`, where `Δ = φ₂ - φ₁`,
`K₁ = (iR(Δ) + φ₂' R(φ₁) - φ₁' R(φ₂)) / ((z₁ - z₀)(z₂ - z₀))` and
`K₂ = iΔ(t₀) z₁' / ((z₁ - z₀)(z₂ - z₀))`. -/
theorem pairKernel_eq (hφ₁ : Differentiable ℝ φ₁) (hφ₂ : Differentiable ℝ φ₂) {t₀ t : ℝ}
    (ht : t ≠ t₀) :
    pairKernel φ₁ φ₂ t₀ t =
      (I * taylorRest (fun s ↦ φ₂ s - φ₁ s) t₀ t + deriv φ₂ t * taylorRest φ₁ t₀ t -
          deriv φ₁ t * taylorRest φ₂ t₀ t) /
        ((graphPt φ₁ t - graphPt φ₁ t₀) * (graphPt φ₂ t - graphPt φ₁ t₀)) +
      I * ((φ₂ t₀ - φ₁ t₀ : ℝ) : ℂ) * graphDeriv φ₁ t /
        ((graphPt φ₁ t - graphPt φ₁ t₀) * (graphPt φ₂ t - graphPt φ₁ t₀)) := by
  have h (ψ : ℝ → ℝ) : graphPt ψ t - graphPt φ₁ t₀ ≠ 0 := graphPt_sub_graphPt_ne ht
  have hd : deriv (fun s ↦ φ₂ s - φ₁ s) t = deriv φ₂ t - deriv φ₁ t :=
    deriv_fun_sub (hφ₂ t) (hφ₁ t)
  rw [pairKernel, div_sub_div _ _ (h φ₁) (h φ₂), ← add_div]
  congr 1
  simp only [taylorRest, hd, graphPt, graphDeriv]
  push_cast
  linear_combination (((deriv φ₁ t : ℝ) : ℂ) * (φ₂ t - φ₂ t₀) -
    ((deriv φ₂ t : ℝ) : ℂ) * (φ₁ t - φ₁ t₀)) * I_sq

/-! ### The truncated integrals -/

private lemma ne_of_le_abs_sub {t t₀ δ : ℝ} (hδ : 0 < δ) (h : δ ≤ |t - t₀|) : t ≠ t₀ := by
  rintro rfl
  rw [sub_self, abs_zero] at h
  exact h.not_gt hδ

private lemma truncated_eq_union {α β t₀ δ : ℝ} (hα : α ≤ t₀) (hβ : t₀ ≤ β) (hδ : 0 < δ) :
    Icc α β ∩ {t | δ < |t - t₀|} = Ico α (t₀ - δ) ∪ Ioc (t₀ + δ) β := by
  ext t
  simp only [mem_inter_iff, mem_Icc, mem_ofPred_eq, mem_union, mem_Ico, mem_Ioc, lt_abs]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3 | h3⟩
    · exact Or.inr ⟨by linarith, h2⟩
    · exact Or.inl ⟨h1, by linarith⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨⟨h1, by linarith⟩, Or.inr (by linarith)⟩
    · exact ⟨⟨by linarith, h2⟩, Or.inl (by linarith)⟩

/-- The integrand `z'(t) / (z(t) - w(t₀))` is continuous away from `t₀`. -/
private lemma continuousOn_graphDeriv_div {φ ψ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) {t₀ δ : ℝ}
    (hδ : 0 < δ) (x X : ℝ) :
    ContinuousOn (fun t ↦ graphDeriv φ t / (graphPt φ t - graphPt ψ t₀))
      (Icc x X ∩ {t | δ ≤ |t - t₀|}) :=
  (continuous_graphDeriv hφ).continuousOn.div
    ((continuous_graphPt hφ.continuous).sub continuous_const).continuousOn
    fun _ ht ↦ graphPt_sub_graphPt_ne (ne_of_le_abs_sub hδ ht.2)

private lemma integrableOn_truncated {x X t₀ δ : ℝ} {g : ℝ → ℂ}
    (hg : ContinuousOn g (Icc x X ∩ {t | δ ≤ |t - t₀|})) :
    IntegrableOn g (Icc x X ∩ {t | δ < |t - t₀|}) := by
  have hc : IsCompact (Icc x X ∩ {t | δ ≤ |t - t₀|}) :=
    isCompact_Icc.inter_right (isClosed_le continuous_const (by fun_prop))
  exact (hg.integrableOn_compact hc).mono_set
    (inter_subset_inter_right _ fun t (ht : δ < |t - t₀|) ↦ ht.le)

private lemma measurableSet_truncated (x X t₀ δ : ℝ) :
    MeasurableSet (Icc x X ∩ {t | δ < |t - t₀|}) :=
  measurableSet_Icc.inter (isOpen_lt continuous_const (by fun_prop)).measurableSet

private lemma intervalIntegrable_abs_sub_rpow {r : ℝ} (hr : -1 < r) (a b c : ℝ) :
    IntervalIntegrable (fun t ↦ |t - c| ^ r) volume a b := by
  have h0 : ∀ u : ℝ, IntervalIntegrable (fun t : ℝ ↦ |t| ^ r) volume 0 u := by
    intro u
    rcases le_total 0 u with hu | hu
    · refine (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := u) hr).congr
        fun t ht ↦ ?_
      rw [uIoc_of_le hu] at ht
      simp only [abs_of_pos ht.1]
    · have h1 := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := -u) hr).comp_sub_left 0
      simp only [zero_sub, neg_zero, neg_neg] at h1
      refine h1.congr fun t ht ↦ ?_
      rw [uIoc_of_ge hu] at ht
      simp only [abs_of_nonpos ht.2]
  have h1 : ∀ u v : ℝ, IntervalIntegrable (fun t : ℝ ↦ |t| ^ r) volume u v := fun u v ↦
    (h0 u).symm.trans (h0 v)
  simpa using (h1 (a - c) (b - c)).comp_sub_right c

private lemma integral_abs_sub_rpow_le {r x X t₀ L : ℝ} (hr : 0 < r) (ht₀ : t₀ ∈ Icc x X)
    (hL : X - x ≤ L) : ∫ t in x..X, |t - t₀| ^ (r - 1) ≤ 2 * L ^ r / r := by
  have hr' : -1 < r - 1 := by linarith
  have hi := fun a b ↦ intervalIntegrable_abs_sub_rpow hr' a b t₀
  have key : ∀ u : ℝ, 0 ≤ u → ∫ s in (0 : ℝ)..u, |s| ^ (r - 1) = u ^ r / r := by
    intro u hu
    have h1 : ∫ s in (0 : ℝ)..u, |s| ^ (r - 1) = ∫ s in (0 : ℝ)..u, s ^ (r - 1) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hu] at hs
      simp only [abs_of_nonneg hs.1]
    rw [h1, integral_rpow (Or.inl hr'), sub_add_cancel, Real.zero_rpow hr.ne', sub_zero]
  have hR : ∫ t in t₀..X, |t - t₀| ^ (r - 1) = (X - t₀) ^ r / r := by
    rw [intervalIntegral.integral_comp_sub_right (fun s : ℝ ↦ |s| ^ (r - 1)), sub_self,
      key _ (sub_nonneg.2 ht₀.2)]
  have hLt : ∫ t in x..t₀, |t - t₀| ^ (r - 1) = (t₀ - x) ^ r / r := by
    have h1 : ∫ t in x..t₀, |t - t₀| ^ (r - 1) = ∫ t in x..t₀, |t₀ - t| ^ (r - 1) := by
      simp only [abs_sub_comm]
    rw [h1, intervalIntegral.integral_comp_sub_left (fun s : ℝ ↦ |s| ^ (r - 1)), sub_self,
      key _ (sub_nonneg.2 ht₀.1)]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi x t₀) (hi t₀ X), hR, hLt,
    ← add_div, two_mul]
  refine div_le_div_of_nonneg_right (add_le_add ?_ ?_) hr.le
  · exact Real.rpow_le_rpow (sub_nonneg.2 ht₀.1) (by linarith [ht₀.2]) hr.le
  · exact Real.rpow_le_rpow (sub_nonneg.2 ht₀.2) (by linarith [ht₀.1]) hr.le

private lemma abs_taylorRest_le {φ : ℝ → ℝ} {ε H : ℝ} (hφ : IsHolderC1 φ ε H) (hε : 0 < ε)
    (hH : 0 ≤ H) (t₀ t : ℝ) : |taylorRest φ t₀ t| ≤ H * |t - t₀| ^ ε * |t - t₀| := by
  have hd := hφ.contDiff.differentiable one_ne_zero
  have key := (convex_uIcc t₀ t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s ↦ φ s - deriv φ t * s) (f' := fun s ↦ deriv φ s - deriv φ t)
    (C := H * |t - t₀| ^ ε)
    (fun s _ ↦ by
      have h1 := (hd s).hasDerivAt.sub ((hasDerivAt_id s).const_mul (deriv φ t))
      rw [mul_one] at h1
      exact h1.hasDerivWithinAt)
    (fun s hs ↦ by
      refine (hφ.holder s t).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (abs_nonneg _) ?_ hε.le) hH)
      rw [abs_sub_comm t]
      exact abs_sub_left_of_mem_uIcc (uIcc_comm t₀ t ▸ hs))
    left_mem_uIcc right_mem_uIcc
  simp only [Real.norm_eq_abs] at key
  refine le_of_eq_of_le (congrArg abs ?_) key
  unfold taylorRest
  ring

/-- The estimate (24) of the kernel `K₁`. -/
private lemma norm_kernelOne_le {φ₁ φ₂ : ℝ → ℝ} {ε H t₀ t : ℝ} (hφ₁ : IsHolderC1 φ₁ ε H)
    (hφ₂ : IsHolderC1 φ₂ ε H) (hε : 0 < ε) (hH : 0 ≤ H) (ht : t ≠ t₀) :
    ‖(I * taylorRest (fun s ↦ φ₂ s - φ₁ s) t₀ t + deriv φ₂ t * taylorRest φ₁ t₀ t -
          deriv φ₁ t * taylorRest φ₂ t₀ t) /
        ((graphPt φ₁ t - graphPt φ₁ t₀) * (graphPt φ₂ t - graphPt φ₁ t₀))‖ ≤
      3 * H * |t - t₀| ^ (ε - 1) := by
  set r := |t - t₀| with hr
  have hr0 : 0 < r := abs_pos.2 (sub_ne_zero.2 ht)
  have h1 := abs_taylorRest_le hφ₁ hε hH t₀ t
  have h2 := abs_taylorRest_le hφ₂ hε hH t₀ t
  rw [← hr] at h1 h2
  set M := H * r ^ ε * r with hM
  have hR : taylorRest (fun s ↦ φ₂ s - φ₁ s) t₀ t =
      taylorRest φ₂ t₀ t - taylorRest φ₁ t₀ t := by
    unfold taylorRest
    rw [deriv_fun_sub (hφ₂.contDiff.differentiable one_ne_zero t)
      (hφ₁.contDiff.differentiable one_ne_zero t)]
    ring
  have hnum : ‖I * taylorRest (fun s ↦ φ₂ s - φ₁ s) t₀ t + deriv φ₂ t * taylorRest φ₁ t₀ t -
      deriv φ₁ t * taylorRest φ₂ t₀ t‖ ≤ 3 * M := by
    have e1 : ‖I * taylorRest (fun s ↦ φ₂ s - φ₁ s) t₀ t‖ ≤ M + M := by
      rw [norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs, hR]
      exact (abs_sub _ _).trans (add_le_add h2 h1)
    have e2 : ∀ (a b : ℝ), |a| ≤ 1 / 2 → |b| ≤ M → ‖(a : ℂ) * b‖ ≤ 1 / 2 * M := by
      intro a b ha hb
      rw [norm_mul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul ha hb (abs_nonneg _) (by norm_num)
    refine (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add e1
      (e2 _ _ (hφ₂.abs_deriv_le t) h1))) (e2 _ _ (hφ₁.abs_deriv_le t) h2)).trans_eq ?_)
    ring
  have hden : r * r ≤ ‖(graphPt φ₁ t - graphPt φ₁ t₀) * (graphPt φ₂ t - graphPt φ₁ t₀)‖ := by
    rw [norm_mul]
    exact mul_le_mul (abs_sub_le_norm_graphPt_sub φ₁ t t₀)
      (abs_sub_le_norm_graphPt_sub φ₂ t t₀) hr0.le (norm_nonneg _)
  rw [norm_div]
  refine (div_le_div₀ ((norm_nonneg _).trans hnum) hnum (by positivity) hden).trans_eq ?_
  rw [Real.rpow_sub_one hr0.ne', hM]
  field_simp

private lemma integral_inv_sq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ u in a..b, (u ^ 2)⁻¹ = a⁻¹ - b⁻¹ := by
  have h0 : ∀ u ∈ uIcc a b, u ≠ 0 := fun u hu ↦ by
    rw [uIcc_of_le hab] at hu
    exact (ha.trans_le hu.1).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u ↦ -u⁻¹)
    (f' := fun u ↦ (u ^ 2)⁻¹)
    (fun u hu ↦ by
      have h1 := (hasDerivAt_inv (h0 u hu)).neg
      rw [neg_neg] at h1
      exact h1)
    ((ContinuousOn.inv₀ (by fun_prop) fun u hu ↦ pow_ne_zero 2 (h0 u hu)).intervalIntegrable)]
  ring

/-- The integral in (26): `∫ (t - t₀)⁻² ≤ 2/D` over the part of `[x, X]` with `|t - t₀| > D`. -/
private lemma setIntegral_inv_sq_le {x X t₀ δ D : ℝ} (hD : 0 < D) :
    ∫ t in Icc x X ∩ {t | δ < |t - t₀|} ∩ {t | D < |t - t₀|}, (|t - t₀| ^ 2)⁻¹ ≤ 2 / D := by
  set g : ℝ → ℝ := fun t ↦ (|t - t₀| ^ 2)⁻¹ with hg
  have hg0 : ∀ t, 0 ≤ g t := fun t ↦ by positivity
  have hgc : ∀ a b : ℝ, (∀ t ∈ Icc a b, D ≤ |t - t₀|) → IntegrableOn g (Icc a b) := by
    intro a b h
    refine (ContinuousOn.inv₀ (by fun_prop) fun t ht ↦ ?_).integrableOn_Icc
    exact pow_ne_zero 2 (hD.trans_le (h t ht)).ne'
  have hL : ∀ t ∈ Icc x (t₀ - D), D ≤ |t - t₀| := fun t ht ↦ by
    rw [abs_sub_comm]
    exact le_trans (by linarith [ht.2]) (le_abs_self _)
  have hR : ∀ t ∈ Icc (t₀ + D) X, D ≤ |t - t₀| := fun t ht ↦
    le_trans (by linarith [ht.1]) (le_abs_self _)
  have hRv : ∫ t in Icc (t₀ + D) X, g t ≤ 1 / D := by
    by_cases h : t₀ + D ≤ X
    · have h1 : ∫ t in Icc (t₀ + D) X, g t = ∫ u in D..(X - t₀), (u ^ 2)⁻¹ := by
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h]
        simp only [g, sq_abs]
        rw [intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ (u ^ 2)⁻¹), add_sub_cancel_left]
      rw [h1, integral_inv_sq hD (by linarith), one_div]
      exact sub_le_self _ (inv_nonneg.2 (by linarith))
    · simp [Icc_eq_empty h, hD.le]
  have hLv : ∫ t in Icc x (t₀ - D), g t ≤ 1 / D := by
    by_cases h : x ≤ t₀ - D
    · have h1 : ∫ t in Icc x (t₀ - D), g t = ∫ u in D..(t₀ - x), (u ^ 2)⁻¹ := by
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h]
        have : ∀ t, g t = ((t₀ - t) ^ 2)⁻¹ := fun t ↦ by rw [hg]; simp only [sq_abs]; ring
        simp only [this]
        rw [intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ (u ^ 2)⁻¹), sub_sub_cancel]
      rw [h1, integral_inv_sq hD (by linarith), one_div]
      exact sub_le_self _ (inv_nonneg.2 (by linarith))
    · simp [Icc_eq_empty h, hD.le]
  have hsub : Icc x X ∩ {t | δ < |t - t₀|} ∩ {t | D < |t - t₀|} ⊆
      Icc x (t₀ - D) ∪ Icc (t₀ + D) X := by
    rintro t ⟨⟨ht, -⟩, (h : D < |t - t₀|)⟩
    rcases lt_abs.1 h with h | h
    · exact Or.inr ⟨by linarith, ht.2⟩
    · exact Or.inl ⟨ht.1, by linarith⟩
  have hdisj : Disjoint (Icc x (t₀ - D)) (Icc (t₀ + D) X) :=
    disjoint_left.2 fun t h1 h2 ↦ by linarith [h1.2, h2.1]
  refine (setIntegral_mono_set ((hgc _ _ hL).union (hgc _ _ hR)) (ae_of_all _ hg0)
    (ae_of_all _ fun t ht ↦ hsub ht)).trans ?_
  rw [setIntegral_union hdisj measurableSet_Icc (hgc _ _ hL) (hgc _ _ hR),
    show 2 / D = 1 / D + 1 / D by ring]
  exact add_le_add hLv hRv

/-- The logarithm of `z(s) - z(t₀)` on one side of `t₀` (`σ = ±1`), from `|s - t₀| = δ` to
`|s - t₀| = max a δ`. -/
private lemma integral_graphDeriv_div_oneSide {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hd : ∀ t, |deriv φ t| ≤ 1 / 2) {σ t₀ δ a : ℝ} (hσ : |σ| = 1) (hδ : 0 < δ) :
    ∃ J : ℂ, ∫ t in (t₀ + σ * δ)..(t₀ + σ * max a δ),
          graphDeriv φ t / (graphPt φ t - graphPt φ t₀) = J ∧
      |J.re - (Real.log (max a δ) - Real.log δ)| ≤ Real.log (3 / 2) ∧ |J.im| ≤ π := by
  have hσ2 : σ * σ = 1 := by rw [← abs_mul_abs_self, hσ, one_mul]
  have hM : δ ≤ max a δ := le_max_right _ _
  set w : ℝ → ℂ := fun s ↦ (σ : ℂ) * (graphPt φ (t₀ + σ * s) - graphPt φ t₀) with hw
  have hre : ∀ s, (w s).re = s := fun s ↦ by
    simp only [w, re_ofReal_mul, graphPt_sub_re, add_sub_cancel_left, ← mul_assoc, hσ2, one_mul]
  have hnorm : ∀ s, ‖w s‖ = ‖graphPt φ (t₀ + σ * s) - graphPt φ t₀‖ := fun s ↦ by
    simp only [w, norm_mul, norm_real, Real.norm_eq_abs, hσ, one_mul]
  have hlog : ∀ s, 0 < s → Real.log ‖w s‖ - Real.log s ∈ Icc 0 (Real.log (3 / 2)) := by
    intro s hs
    have e : |t₀ + σ * s - t₀| = s := by
      rw [add_sub_cancel_left, abs_mul, hσ, one_mul, abs_of_pos hs]
    have h1 : s ≤ ‖w s‖ := by
      rw [hnorm]
      exact e.symm.le.trans (abs_sub_le_norm_graphPt_sub φ _ _)
    have h2 : ‖w s‖ ≤ 3 / 2 * s := by
      rw [hnorm]
      exact (norm_graphPt_sub_le hφ hd _ _).trans_eq (by rw [e])
    have h3 := Real.log_le_log (hs.trans_le h1) h2
    rw [Real.log_mul (by norm_num) hs.ne'] at h3
    exact ⟨sub_nonneg.2 (Real.log_le_log hs h1), by linarith⟩
  have hslit : ∀ t ∈ uIcc (t₀ + σ * δ) (t₀ + σ * max a δ),
      0 < ((σ : ℂ) * (graphPt φ t - graphPt φ t₀)).re := by
    intro t ht
    rw [re_ofReal_mul, graphPt_sub_re]
    rcases (abs_eq zero_le_one).1 hσ with rfl | rfl
    · rw [uIcc_of_le (by linarith)] at ht
      linarith [ht.1]
    · rw [uIcc_of_ge (by linarith)] at ht
      linarith [ht.2]
  refine ⟨_, integral_graphDeriv_div hφ (σ := (σ : ℂ))
    (fun t ht ↦ mem_slitPlane_iff.2 (Or.inl (hslit t ht))), ?_, ?_⟩
  · change |(log (w (max a δ)) - log (w δ)).re - _| ≤ _
    have h1 := hlog δ hδ
    have h2 := hlog _ (hδ.trans_le hM)
    rw [sub_re, log_re, log_re, abs_le]
    exact ⟨by linarith [h1.2, h2.1], by linarith [h1.1, h2.2]⟩
  · change |(log (w (max a δ)) - log (w δ)).im| ≤ _
    have h1 : ∀ s, 0 < s → |(w s).arg| ≤ π / 2 := fun s hs ↦
      abs_arg_le_pi_div_two_iff.2 (by rw [hre]; exact hs.le)
    rw [sub_im, log_im, log_im]
    exact (abs_sub _ _).trans ((add_le_add (h1 _ (hδ.trans_le hM)) (h1 _ hδ)).trans_eq
      (add_halves π))

/-- The integral of `z'/(z - z₀)` over `{t ∈ [α, β] : |t - t₀| > δ}`. -/
private lemma norm_setIntegral_graphDeriv_div_le {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hd : ∀ t, |deriv φ t| ≤ 1 / 2) {α β t₀ δ : ℝ} (hα : α ≤ t₀) (hβ : t₀ ≤ β) (hδ : 0 < δ) :
    ‖∫ t in Icc α β ∩ {t | δ < |t - t₀|}, graphDeriv φ t / (graphPt φ t - graphPt φ t₀)‖ ≤
      |Real.log (max (β - t₀) δ) - Real.log (max (t₀ - α) δ)| +
        (2 * Real.log (3 / 2) + 2 * π) := by
  set g : ℝ → ℂ := fun t ↦ graphDeriv φ t / (graphPt φ t - graphPt φ t₀)
  have hgi : IntegrableOn g (Icc α β ∩ {t | δ < |t - t₀|}) :=
    integrableOn_truncated (continuousOn_graphDeriv_div hφ hδ α β)
  have hset := truncated_eq_union hα hβ hδ
  have hdisj : Disjoint (Ico α (t₀ - δ)) (Ioc (t₀ + δ) β) :=
    disjoint_left.2 fun t h1 h2 ↦ by linarith [h1.2, h2.1]
  have hR : ∫ t in Ioc (t₀ + δ) β, g t = ∫ t in (t₀ + 1 * δ)..(t₀ + 1 * max (β - t₀) δ), g t := by
    rw [one_mul, one_mul, ← max_add_add_left, add_sub_cancel]
    rcases le_total (t₀ + δ) β with h | h
    · rw [max_eq_left h, intervalIntegral.integral_of_le h]
    · rw [max_eq_right h, Ioc_eq_empty (not_lt.2 h), intervalIntegral.integral_same,
        Measure.restrict_empty, integral_zero_measure]
  have hL : ∫ t in Ico α (t₀ - δ), g t =
      -∫ t in (t₀ + -1 * δ)..(t₀ + -1 * max (t₀ - α) δ), g t := by
    have e : t₀ + -1 * max (t₀ - α) δ = min α (t₀ - δ) := by
      rw [neg_one_mul, ← sub_eq_add_neg, ← min_sub_sub_left, sub_sub_cancel]
    rw [e, neg_one_mul, ← sub_eq_add_neg, ← intervalIntegral.integral_symm,
      integral_Ico_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo]
    rcases le_total α (t₀ - δ) with h | h
    · rw [min_eq_left h, intervalIntegral.integral_of_le h]
    · rw [min_eq_right h, Ioc_eq_empty (not_lt.2 h), intervalIntegral.integral_same,
        Measure.restrict_empty, integral_zero_measure]
  obtain ⟨J, hJ, hJre, hJim⟩ := integral_graphDeriv_div_oneSide (t₀ := t₀) (a := β - t₀) hφ hd
    (σ := 1) abs_one hδ
  obtain ⟨K, hK, hKre, hKim⟩ := integral_graphDeriv_div_oneSide (t₀ := t₀) (a := t₀ - α) hφ hd
    (σ := -1) (by simp) hδ
  rw [hset, setIntegral_union hdisj measurableSet_Ioc (hgi.mono_set (hset ▸ subset_union_left))
    (hgi.mono_set (hset ▸ subset_union_right)), hL, hR, hJ, hK]
  refine (norm_le_abs_re_add_abs_im _).trans ?_
  rw [add_re, add_im, neg_re, neg_im]
  have h1 : |-K.re + J.re| ≤ |Real.log (max (β - t₀) δ) - Real.log (max (t₀ - α) δ)| +
      2 * Real.log (3 / 2) := by
    rw [abs_le] at hJre hKre ⊢
    have h2 := le_abs_self (Real.log (max (β - t₀) δ) - Real.log (max (t₀ - α) δ))
    have h3 := neg_abs_le (Real.log (max (β - t₀) δ) - Real.log (max (t₀ - α) δ))
    exact ⟨by linarith, by linarith⟩
  have h4 : |-K.im + J.im| ≤ 2 * π := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    linarith
  linarith

/-- The estimate (31): `y |log y| ≤ 1`. -/
private lemma mul_abs_log_max_sub_le {a D δ c : ℝ} (ha : 0 ≤ a) (haD : a ≤ D) (hD : 0 < D)
    (hδ : 0 < δ) (hc : 0 ≤ c) (hca : c ≤ a / D) :
    c * |Real.log (max D δ) - Real.log (max a δ)| ≤ 1 := by
  rcases ha.eq_or_lt with rfl | ha'
  · rw [zero_div] at hca
    simp [le_antisymm hca hc]
  have hA : 0 < max a δ := lt_max_of_lt_right hδ
  have h1 : Real.log (max a δ) ≤ Real.log (max D δ) :=
    Real.log_le_log hA (max_le_max haD le_rfl)
  have h2 : Real.log (max D δ) - Real.log (max a δ) ≤ Real.log (D / a) := by
    rw [← Real.log_div (lt_max_of_lt_right hδ).ne' hA.ne']
    refine Real.log_le_log (div_pos (lt_max_of_lt_right hδ) hA) ?_
    rw [div_le_div_iff₀ hA ha', max_mul_of_nonneg _ _ ha'.le, mul_max_of_nonneg _ _ hD.le]
    exact max_le_max le_rfl (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right haD hδ.le)
  rw [abs_of_nonneg (sub_nonneg.2 h1)]
  refine (mul_le_mul hca (h2.trans (Real.log_le_sub_one_of_pos (div_pos hD ha')))
    (sub_nonneg.2 h1) (by positivity)).trans ?_
  have e : a / D * (D / a - 1) = 1 - a / D := by field_simp
  rw [e]
  exact sub_le_self _ (by positivity)

/-- The part II of the estimate of `K₂` near `t₀`. -/
private lemma norm_trapezoid_mul_setIntegral_le {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hd : ∀ t, |deriv φ t| ≤ 1 / 2) {x X h t₀ δ D : ℝ} (hh : 0 < h) (hx : 2 * h < X - x)
    (ht₀ : t₀ ∈ Icc x X) (hD : 0 < D) (hDh : D ≤ h) (hδ : 0 < δ) :
    ‖(trapezoid x X h t₀ : ℂ) *
        ∫ t in Icc (max x (t₀ - D)) (min X (t₀ + D)) ∩ {t | δ < |t - t₀|},
          graphDeriv φ t / (graphPt φ t - graphPt φ t₀)‖ ≤
      2 * Real.log (3 / 2) + 2 * π + 1 := by
  have hα : max x (t₀ - D) ≤ t₀ := max_le ht₀.1 (by linarith)
  have hβ : t₀ ≤ min X (t₀ + D) := le_min ht₀.2 (by linarith)
  have hc0 := trapezoid_nonneg x X h t₀
  have hc1 := trapezoid_le_one x X h t₀
  have key : trapezoid x X h t₀ * |Real.log (max (min X (t₀ + D) - t₀) δ) -
      Real.log (max (t₀ - max x (t₀ - D)) δ)| ≤ 1 := by
    have e1 : min X (t₀ + D) - t₀ = min (X - t₀) D := by
      rw [← min_sub_sub_right, add_sub_cancel_left]
    have e2 : t₀ - max x (t₀ - D) = min (t₀ - x) D := by
      rw [← min_sub_sub_left, sub_sub_cancel]
    rw [e1, e2]
    rcases le_total D (t₀ - x) with h1 | h1 <;> rcases le_total D (X - t₀) with h2 | h2
    · simp [min_eq_right h1, min_eq_right h2]
    · rw [min_eq_right h1, min_eq_left h2, abs_sub_comm]
      refine mul_abs_log_max_sub_le (sub_nonneg.2 ht₀.2) h2 hD hδ hc0 ?_
      exact (trapezoid_le_right hh ht₀.2).trans
        (div_le_div_of_nonneg_left (sub_nonneg.2 ht₀.2) hD hDh)
    · rw [min_eq_left h1, min_eq_right h2]
      refine mul_abs_log_max_sub_le (sub_nonneg.2 ht₀.1) h1 hD hδ hc0 ?_
      exact (trapezoid_le_left hh ht₀.1).trans
        (div_le_div_of_nonneg_left (sub_nonneg.2 ht₀.1) hD hDh)
    · exact absurd hx (by linarith)
  rw [norm_mul, norm_real, Real.norm_of_nonneg hc0]
  refine (mul_le_mul_of_nonneg_left
    (norm_setIntegral_graphDeriv_div_le hφ hd hα hβ hδ) hc0).trans ?_
  rw [mul_add]
  have h3 : 0 ≤ 2 * Real.log (3 / 2) + 2 * π := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 3 / 2 by norm_num)
    positivity
  have h4 := mul_le_of_le_one_left h3 hc1
  linarith

/-- The part I of the estimate of `K₂` near `t₀` ((28), (29)). -/
private lemma norm_kernelTwo_diff_le {φ₁ φ₂ : ℝ → ℝ}
    (hd₁ : ∀ t, |deriv φ₁ t| ≤ 1 / 2) (hφ₂ : ContDiff ℝ 1 φ₂) (hd₂ : ∀ t, |deriv φ₂ t| ≤ 1 / 2)
    {x X h t₀ t D : ℝ} (hh : 0 < h) (hD : D = |φ₂ t₀ - φ₁ t₀|) (hD0 : 0 < D) (ht : t ≠ t₀)
    (htD : |t - t₀| ≤ D) :
    ‖I * ((φ₂ t₀ - φ₁ t₀ : ℝ) : ℂ) * graphDeriv φ₁ t / (graphPt φ₁ t - graphPt φ₁ t₀) *
        ((trapezoid x X h t : ℂ) / (graphPt φ₂ t - graphPt φ₁ t₀) -
          (trapezoid x X h t₀ : ℂ) / (graphPt φ₂ t₀ - graphPt φ₁ t₀))‖ ≤
      3 / h + 9 / (2 * D) := by
  set r := |t - t₀| with hr
  have hr0 : 0 < r := abs_pos.2 (sub_ne_zero.2 ht)
  set w := graphPt φ₂ t - graphPt φ₁ t₀
  set w₀ := graphPt φ₂ t₀ - graphPt φ₁ t₀
  have hnw₀ : ‖w₀‖ = D := by
    have : w₀ = ((φ₂ t₀ - φ₁ t₀ : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp [w₀, graphPt]
    rw [this, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, hD]
  have hnw : D / 2 ≤ ‖w‖ := by
    have h1 : |φ₂ t - φ₁ t₀| ≤ ‖w‖ := by
      simpa only [w, graphPt_sub_im] using abs_im_le_norm (graphPt φ₂ t - graphPt φ₁ t₀)
    have h2 : |φ₂ t - φ₂ t₀| ≤ 1 / 2 * r := by
      have := convex_univ.norm_image_sub_le_of_norm_deriv_le (f := φ₂) (C := 1 / 2)
        (fun s _ ↦ hφ₂.differentiable one_ne_zero s) (fun s _ ↦ hd₂ s) (mem_univ t₀) (mem_univ t)
      simpa only [Real.norm_eq_abs] using this
    have h3 := abs_sub_abs_le_abs_sub (φ₂ t₀ - φ₁ t₀) (φ₂ t₀ - φ₂ t)
    rw [sub_sub_sub_cancel_left, abs_sub_comm (φ₂ t₀) (φ₂ t), ← hD] at h3
    linarith
  have hw0 : w ≠ 0 := norm_pos_iff.1 ((half_pos hD0).trans_le hnw)
  have hw₀0 : w₀ ≠ 0 := norm_pos_iff.1 (hnw₀ ▸ hD0)
  have hF : ‖(trapezoid x X h t : ℂ) / w - (trapezoid x X h t₀ : ℂ) / w₀‖ ≤
      r * (2 / (h * D) + 3 / D ^ 2) := by
    have e : (trapezoid x X h t : ℂ) / w - (trapezoid x X h t₀ : ℂ) / w₀ =
        ((trapezoid x X h t - trapezoid x X h t₀ : ℝ) : ℂ) / w +
          (trapezoid x X h t₀ : ℂ) * ((w₀ - w) / (w * w₀)) := by
      push_cast
      field_simp
      ring
    have h1 : ‖((trapezoid x X h t - trapezoid x X h t₀ : ℝ) : ℂ) / w‖ ≤ r / h / (D / 2) := by
      rw [norm_div, norm_real, Real.norm_eq_abs]
      exact div_le_div₀ (by positivity) (abs_trapezoid_sub_le hh x X t t₀) (by positivity) hnw
    have h2 : ‖(trapezoid x X h t₀ : ℂ) * ((w₀ - w) / (w * w₀))‖ ≤
        3 / 2 * r / (D / 2 * D) := by
      rw [norm_mul, norm_real, Real.norm_of_nonneg (trapezoid_nonneg ..), norm_div, norm_mul,
        hnw₀]
      refine (mul_le_of_le_one_left (by positivity) (trapezoid_le_one ..)).trans ?_
      refine div_le_div₀ (by positivity) ?_ (by positivity)
        (mul_le_mul_of_nonneg_right hnw hD0.le)
      rw [show w₀ - w = graphPt φ₂ t₀ - graphPt φ₂ t by simp only [w, w₀]; ring]
      rw [hr, abs_sub_comm]
      exact norm_graphPt_sub_le hφ₂ hd₂ t₀ t
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
    field_simp
  have hA : ‖I * ((φ₂ t₀ - φ₁ t₀ : ℝ) : ℂ) * graphDeriv φ₁ t /
      (graphPt φ₁ t - graphPt φ₁ t₀)‖ ≤ D * (3 / 2) / r := by
    rw [norm_div, norm_mul, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs, ← hD]
    exact div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_left (norm_graphDeriv_le hd₁ t) hD0.le) hr0
      (abs_sub_le_norm_graphPt_sub φ₁ t t₀)
  rw [norm_mul]
  refine (mul_le_mul hA hF (norm_nonneg _) (by positivity)).trans_eq ?_
  field_simp
  ring

/-- The estimate of `∫ f K₂` over the part of `[x, X]` with `|t - t₀| ≤ D`. -/
private lemma norm_setIntegral_kernelTwo_near_le {φ₁ φ₂ : ℝ → ℝ} (hφ₁ : ContDiff ℝ 1 φ₁)
    (hd₁ : ∀ t, |deriv φ₁ t| ≤ 1 / 2) (hφ₂ : ContDiff ℝ 1 φ₂) (hd₂ : ∀ t, |deriv φ₂ t| ≤ 1 / 2)
    {x X h t₀ δ D : ℝ} (hh : 0 < h) (hx : 2 * h < X - x) (ht₀ : t₀ ∈ Icc x X)
    (hD : D = |φ₂ t₀ - φ₁ t₀|) (hD0 : 0 < D) (hDh : D ≤ h) (hδ : 0 < δ) :
    ‖∫ t in Icc (max x (t₀ - D)) (min X (t₀ + D)) ∩ {t | δ < |t - t₀|},
        (trapezoid x X h t : ℂ) * (I * ((φ₂ t₀ - φ₁ t₀ : ℝ) : ℂ) * graphDeriv φ₁ t /
          ((graphPt φ₁ t - graphPt φ₁ t₀) * (graphPt φ₂ t - graphPt φ₁ t₀)))‖ ≤
      24 + (2 * Real.log (3 / 2) + 2 * π + 1) := by
  set N := Icc (max x (t₀ - D)) (min X (t₀ + D)) ∩ {t | δ < |t - t₀|}
  set w : ℝ → ℂ := fun t ↦ graphPt φ₂ t - graphPt φ₁ t₀
  set g : ℝ → ℂ := fun t ↦ graphDeriv φ₁ t / (graphPt φ₁ t - graphPt φ₁ t₀)
  set c : ℂ := I * ((φ₂ t₀ - φ₁ t₀ : ℝ) : ℂ)
  set F : ℝ → ℂ := fun t ↦ (trapezoid x X h t : ℂ) / w t
  have hw₀ : w t₀ = c := by
    apply Complex.ext <;> simp [w, c, graphPt]
  have hc0 : c ≠ 0 :=
    mul_ne_zero I_ne_zero (ofReal_ne_zero.2 (abs_pos.1 (hD ▸ hD0)))
  have hne : ∀ t, δ ≤ |t - t₀| → t ≠ t₀ := fun _ ↦ ne_of_le_abs_sub hδ
  have hgc : ContinuousOn g (Icc (max x (t₀ - D)) (min X (t₀ + D)) ∩ {t | δ ≤ |t - t₀|}) :=
    continuousOn_graphDeriv_div hφ₁ hδ _ _
  have hFc : ContinuousOn F (Icc (max x (t₀ - D)) (min X (t₀ + D)) ∩ {t | δ ≤ |t - t₀|}) :=
    (continuous_ofReal.comp (continuous_trapezoid x X h)).continuousOn.div
      ((continuous_graphPt hφ₂.continuous).sub continuous_const).continuousOn
      fun t ht ↦ graphPt_sub_graphPt_ne (hne t ht.2)
  have hi1 : IntegrableOn (fun t ↦ c * g t * (F t - F t₀)) N :=
    integrableOn_truncated ((continuousOn_const.mul hgc).mul (hFc.sub continuousOn_const))
  have hi2 : IntegrableOn (fun t ↦ (trapezoid x X h t₀ : ℂ) * g t) N :=
    integrableOn_truncated (continuousOn_const.mul hgc)
  have e : ∀ t, (trapezoid x X h t : ℂ) * (c * graphDeriv φ₁ t /
      ((graphPt φ₁ t - graphPt φ₁ t₀) * (graphPt φ₂ t - graphPt φ₁ t₀))) =
      c * g t * (F t - F t₀) + (trapezoid x X h t₀ : ℂ) * g t := by
    intro t
    have h1 : c * F t₀ = trapezoid x X h t₀ := by
      simp only [F, hw₀, mul_div_cancel₀ _ hc0]
    rw [← h1]
    simp only [F, g, w, div_eq_mul_inv, mul_inv]
    ring
  simp only [e]
  rw [integral_add hi1 hi2, integral_const_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_
    (norm_trapezoid_mul_setIntegral_le hφ₁ hd₁ hh hx ht₀ hD0 hDh hδ))
  have hsub : N ⊆ Icc (t₀ - D) (t₀ + D) := inter_subset_left.trans
    (Icc_subset_Icc (le_max_right _ _) (min_le_right _ _))
  have hvol : volume.real N ≤ 2 * D := by
    refine (measureReal_mono hsub (by simp)).trans_eq ?_
    rw [Real.volume_real_Icc_of_le (by linarith)]
    ring
  have hK : 0 ≤ 3 / h + 9 / (2 * D) := by positivity
  refine (norm_setIntegral_le_of_norm_le_const (C := 3 / h + 9 / (2 * D))
    ((measure_mono hsub).trans_lt measure_Icc_lt_top) fun t ht ↦ ?_).trans ?_
  · have htD : |t - t₀| ≤ D := by
      have := hsub ht
      rw [abs_le]
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
    have h1 := norm_kernelTwo_diff_le (x := x) (X := X) (h := h) hd₁ hφ₂ hd₂ hh hD hD0
      (hne t ht.2.le) htD
    refine le_of_eq_of_le (congrArg norm ?_) h1
    simp only [c, g, F, w, mul_div_assoc]
  · refine (mul_le_mul_of_nonneg_left hvol hK).trans ?_
    have h1 : D / h ≤ 1 := (div_le_one hh).2 hDh
    have e2 : (3 / h + 9 / (2 * D)) * (2 * D) = 6 * (D / h) + 9 := by
      field_simp
      ring
    linarith

/-- The kernel `K₂ = iΔ(t₀) z₁' / ((z₁ - z₀)(z₂ - z₀))`. -/
private def kernelTwo (φ₁ φ₂ : ℝ → ℝ) (t₀ t : ℝ) : ℂ :=
  I * ((φ₂ t₀ - φ₁ t₀ : ℝ) : ℂ) * graphDeriv φ₁ t /
    ((graphPt φ₁ t - graphPt φ₁ t₀) * (graphPt φ₂ t - graphPt φ₁ t₀))

/-- The estimate (24) of `∫ f K₁`. -/
private lemma norm_setIntegral_kernelOne_le {φ₁ φ₂ : ℝ → ℝ} {ε H x X h t₀ δ L : ℝ}
    (hφ₁ : IsHolderC1 φ₁ ε H) (hφ₂ : IsHolderC1 φ₂ ε H) (hε : 0 < ε) (hH : 0 ≤ H)
    (hxX : x ≤ X) (hL : X - x ≤ L) (ht₀ : t₀ ∈ Icc x X) (hδ : 0 < δ) :
    ‖∫ t in Icc x X ∩ {t | δ < |t - t₀|}, (trapezoid x X h t : ℂ) *
        (pairKernel φ₁ φ₂ t₀ t - kernelTwo φ₁ φ₂ t₀ t)‖ ≤ 6 * H * L ^ ε / ε := by
  set S := Icc x X ∩ {t | δ < |t - t₀|}
  have hgi : IntegrableOn (fun t ↦ 3 * H * |t - t₀| ^ (ε - 1)) (Icc x X) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hxX).1
      ((intervalIntegrable_abs_sub_rpow (by linarith) x X t₀).const_mul _)
  have hb : ∀ᵐ t ∂volume.restrict S, ‖(trapezoid x X h t : ℂ) *
      (pairKernel φ₁ φ₂ t₀ t - kernelTwo φ₁ φ₂ t₀ t)‖ ≤ 3 * H * |t - t₀| ^ (ε - 1) := by
    filter_upwards [ae_restrict_mem (measurableSet_truncated x X t₀ δ)] with t ht
    have htne : t ≠ t₀ := ne_of_le_abs_sub hδ (le_of_lt ht.2)
    have h2 : pairKernel φ₁ φ₂ t₀ t - kernelTwo φ₁ φ₂ t₀ t = _ := sub_eq_of_eq_add
      (pairKernel_eq (hφ₁.contDiff.differentiable one_ne_zero)
        (hφ₂.contDiff.differentiable one_ne_zero) htne)
    rw [norm_mul, h2, norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (abs_trapezoid_le_one ..)).trans
      (norm_kernelOne_le hφ₁ hφ₂ hε hH htne)
  refine (norm_integral_le_of_norm_le (hgi.mono_set inter_subset_left) hb).trans ?_
  refine (setIntegral_mono_set hgi (ae_of_all _ fun t ↦ by positivity)
    (ae_of_all _ fun t (ht : t ∈ S) ↦ ht.1)).trans ?_
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hxX,
    intervalIntegral.integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (integral_abs_sub_rpow_le hε ht₀ hL)
    (by positivity)).trans_eq ?_
  ring

/-- The estimate (26) of `∫ f K₂` away from `t₀`. -/
private lemma norm_setIntegral_kernelTwo_far_le {φ₁ φ₂ : ℝ → ℝ}
    (hd₁ : ∀ t, |deriv φ₁ t| ≤ 1 / 2) {x X h t₀ δ : ℝ} (hD0 : 0 < |φ₂ t₀ - φ₁ t₀|) :
    ‖∫ t in Icc x X ∩ {t | δ < |t - t₀|} ∩ {t | |φ₂ t₀ - φ₁ t₀| < |t - t₀|},
        (trapezoid x X h t : ℂ) * kernelTwo φ₁ φ₂ t₀ t‖ ≤ 4 := by
  set D := |φ₂ t₀ - φ₁ t₀| with hD
  set S := Icc x X ∩ {t | δ < |t - t₀|}
  have hgi : IntegrableOn (fun t ↦ D * (3 / 2) * (|t - t₀| ^ 2)⁻¹)
      (S ∩ {t | D < |t - t₀|}) := by
    have hco : IsCompact (Icc x X ∩ {t | D ≤ |t - t₀|}) :=
      isCompact_Icc.inter_right (isClosed_le continuous_const (by fun_prop))
    refine (ContinuousOn.integrableOn_compact hco ?_).mono_set
      (inter_subset_inter inter_subset_left fun t (ht : D < |t - t₀|) ↦ ht.le)
    refine continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun t ht ↦ ?_)
    exact pow_ne_zero 2 (hD0.trans_le ht.2).ne'
  have hm : MeasurableSet (S ∩ {t | D < |t - t₀|}) :=
    (measurableSet_truncated x X t₀ δ).inter
      (isOpen_lt continuous_const (by fun_prop)).measurableSet
  have hb : ∀ᵐ t ∂volume.restrict (S ∩ {t | D < |t - t₀|}),
      ‖(trapezoid x X h t : ℂ) * kernelTwo φ₁ φ₂ t₀ t‖ ≤
        D * (3 / 2) * (|t - t₀| ^ 2)⁻¹ := by
    filter_upwards [ae_restrict_mem hm] with t ht
    have hr : 0 < |t - t₀| := hD0.trans ht.2
    rw [norm_mul, norm_real, Real.norm_eq_abs]
    refine (mul_le_of_le_one_left (norm_nonneg _) (abs_trapezoid_le_one ..)).trans ?_
    rw [kernelTwo, norm_div, norm_mul, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs,
      ← hD, norm_mul, ← div_eq_mul_inv, sq]
    exact div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_left (norm_graphDeriv_le hd₁ t) hD0.le)
      (mul_pos hr hr) (mul_le_mul (abs_sub_le_norm_graphPt_sub φ₁ t t₀)
        (abs_sub_le_norm_graphPt_sub φ₂ t t₀) hr.le (norm_nonneg _))
  refine (norm_integral_le_of_norm_le hgi hb).trans ?_
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (setIntegral_inv_sq_le hD0) (by positivity)).trans ?_
  have : D * (3 / 2) * (2 / D) = 3 := by field_simp
  linarith

/-- **The estimates (24)–(31)** of the principal value `J(z₀)`: the truncated integrals
`∫_{|t - t₀| > δ} f(t) K(t, z₀) dt` are bounded by a constant that depends only on `ε`, `H` and on a
bound `L` for the length `X - x`, if `0 < |φ₂ - φ₁| ≤ h` on `[x, X]` (condition (30)). -/
theorem exists_norm_truncated_pairKernel_le (hε : 0 < ε) (L : ℝ) :
    ∃ C : ℝ, ∀ (φ₁ φ₂ : ℝ → ℝ) (x X h t₀ δ : ℝ), IsHolderC1 φ₁ ε H → IsHolderC1 φ₂ ε H →
      0 < h → 2 * h < X - x → X - x ≤ L →
      (∀ t ∈ Icc x X, φ₁ t ≠ φ₂ t ∧ |φ₂ t - φ₁ t| ≤ h) → t₀ ∈ Icc x X → 0 < δ →
      ‖∫ t in Icc x X ∩ {t | δ < |t - t₀|}, (trapezoid x X h t : ℂ) * pairKernel φ₁ φ₂ t₀ t‖ ≤ C :=
  by
  refine ⟨6 * H * L ^ ε / ε + 4 + (24 + (2 * Real.log (3 / 2) + 2 * π + 1)),
    fun φ₁ φ₂ x X h t₀ δ hφ₁ hφ₂ hh hx hL hsep ht₀ hδ ↦ ?_⟩
  have hH : 0 ≤ H := by
    have := (abs_nonneg _).trans (hφ₁.holder 0 1)
    simpa using this
  set S := Icc x X ∩ {t | δ < |t - t₀|}
  set D := |φ₂ t₀ - φ₁ t₀| with hD
  have hD0 : 0 < D := abs_pos.2 (sub_ne_zero.2 (hsep t₀ ht₀).1.symm)
  have hDh : D ≤ h := (hsep t₀ ht₀).2
  have hne : ∀ t, δ ≤ |t - t₀| → t ≠ t₀ := fun _ ↦ ne_of_le_abs_sub hδ
  set f : ℝ → ℂ := fun t ↦ (trapezoid x X h t : ℂ)
  set K₂ : ℝ → ℂ := kernelTwo φ₁ φ₂ t₀
  set K₁ : ℝ → ℂ := fun t ↦ pairKernel φ₁ φ₂ t₀ t - kernelTwo φ₁ φ₂ t₀ t
  have hfc : Continuous f := continuous_ofReal.comp (continuous_trapezoid x X h)
  have hc : ∀ φ : ℝ → ℝ, Continuous φ → ContinuousOn (fun t ↦ graphPt φ t - graphPt φ₁ t₀)
      (Icc x X ∩ {t | δ ≤ |t - t₀|}) := fun φ hφ ↦
    ((continuous_graphPt hφ).sub continuous_const).continuousOn
  have hc₁ := hc φ₁ hφ₁.contDiff.continuous
  have hc₂ := hc φ₂ hφ₂.contDiff.continuous
  have hK₂c : ContinuousOn K₂ (Icc x X ∩ {t | δ ≤ |t - t₀|}) :=
    (continuousOn_const.mul (continuous_graphDeriv hφ₁.contDiff).continuousOn).div
      (hc₁.mul hc₂) fun t ht ↦ mul_ne_zero (graphPt_sub_graphPt_ne (hne t ht.2))
        (graphPt_sub_graphPt_ne (hne t ht.2))
  have hKc : ContinuousOn (pairKernel φ₁ φ₂ t₀) (Icc x X ∩ {t | δ ≤ |t - t₀|}) :=
    (continuousOn_graphDeriv_div hφ₁.contDiff hδ x X).sub
      (continuousOn_graphDeriv_div hφ₂.contDiff hδ x X)
  have hi₁ : IntegrableOn (fun t ↦ f t * K₁ t) S :=
    integrableOn_truncated (hfc.continuousOn.mul (hKc.sub hK₂c))
  have hi₂ : IntegrableOn (fun t ↦ f t * K₂ t) S :=
    integrableOn_truncated (hfc.continuousOn.mul hK₂c)
  have e : ∫ t in S, f t * pairKernel φ₁ φ₂ t₀ t = (∫ t in S, f t * K₁ t) +
      ((∫ t in S ∩ {t | D < |t - t₀|}, f t * K₂ t) +
        ∫ t in S \ {t | D < |t - t₀|}, f t * K₂ t) := by
    have hm : MeasurableSet {t : ℝ | D < |t - t₀|} :=
      (isOpen_lt continuous_const (by fun_prop)).measurableSet
    rw [integral_inter_add_sdiff hm hi₂, ← integral_add hi₁ hi₂]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    simp only [K₁]
    ring
  have h1 : ‖∫ t in S, f t * K₁ t‖ ≤ 6 * H * L ^ ε / ε :=
    norm_setIntegral_kernelOne_le hφ₁ hφ₂ hε hH (by linarith) hL ht₀ hδ
  have h2 : ‖∫ t in S ∩ {t | D < |t - t₀|}, f t * K₂ t‖ ≤ 4 :=
    norm_setIntegral_kernelTwo_far_le hφ₁.abs_deriv_le hD0
  have h3 : ‖∫ t in S \ {t | D < |t - t₀|}, f t * K₂ t‖ ≤
      24 + (2 * Real.log (3 / 2) + 2 * π + 1) := by
    have hset : S \ {t | D < |t - t₀|} =
        Icc (max x (t₀ - D)) (min X (t₀ + D)) ∩ {t | δ < |t - t₀|} := by
      ext t
      simp only [S, Set.mem_sdiff, mem_inter_iff, mem_Icc, mem_ofPred_eq, not_lt, max_le_iff,
        le_min_iff, abs_le (b := D)]
      constructor
      · rintro ⟨⟨⟨a, b⟩, c⟩, d, e⟩
        exact ⟨⟨⟨a, by linarith⟩, b, by linarith⟩, c⟩
      · rintro ⟨⟨⟨a, d⟩, b, e⟩, c⟩
        exact ⟨⟨⟨a, b⟩, c⟩, by linarith, by linarith⟩
    rw [hset]
    exact norm_setIntegral_kernelTwo_near_le hφ₁.contDiff hφ₁.abs_deriv_le hφ₂.contDiff
      hφ₂.abs_deriv_le hh hx ht₀ hD hD0 hDh hδ
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have h4 := norm_add_le (∫ t in S ∩ {t | D < |t - t₀|}, f t * K₂ t)
    (∫ t in S \ {t | D < |t - t₀|}, f t * K₂ t)
  linarith

end SepSing
