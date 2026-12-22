/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module


public import AnalysisToolkit.Complex.CauchyTransform
public import SeparationOfSingularities.Corridor
import AnalysisToolkit.Complex.Polar
import TauCeti.Analysis.Calculus.Rademacher
import SeparationOfSingularities.Localization
import SeparationOfSingularities.Reduction

/-!
# An explicit solution for transversal sets (Section 1.6)

For `ρ = f ∂̄χ` with `χ = χ₀ χ₁`, where `χ₀` is the cutoff of the sector `kξ ≤ η ≤ (1 + μ)kξ`, the
function `u = C^ρ - a` is a bounded solution of `∂̄u = ρ` in `ℂ⁺`, where
`C^ρ(ζ) = (1/π) ∫ ρ(z) / (ζ - z) dA(z)` and `a(ζ) = (1/π) ∫ (z̄/z) ρ(z) / (ζ - z̄) dA(z)`.
(The paper prints `C^ρ = -(1/π) ρ ⋆ (1/z)`; the sign must be `+`.)

The estimates (10)–(13) are written for a general "reflected point" `s(z)` in place of `z̄`, with
`|s(z)| = |z|` and `|ζ - s(z)| ≥ c (|ζ| + |z|)`. The general form gives the transversal pairs of
[HN01] in `SeparationOfSingularities.Transversal`.

## Main results

* `exists_lintegral_sector_kernel_le`: the estimates (10)–(13).
* `isWeakDbarSol_sectorSolution`, `exists_norm_sectorSolution_le`: `C^ρ - a` is a bounded solution,
  for a general reflected point.
* `sectorSolution_spec`: the bounded solution of Section 1.6.
-/

@[expose] public noncomputable section

open Complex Set MeasureTheory Metric Filter Topology UpperHalfPlane AnalysisToolkit
open scoped ENNReal ComplexConjugate Real

namespace SepSing

/-- The correction `a(ζ) = (1/π) ∫ (s(z)/z) ρ(z) / (ζ - s(z)) dA(z)`. In Section 1.6 `s(z) = z̄`. -/
def sectorCorrection (s ρ : ℂ → ℂ) (ζ : ℂ) : ℂ :=
  (π : ℂ)⁻¹ * ∫ z, s z / z * (ρ z / (ζ - s z))

/-- The solution `u = C^ρ - a` of Section 1.6. -/
def sectorSolution (s ρ : ℂ → ℂ) (ζ : ℂ) : ℂ :=
  TauCeti.cauchyTransform ρ ζ - sectorCorrection s ρ ζ

variable {s ρ : ℂ → ℂ} {O : Set ℂ} {C R c : ℝ}

/-- A measurable function with `|ρ(z)| ≤ A / |z|` and bounded support is integrable. -/
theorem integrable_of_norm_le_div_norm {A : ℝ} (hρ : AEStronglyMeasurable ρ volume)
    (h : ∀ z, ‖ρ z‖ ≤ A / ‖z‖) (hs : Function.support ρ ⊆ closedBall 0 R) : Integrable ρ := by
  have hk : IntegrableOn (fun z : ℂ ↦ ‖(0 - z)⁻¹‖) (closedBall 0 R) :=
    ((locallyIntegrable_sub_inv 0).integrableOn_isCompact (isCompact_closedBall 0 R)).norm
  have hk' : IntegrableOn ρ (closedBall 0 R) := by
    refine Integrable.mono' (hk.const_mul A) hρ.restrict (.of_forall fun z ↦ ?_)
    rw [zero_sub, inv_neg, norm_neg, norm_inv, ← div_eq_mul_inv]
    exact h z
  exact hk'.integrable_of_forall_notMem_eq_zero fun z hz ↦ by_contra fun h ↦ hz (hs h)

/-- `∫ dA(z) / |z - a|` over the disc of radius `r` centred at `a` is `2πr`. -/
private lemma setLIntegral_ball_one_div_norm_sub (a : ℂ) (r : ℝ) :
    ∫⁻ z in ball a r, ENNReal.ofReal (1 / ‖z - a‖) = ENNReal.ofReal (2 * π * r) := by
  rw [setLIntegral_ball_comp_norm_sub a r (F := fun s ↦ ENNReal.ofReal (1 / s)) (by fun_prop),
    setLIntegral_congr_fun (g := fun _ ↦ 1) measurableSet_Ioo fun s hs ↦ by
    rw [← ENNReal.ofReal_mul hs.1.le, mul_one_div_cancel hs.1.ne', ENNReal.ofReal_one],
    setLIntegral_one, Real.volume_Ioo, sub_zero, ← ENNReal.ofReal_mul (by positivity)]

/-- `∫ dA(z) / |z - a|³` outside the disc of radius `r` centred at `a` is at most `2π / r`. -/
private lemma setLIntegral_compl_ball_one_div_norm_sub_pow (a : ℂ) {r : ℝ} (hr : 0 < r) :
    ∫⁻ z in (ball a r)ᶜ, ENNReal.ofReal (1 / ‖z - a‖ ^ 3) = ENNReal.ofReal (2 * π / r) := by
  have h : (ball a r)ᶜ.indicator (fun z ↦ ENNReal.ofReal (1 / ‖z - a‖ ^ 3)) =
      fun z ↦ (Ici r).indicator (fun s ↦ ENNReal.ofReal (1 / s ^ 3)) ‖z - a‖ := by
    ext z
    by_cases hz : r ≤ ‖z - a‖ <;> simp [indicator, dist_eq_norm, hz]
  have h' : (fun s ↦ ENNReal.ofReal s * (Ici r).indicator (fun s ↦ ENNReal.ofReal (1 / s ^ 3)) s) =
      (Ici r).indicator fun s ↦ ENNReal.ofReal s * ENNReal.ofReal (1 / s ^ 3) := by
    ext s
    exact (indicator_mul_right (Ici r) (fun s ↦ ENNReal.ofReal s)
      (fun s ↦ ENNReal.ofReal (1 / s ^ 3))).symm
  have hI : ∫⁻ s in Ici r, ENNReal.ofReal s * ENNReal.ofReal (1 / s ^ 3) =
      ENNReal.ofReal (1 / r) := by
    have e : EqOn (fun s ↦ ENNReal.ofReal s * ENNReal.ofReal (1 / s ^ 3))
        (fun s ↦ ENNReal.ofReal (s ^ (-2 : ℝ))) (Ioi r) := fun s hs ↦ by
      have hs0 : 0 < s := hr.trans hs
      simp only
      rw [← ENNReal.ofReal_mul hs0.le, Real.rpow_neg hs0.le, Real.rpow_two]
      congr 1
      field_simp
    rw [setLIntegral_congr Ioi_ae_eq_Ici.symm, setLIntegral_congr_fun measurableSet_Ioi e,
      ← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt (by norm_num) hr)
        ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun s hs ↦
          Real.rpow_nonneg (hr.trans hs).le _)),
      integral_Ioi_rpow_of_lt (by norm_num) hr]
    norm_num [Real.rpow_neg_one]
  rw [← lintegral_indicator measurableSet_ball.compl, h,
    lintegral_comp_norm_sub a (F := (Ici r).indicator fun s ↦ ENNReal.ofReal (1 / s ^ 3))
      ((by fun_prop : Measurable fun s : ℝ ↦ ENNReal.ofReal (1 / s ^ 3)).indicator
        measurableSet_Ici), h',
    setLIntegral_indicator measurableSet_Ici,
    inter_eq_left.2 (Ici_subset_Ioi.2 hr), hI,
    ← ENNReal.ofReal_mul (by positivity), mul_one_div]

/-- The integral II of the paper, by Hölder's inequality. -/
private lemma setLIntegral_sector_kernel_II (ζ : ℂ) {r : ℝ} (hr : 0 < r) :
    ∫⁻ z in (ball ζ r)ᶜ ∩ (ball 0 r)ᶜ, ENNReal.ofReal (1 / ‖z‖) *
      ENNReal.ofReal (1 / ‖z - ζ‖ ^ 2) ≤ ENNReal.ofReal (2 * π / r) := by
  have hpq : Real.HolderConjugate 3 (3 / 2) := Real.holderConjugate_iff.2 (by norm_num)
  refine (ENNReal.lintegral_mul_le_Lp_mul_Lq _ hpq (by fun_prop) (by fun_prop)).trans ?_
  have h1 : ∫⁻ z in (ball ζ r)ᶜ ∩ (ball 0 r)ᶜ, ENNReal.ofReal (1 / ‖z‖) ^ (3 : ℝ) ≤
      ENNReal.ofReal (2 * π / r) := by
    refine (lintegral_mono_set inter_subset_right).trans_eq ?_
    rw [← setLIntegral_compl_ball_one_div_norm_sub_pow 0 hr]
    refine lintegral_congr fun z ↦ ?_
    rw [sub_zero, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
    norm_num
  have h2 : ∫⁻ z in (ball ζ r)ᶜ ∩ (ball 0 r)ᶜ, ENNReal.ofReal (1 / ‖z - ζ‖ ^ 2) ^ (3 / 2 : ℝ) ≤
      ENNReal.ofReal (2 * π / r) := by
    refine (lintegral_mono_set inter_subset_left).trans_eq ?_
    rw [← setLIntegral_compl_ball_one_div_norm_sub_pow ζ hr]
    refine lintegral_congr fun z ↦ ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      Real.div_rpow zero_le_one (by positivity), Real.one_rpow, ← Real.rpow_natCast_mul
      (norm_nonneg _)]
    norm_num
  calc _ ≤ ENNReal.ofReal (2 * π / r) ^ (1 / 3 : ℝ) *
        ENNReal.ofReal (2 * π / r) ^ (1 / (3 / 2) : ℝ) := by gcongr
    _ = ENNReal.ofReal (2 * π / r) := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
      norm_num

/-- The integrals I and III of the paper: `F ≤ A / |z - p|` on a part of a disc centred at `p`. -/
private lemma setLIntegral_le_of_le_div_norm_sub {F : ℂ → ℝ≥0∞} {s : Set ℂ} {p : ℂ} {A r : ℝ}
    (hA : 0 ≤ A) (hs : MeasurableSet s) (hsub : s ⊆ ball p r)
    (h : ∀ z ∈ s, F z ≤ ENNReal.ofReal A * ENNReal.ofReal (1 / ‖z - p‖)) :
    ∫⁻ z in s, F z ≤ ENNReal.ofReal (A * (2 * π * r)) := by
  refine (setLIntegral_mono' hs h).trans ((lintegral_mono_set hsub).trans_eq ?_)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, setLIntegral_ball_one_div_norm_sub,
    ← ENNReal.ofReal_mul hA]

/-- **The estimates (10)–(13).** `∫ dA(z) / (|z| |ζ - z| (|ζ| + |z|)) ≤ K / |ζ|`. The
proof splits the plane in the sets I, II, III of the paper and uses Hölder's inequality in II. -/
theorem exists_lintegral_sector_kernel_le :
    ∃ K : ℝ, ∀ ζ : ℂ, ζ ≠ 0 →
      ∫⁻ z : ℂ, ENNReal.ofReal (1 / (‖z‖ * ‖ζ - z‖ * (‖ζ‖ + ‖z‖))) ≤
        ENNReal.ofReal (K / ‖ζ‖) := by
  refine ⟨8 * π, fun ζ hζ ↦ ?_⟩
  have hn : 0 < ‖ζ‖ := norm_pos_iff.2 hζ
  set r := ‖ζ‖ / 2 with hr_def
  have hr : 0 < r := by positivity
  set F : ℂ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (1 / (‖z‖ * ‖ζ - z‖ * (‖ζ‖ + ‖z‖))) with hF
  set a : ℝ := 2 / ‖ζ‖ ^ 2 with ha
  have hI : ∫⁻ z in ball ζ r, F z ≤ ENNReal.ofReal (2 * π / ‖ζ‖) := by
    have h : ∀ z ∈ ball ζ r, F z ≤ ENNReal.ofReal a * ENNReal.ofReal (1 / ‖z - ζ‖) := by
      intro z hz
      rw [mem_ball_iff_norm] at hz
      rcases eq_or_ne z ζ with rfl | hne
      · simp [hF]
      have hd : 0 < ‖z - ζ‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
      have hzn : r ≤ ‖z‖ := by
        have := norm_sub_norm_le ζ z
        rw [norm_sub_rev] at this
        linarith [hr_def]
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [norm_sub_rev ζ z, show a * (1 / ‖z - ζ‖) = 1 / (r * ‖z - ζ‖ * ‖ζ‖) by
        rw [ha, hr_def]; field_simp]
      gcongr
      exact le_add_of_nonneg_right (norm_nonneg z)
    refine (setLIntegral_le_of_le_div_norm_sub (by positivity) measurableSet_ball
      Subset.rfl h).trans_eq (congrArg _ ?_)
    rw [ha, hr_def]; field_simp
  have hIII : ∫⁻ z in (ball ζ r)ᶜ ∩ ball 0 r, F z ≤ ENNReal.ofReal (2 * π / ‖ζ‖) := by
    have h : ∀ z ∈ (ball ζ r)ᶜ ∩ ball 0 r, F z ≤
        ENNReal.ofReal a * ENNReal.ofReal (1 / ‖z - 0‖) := by
      rintro z ⟨hz, -⟩
      rw [mem_compl_iff, mem_ball_iff_norm, not_lt, norm_sub_rev] at hz
      rw [sub_zero]
      rcases eq_or_ne z 0 with rfl | hne
      · simp [hF]
      have : 0 < ‖z‖ := norm_pos_iff.2 hne
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [show a * (1 / ‖z‖) = 1 / (‖z‖ * r * ‖ζ‖) by rw [ha, hr_def]; field_simp]
      gcongr
      exact le_add_of_nonneg_right (norm_nonneg z)
    refine (setLIntegral_le_of_le_div_norm_sub (by positivity)
      (measurableSet_ball.compl.inter measurableSet_ball) inter_subset_right h).trans_eq
      (congrArg _ ?_)
    rw [ha, hr_def]; field_simp
  have hII : ∫⁻ z in (ball ζ r)ᶜ ∩ (ball 0 r)ᶜ, F z ≤ ENNReal.ofReal (4 * π / ‖ζ‖) := by
    have h : ∀ z ∈ (ball ζ r)ᶜ ∩ (ball 0 r)ᶜ, F z ≤
        ENNReal.ofReal (1 / ‖z‖) * ENNReal.ofReal (1 / ‖z - ζ‖ ^ 2) := by
      rintro z ⟨hz, hz0⟩
      rw [mem_compl_iff, mem_ball_iff_norm, not_lt] at hz
      rw [mem_compl_iff, mem_ball_zero_iff, not_lt] at hz0
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hd : 0 < ‖z - ζ‖ := hr.trans_le hz
      have hzn : 0 < ‖z‖ := hr.trans_le hz0
      rw [norm_sub_rev ζ z, one_div_mul_one_div, pow_two, ← mul_assoc]
      gcongr
      rw [add_comm]
      exact norm_sub_le z ζ
    refine (setLIntegral_mono' (measurableSet_ball.compl.inter measurableSet_ball.compl) h).trans
      ((setLIntegral_sector_kernel_II ζ hr).trans_eq ?_)
    congr 1
    rw [hr_def]; field_simp; ring
  have hsplit : ∫⁻ z, F z = (∫⁻ z in ball ζ r, F z) +
      ((∫⁻ z in (ball ζ r)ᶜ ∩ ball 0 r, F z) + ∫⁻ z in (ball ζ r)ᶜ ∩ (ball 0 r)ᶜ, F z) := by
    rw [← lintegral_add_compl F (measurableSet_ball (x := ζ) (ε := r)),
      ← lintegral_inter_add_sdiff (μ := volume) F (ball ζ r)ᶜ
        (measurableSet_ball (x := 0) (ε := r))]
    rfl
  rw [hsplit]
  refine (add_le_add hI (add_le_add hIII hII)).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

/-- The integrand of the Cauchy transform is integrable at `ζ ≠ 0` if `|ρ(z)| ≤ C / |z|`. -/
private lemma integrable_sub_inv_mul (hρ : Integrable ρ) (hC : ∀ᵐ z, ‖ρ z‖ ≤ C / ‖z‖) {ζ : ℂ}
    (hζ : ζ ≠ 0) : Integrable fun z ↦ (ζ - z)⁻¹ * ρ z := by
  have : 0 < ‖ζ‖ := norm_pos_iff.2 hζ
  have hC0 : 0 ≤ C := by
    have hne : ∀ᵐ z : ℂ, z ≠ 0 := Measure.ae_ne volume 0
    obtain ⟨z, hz, hz0⟩ := (hC.and hne).exists
    have := (le_div_iff₀ (norm_pos_iff.2 hz0)).1 hz
    exact (by positivity : (0 : ℝ) ≤ ‖ρ z‖ * ‖z‖).trans this
  have hk₀ : IntegrableOn (fun z : ℂ ↦ ‖(ζ - z)⁻¹‖) (closedBall ζ (‖ζ‖ / 2)) :=
    ((locallyIntegrable_sub_inv ζ).integrableOn_isCompact
      (isCompact_closedBall ζ (‖ζ‖ / 2))).norm
  have hk : Integrable ((closedBall ζ (‖ζ‖ / 2)).indicator fun z ↦ ‖(ζ - z)⁻¹‖) :=
    hk₀.integrable_indicator measurableSet_closedBall
  refine ((hk.const_mul (2 * C / ‖ζ‖)).add (hρ.norm.const_mul (2 / ‖ζ‖))).mono'
    ((by fun_prop : Measurable fun z : ℂ ↦ (ζ - z)⁻¹).aestronglyMeasurable.mul hρ.1) ?_
  filter_upwards [hC] with z hz
  rw [norm_mul, Pi.add_apply]
  by_cases h : z ∈ closedBall ζ (‖ζ‖ / 2)
  · rw [indicator_of_mem h, norm_inv]
    rw [mem_closedBall_iff_norm, norm_sub_rev] at h
    have hzn : ‖ζ‖ / 2 ≤ ‖z‖ := by
      have := norm_sub_norm_le ζ z
      linarith
    have h1 : ‖ρ z‖ ≤ 2 * C / ‖ζ‖ := by
      refine hz.trans ((div_le_div_of_nonneg_left hC0 (by positivity) hzn).trans_eq ?_)
      field_simp
    calc ‖ζ - z‖⁻¹ * ‖ρ z‖ ≤ ‖ζ - z‖⁻¹ * (2 * C / ‖ζ‖) := by gcongr
      _ = 2 * C / ‖ζ‖ * ‖ζ - z‖⁻¹ := mul_comm _ _
      _ ≤ _ := le_add_of_nonneg_right (by positivity)
  · rw [indicator_of_notMem h, mul_zero, zero_add, norm_inv]
    rw [mem_closedBall_iff_norm, not_le, norm_sub_rev] at h
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [← inv_div]
    exact inv_anti₀ (by positivity) h.le

/-- The quotient `s(z)/z` has modulus at most `1`. -/
private lemma norm_reflected_div_le (hsn : ∀ z, ‖s z‖ = ‖z‖) (z : ℂ) : ‖s z / z‖ ≤ 1 := by
  rw [norm_div, hsn]
  exact div_self_le_one _

/-- The integrand of the correction is integrable if `ζ` stays away from the reflected points. -/
private lemma integrable_correction (hs : Measurable s) (hsn : ∀ z, ‖s z‖ = ‖z‖)
    (hρ : Integrable ρ) {ζ : ℂ} {d : ℝ} (hd : 0 < d) (h : ∀ᵐ z, ρ z ≠ 0 → d ≤ ‖ζ - s z‖) :
    Integrable fun z ↦ s z / z * (ρ z / (ζ - s z)) := by
  refine (hρ.norm.div_const d).mono' ((hs.div measurable_id).aestronglyMeasurable.mul
    (hρ.1.aemeasurable.div (measurable_const.sub hs).aemeasurable).aestronglyMeasurable) ?_
  filter_upwards [h] with z hz
  rw [norm_mul, norm_div (ρ z)]
  by_cases h0 : ρ z = 0
  · simp [h0]
  refine (mul_le_of_le_one_left (by positivity) (norm_reflected_div_le hsn z)).trans ?_
  exact div_le_div_of_nonneg_left (norm_nonneg _) hd (hz h0)

/-- The correction is holomorphic near a point whose neighbourhood stays away from the reflected
points. -/
private lemma differentiableAt_sectorCorrection (hs : Measurable s) (hsn : ∀ z, ‖s z‖ = ‖z‖)
    (hρ : Integrable ρ) {ζ₀ : ℂ} {U : Set ℂ} (hU : U ∈ 𝓝 ζ₀) {d : ℝ} (hd : 0 < d)
    (h : ∀ᵐ z, ∀ ζ ∈ U, ρ z ≠ 0 → d ≤ ‖ζ - s z‖) :
    DifferentiableAt ℂ (sectorCorrection s ρ) ζ₀ := by
  have hζ₀ : ζ₀ ∈ U := mem_of_mem_nhds hU
  have hint (ζ : ℂ) (hζ : ζ ∈ U) : Integrable fun z ↦ s z / z * (ρ z / (ζ - s z)) :=
    integrable_correction hs hsn hρ hd (h.mono fun z hz ↦ hz ζ hζ)
  have hF' : AEStronglyMeasurable (fun z ↦ s z / z * (-ρ z / (ζ₀ - s z) ^ 2)) volume :=
    (hs.div measurable_id).aestronglyMeasurable.mul
      (hρ.1.aemeasurable.neg.div
        ((measurable_const.sub hs).pow_const 2).aemeasurable).aestronglyMeasurable
  have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℂ) (μ := volume)
    (F := fun ζ z ↦ s z / z * (ρ z / (ζ - s z)))
    (F' := fun ζ z ↦ s z / z * (-ρ z / (ζ - s z) ^ 2)) (bound := fun z ↦ ‖ρ z‖ / d ^ 2)
    hU (eventually_of_mem hU fun ζ hζ ↦ (hint ζ hζ).1) (hint ζ₀ hζ₀) hF' ?_
    (hρ.norm.div_const _) ?_).2
  · exact (key.differentiableAt.const_mul _)
  · filter_upwards [h] with z hz ζ hζ
    rw [norm_mul, norm_div (-ρ z), norm_neg, norm_pow]
    by_cases h0 : ρ z = 0
    · simp [h0]
    refine (mul_le_of_le_one_left (by positivity) (norm_reflected_div_le hsn z)).trans ?_
    exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
      (pow_le_pow_left₀ hd.le (hz ζ hζ h0) 2)
  · filter_upwards [h] with z hz ζ hζ
    by_cases h0 : ρ z = 0
    · simpa [h0] using hasDerivAt_const ζ (0 : ℂ)
    have hne : ζ - s z ≠ 0 := norm_pos_iff.1 (hd.trans_le (hz ζ hζ h0))
    have := ((hasDerivAt_const ζ (ρ z)).fun_div ((hasDerivAt_id ζ).sub_const (s z)) hne).const_mul
      (s z / z)
    simpa using this

/-- `u = C^ρ - a` solves `∂̄u = ρ` in an open set where the correction `a` is holomorphic. -/
private lemma isWeakDbarSol_sectorSolution_of_differentiableOn (hO : IsOpen O) (hρ : Integrable ρ)
    (h : DifferentiableOn ℂ (sectorCorrection s ρ) O) :
    IsWeakDbarSol O (sectorSolution s ρ) ρ := by
  have := (isWeakDbarSol_cauchyTransform hρ O).sub (h.isWeakDbarSol_zero hO)
  rwa [sub_zero] at this

/-- The function `u = C^ρ - a` solves `∂̄u = ρ` in the open set `O`, if `ρ` is integrable and the
reflected points stay away from `O`. -/
theorem isWeakDbarSol_sectorSolution (hO : IsOpen O) (h0 : (0 : ℂ) ∉ O) (hs : Measurable s)
    (hsn : ∀ z, ‖s z‖ = ‖z‖) (hρ : Integrable ρ) (hc : 0 < c)
    (h : ∀ ζ ∈ O, ∀ᵐ z, ρ z ≠ 0 → c * ‖ζ‖ ≤ ‖ζ - s z‖) :
    IsWeakDbarSol O (sectorSolution s ρ) ρ := by
  -- one null set for all the points of `O`
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense O
  have hD : ∀ᵐ z, ∀ ζ ∈ D, ρ z ≠ 0 → c * ‖(ζ : ℂ)‖ ≤ ‖(ζ : ℂ) - s z‖ :=
    (ae_ball_iff hDc).2 fun ζ _ ↦ h ζ ζ.property
  have hall : ∀ᵐ z, ∀ ζ ∈ O, ρ z ≠ 0 → c * ‖ζ‖ ≤ ‖ζ - s z‖ := by
    filter_upwards [hD] with z hz ζ hζ h0'
    have hcl : IsClosed {w : O | c * ‖(w : ℂ)‖ ≤ ‖(w : ℂ) - s z‖} :=
      isClosed_le (by fun_prop) (by fun_prop)
    exact hcl.closure_subset_iff.2 (fun w hw ↦ hz w hw h0') (hDd ⟨ζ, hζ⟩)
  refine isWeakDbarSol_sectorSolution_of_differentiableOn hO hρ fun ζ₀ hζ₀ ↦ ?_
  refine DifferentiableAt.differentiableWithinAt ?_
  have hn : 0 < ‖ζ₀‖ := norm_pos_iff.2 fun h ↦ h0 (h ▸ hζ₀)
  refine differentiableAt_sectorCorrection hs hsn hρ (U := O ∩ ball ζ₀ (‖ζ₀‖ / 2))
    (inter_mem (hO.mem_nhds hζ₀) (ball_mem_nhds _ (by positivity)))
    (d := c * (‖ζ₀‖ / 2)) (by positivity) ?_
  filter_upwards [hall] with z hz ζ hζ h0'
  refine le_trans ?_ (hz ζ hζ.1 h0')
  have h1 := hζ.2
  rw [mem_ball_iff_norm] at h1
  have h2 := norm_sub_norm_le ζ₀ ζ
  rw [norm_sub_rev] at h2
  exact mul_le_mul_of_nonneg_left (by linarith) hc.le

/-- **The bound of Section 1.6**, for a general reflected point: if `|ρ(z)| ≤ C / |z|` and
`|ζ - s(z)| ≥ c (|ζ| + |z|)` where `ρ(z) ≠ 0`, for `ζ ∈ O`, then `C^ρ - a` is bounded in `O`. -/
theorem exists_norm_sectorSolution_le (hs : Measurable s) (hsn : ∀ z, ‖s z‖ = ‖z‖)
    (hρ : Integrable ρ) (hC : ∀ᵐ z, ‖ρ z‖ ≤ C / ‖z‖) (hc : 0 < c)
    (h : ∀ ζ ∈ O, ∀ᵐ z, ρ z ≠ 0 → c * (‖ζ‖ + ‖z‖) ≤ ‖ζ - s z‖) :
    ∃ M : ℝ, ∀ ζ ∈ O, ‖sectorSolution s ρ ζ‖ ≤ M := by
  obtain ⟨K, hK⟩ := exists_lintegral_sector_kernel_le
  set L := max K 0 with hL
  refine ⟨π⁻¹ * (2 * |C| / c * L), fun ζ hζ ↦ ?_⟩
  have hu : sectorSolution s ρ ζ = (π : ℂ)⁻¹ * (∫ z, (ζ - z)⁻¹ * ρ z) -
      (π : ℂ)⁻¹ * ∫ z, s z / z * (ρ z / (ζ - s z)) := by
    rw [sectorSolution, sectorCorrection, TauCeti.cauchyTransform_apply]
    simp only [smul_eq_mul]
  rcases eq_or_ne ζ 0 with rfl | hζ0
  · have : ∫ z, s z / z * (ρ z / (0 - s z)) = ∫ z, (0 - z)⁻¹ * ρ z := by
      refine integral_congr_ae (.of_forall fun z ↦ ?_)
      rcases eq_or_ne z 0 with rfl | hz
      · simp
      have hsz : s z ≠ 0 := by
        rw [← norm_ne_zero_iff, hsn, norm_ne_zero_iff]; exact hz
      simp only [zero_sub, inv_neg]
      field_simp
    rw [hu, this, sub_self, norm_zero]
    positivity
  have hn : 0 < ‖ζ‖ := norm_pos_iff.2 hζ0
  have h1 := integrable_sub_inv_mul hρ hC hζ0
  have h2 : Integrable fun z ↦ s z / z * (ρ z / (ζ - s z)) := by
    refine integrable_correction hs hsn hρ (d := c * ‖ζ‖) (by positivity) ?_
    filter_upwards [h ζ hζ] with z hz h0
    exact le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg z)) hc.le)
      (hz h0)
  rw [hu, ← mul_sub, ← integral_sub h1 h2, norm_mul, norm_inv, norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]
  gcongr
  set A : ℝ := 2 * |C| * ‖ζ‖ / c with hA
  have hpt : ∀ᵐ z, ‖(ζ - z)⁻¹ * ρ z - s z / z * (ρ z / (ζ - s z))‖ₑ ≤
      ENNReal.ofReal A * ENNReal.ofReal (1 / (‖z‖ * ‖ζ - z‖ * (‖ζ‖ + ‖z‖))) := by
    have hne0 : ∀ᵐ z : ℂ, z ≠ 0 := Measure.ae_ne volume 0
    have hneζ : ∀ᵐ z : ℂ, z ≠ ζ := Measure.ae_ne volume ζ
    filter_upwards [hC, h ζ hζ, hne0, hneζ] with z hz hz' hz0 hzζ
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases h0 : ρ z = 0
    · simp only [h0, mul_zero, zero_div, sub_zero, norm_zero]
      positivity
    have : 0 < ‖z‖ := norm_pos_iff.2 hz0
    have hd1 : 0 < ‖ζ - z‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hzζ))
    have hd2 := hz' h0
    have hpos : 0 < c * (‖ζ‖ + ‖z‖) := by positivity
    have hne2 : ζ - s z ≠ 0 := norm_pos_iff.1 (hpos.trans_le hd2)
    have hne1 : ζ - z ≠ 0 := norm_pos_iff.1 hd1
    have e : (ζ - z)⁻¹ * ρ z - s z / z * (ρ z / (ζ - s z)) =
        ρ z * (ζ * (z - s z)) / (z * (ζ - z) * (ζ - s z)) := by
      field_simp
      ring
    have hzs : ‖z - s z‖ ≤ 2 * ‖z‖ := by
      refine (norm_sub_le _ _).trans_eq ?_
      rw [hsn, two_mul]
    have hρz : ‖ρ z‖ ≤ |C| / ‖z‖ :=
      hz.trans (div_le_div_of_nonneg_right (le_abs_self C) (norm_nonneg _))
    rw [e, norm_div, norm_mul, norm_mul, norm_mul, norm_mul]
    calc ‖ρ z‖ * (‖ζ‖ * ‖z - s z‖) / (‖z‖ * ‖ζ - z‖ * ‖ζ - s z‖)
        ≤ |C| / ‖z‖ * (‖ζ‖ * (2 * ‖z‖)) / (‖z‖ * ‖ζ - z‖ * (c * (‖ζ‖ + ‖z‖))) := by gcongr
      _ = A * (1 / (‖z‖ * ‖ζ - z‖ * (‖ζ‖ + ‖z‖))) := by
        rw [hA]; field_simp
  have hle : ‖∫ z, ((ζ - z)⁻¹ * ρ z - s z / z * (ρ z / (ζ - s z)))‖ₑ ≤
      ENNReal.ofReal (2 * |C| / c * L) := by
    refine (eNorm_integral_le_lintegral_eNorm _).trans ((lintegral_mono_ae hpt).trans ?_)
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right ((hK ζ hζ0).trans (ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right (le_max_left K 0) hn.le))) _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← hL, hA]
    congr 1
    field_simp
  rw [← ofReal_norm] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hle

/-- `C^ρ - a` only depends on the almost everywhere class of `ρ`. -/
private lemma sectorSolution_congr_ae {ρ' : ℂ → ℂ} (h : ρ =ᵐ[volume] ρ') (s : ℂ → ℂ) (ζ : ℂ) :
    sectorSolution s ρ ζ = sectorSolution s ρ' ζ := by
  unfold sectorSolution sectorCorrection
  rw [TauCeti.cauchyTransform_apply, TauCeti.cauchyTransform_apply]
  congr 2
  · exact integral_congr_ae (h.mono fun z hz ↦ by simp only [hz])
  · exact integral_congr_ae (h.mono fun z hz ↦ by simp only [hz])

/-- `C^ρ - a` is additive in `ρ` where all the integrals converge. -/
private lemma sectorSolution_add {ρ₁ ρ₂ s : ℂ → ℂ} {ζ : ℂ}
    (h₁ : Integrable fun z ↦ (ζ - z)⁻¹ * ρ₁ z) (h₂ : Integrable fun z ↦ (ζ - z)⁻¹ * ρ₂ z)
    (k₁ : Integrable fun z ↦ s z / z * (ρ₁ z / (ζ - s z)))
    (k₂ : Integrable fun z ↦ s z / z * (ρ₂ z / (ζ - s z))) :
    sectorSolution s (ρ₁ + ρ₂) ζ = sectorSolution s ρ₁ ζ + sectorSolution s ρ₂ ζ := by
  unfold sectorSolution sectorCorrection
  simp only [TauCeti.cauchyTransform_apply, smul_eq_mul, Pi.add_apply, mul_add, add_div]
  rw [integral_add h₁ h₂, integral_add k₁ k₂]
  ring

/-- The part `ρ₁ = f χ₁ ∂̄χ₀` of `f ∂̄χ` lives in the sector and is `O(1/|z|)`. -/
private lemma norm_mul_dbar_corridor_le {k μ : ℝ} (hk : 0 < k) (hμ : 0 < μ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ z : ℂ, 0 < z.im →
      dbar (cplx (corridorCutoff (fun t ↦ k * max t 0) μ)) z ≠ 0 →
      ‖dbar (cplx (corridorCutoff (fun t ↦ k * max t 0) μ)) z‖ ≤ A / ‖z‖ ∧
        k / (1 + k) * ‖z‖ ≤ z.im := by
  set g : ℝ → ℝ := fun t ↦ k * max t 0 with hg
  have hg0 (t : ℝ) : 0 ≤ g t := mul_nonneg hk.le (le_max_right _ _)
  have hgL : LipschitzWith (‖k‖₊ * 1) g :=
    (lipschitzWith_smul k).comp (LipschitzWith.id.max_const 0)
  obtain ⟨C₀, hC₀⟩ := exists_norm_fderiv_corridorCutoff_mul_im_le hμ hg0 hgL
  refine ⟨|C₀| / 2 * ((1 + k) / k), by positivity, fun z hz hne ↦ ?_⟩
  have h2 := two_mul_norm_dbar_cplx (corridorCutoff g μ) z
  have hfd : fderiv ℝ (corridorCutoff g μ) z ≠ 0 := fun h ↦ hne (by
    rw [h, norm_zero] at h2
    exact norm_eq_zero.1 (by linarith))
  have hcor : g z.re ≤ z.im ∧ z.im ≤ (1 + μ) * g z.re := by
    constructor
    · by_contra h
      exact hfd (fderiv_corridorCutoff_eq_zero hμ hg0 hgL.continuous (.inl (not_le.1 h)))
    · by_contra h
      exact hfd (fderiv_corridorCutoff_eq_zero hμ hg0 hgL.continuous (.inr (not_le.1 h)))
  have hre : 0 < z.re := by
    by_contra h
    have : g z.re = 0 := by rw [hg]; simp [max_eq_right (not_lt.1 h)]
    rw [this, mul_zero] at hcor
    linarith [hcor.2]
  have hkre : k * z.re ≤ z.im := by simpa [hg, max_eq_left hre.le] using hcor.1
  have hn : ‖z‖ ≤ (1 + k) / k * z.im := by
    refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
    rw [abs_of_pos hre, abs_of_pos hz, div_mul_eq_mul_div, le_div_iff₀ hk]
    nlinarith
  have hzn : 0 < ‖z‖ := hz.trans_le (Complex.im_le_norm z)
  refine ⟨?_, ?_⟩
  · have h3 : ‖dbar (cplx (corridorCutoff g μ)) z‖ ≤ |C₀| / 2 / z.im := by
      rw [le_div_iff₀ hz]
      have := (hC₀ z hz).trans (le_abs_self C₀)
      rw [← h2] at this
      linarith
    refine h3.trans ?_
    rw [div_le_div_iff₀ hz hzn]
    calc |C₀| / 2 * ‖z‖ ≤ |C₀| / 2 * ((1 + k) / k * z.im) := by gcongr
      _ = |C₀| / 2 * ((1 + k) / k) * z.im := by ring
  · refine (mul_le_mul_of_nonneg_left hn (by positivity)).trans_eq ?_
    field_simp

/-- The bounded part `ρ₂` of Section 1.6: `C^ρ - a` is a bounded solution in `ℂ⁺`. -/
private lemma sectorSolution_conj_bounded_data {ρ : ℂ → ℂ} {M R : ℝ} (hρ : Integrable ρ)
    (hM : ∀ z, ‖ρ z‖ ≤ M) (hR : Function.support ρ ⊆ closedBall 0 R)
    (him : ∀ z, ρ z ≠ 0 → 0 < z.im) :
    IsWeakDbarSol upperHalfPlaneSet (sectorSolution conj ρ) ρ ∧
      ∃ B : ℝ, ∀ ζ ∈ upperHalfPlaneSet, ‖sectorSolution conj ρ ζ‖ ≤ B := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hsn (z : ℂ) : ‖conj z‖ = ‖z‖ := Complex.norm_conj z
  have hfar (ζ z : ℂ) (h : ρ z ≠ 0) : ζ.im ≤ ‖ζ - conj z‖ := by
    refine le_trans ?_ (Complex.im_le_norm _)
    rw [sub_im, conj_im]
    linarith [him z h]
  have hopen : IsOpen upperHalfPlaneSet := isOpen_upperHalfPlaneSet
  have hdiff : DifferentiableOn ℂ (sectorCorrection conj ρ) upperHalfPlaneSet := by
    intro ζ₀ (hζ₀ : 0 < ζ₀.im)
    refine (differentiableAt_sectorCorrection (s := conj) continuous_conj.measurable hsn hρ
      (U := {ζ : ℂ | ζ₀.im / 2 < ζ.im})
      ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds (half_lt_self hζ₀))
      (half_pos hζ₀) (.of_forall fun z ζ hζ h0 ↦ ?_)).differentiableWithinAt
    exact le_trans (le_of_lt hζ) (hfar ζ z h0)
  refine ⟨isWeakDbarSol_sectorSolution_of_differentiableOn hopen hρ hdiff, ?_⟩
  obtain ⟨C₁, hC₁⟩ := exists_norm_cauchyTransform_le (.of_forall hM) hR
  set V : ℝ≥0∞ := ENNReal.ofReal (2 * π) + volume (closedBall (0 : ℂ) R)
  have hVtop : V ≠ ∞ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, measure_closedBall_lt_top.ne⟩
  refine ⟨C₁ + π⁻¹ * (M * V.toReal), fun ζ _ ↦ ?_⟩
  refine (norm_sub_le _ _).trans (add_le_add (hC₁ ζ) ?_)
  rw [sectorCorrection, norm_mul, norm_inv, norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  gcongr
  have hle : ‖∫ z, conj z / z * (ρ z / (ζ - conj z))‖ₑ ≤ ENNReal.ofReal M * V := by
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    calc ∫⁻ z, ‖conj z / z * (ρ z / (ζ - conj z))‖ₑ
        ≤ ∫⁻ z in closedBall (0 : ℂ) R, ENNReal.ofReal M * ‖(z - conj ζ)⁻¹‖ₑ := by
          rw [← lintegral_indicator measurableSet_closedBall]
          refine lintegral_mono fun z ↦ ?_
          by_cases h0 : ρ z = 0
          · simp [h0]
          rw [indicator_of_mem (hR h0)]
          have hdist : ‖ζ - conj z‖ = ‖z - conj ζ‖ := by
            rw [← Complex.norm_conj, map_sub, Complex.conj_conj, norm_sub_rev]
          rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hM0]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [norm_mul, norm_div (ρ z), norm_inv, hdist, ← div_eq_mul_inv]
          exact (mul_le_of_le_one_left (by positivity)
            (norm_reflected_div_le hsn z)).trans (div_le_div_of_nonneg_right (hM z)
              (norm_nonneg _))
      _ ≤ ENNReal.ofReal M * V := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact mul_le_mul_right (TauCeti.setLIntegral_enorm_sub_inv_le _ _) _
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hVtop) hle
  rwa [toReal_eNorm, ENNReal.toReal_mul, ENNReal.toReal_ofReal hM0] at this

/-- The part `ρ₁` of Section 1.6, supported in a sector: `C^ρ - a` is a bounded solution. -/
private lemma sectorSolution_conj_sector_data {ρ : ℂ → ℂ} {C κ : ℝ} (hρ : Integrable ρ)
    (hC : ∀ z, ‖ρ z‖ ≤ C / ‖z‖) (hκ : 0 < κ) (hs : ∀ z, ρ z ≠ 0 → κ * ‖z‖ ≤ z.im) :
    IsWeakDbarSol upperHalfPlaneSet (sectorSolution conj ρ) ρ ∧
      ∃ B : ℝ, ∀ ζ ∈ upperHalfPlaneSet, ‖sectorSolution conj ρ ζ‖ ≤ B := by
  have hsn (z : ℂ) : ‖conj z‖ = ‖z‖ := Complex.norm_conj z
  set c := κ / (κ + 2) with hcdef
  have hc : 0 < c := by positivity
  have hfar : ∀ ζ ∈ upperHalfPlaneSet, ∀ z, ρ z ≠ 0 → c * (‖ζ‖ + ‖z‖) ≤ ‖ζ - conj z‖ := by
    intro ζ (hζ : 0 < ζ.im) z h0
    have h1 : κ * ‖z‖ ≤ ‖ζ - conj z‖ := by
      refine le_trans ?_ (Complex.im_le_norm _)
      rw [sub_im, conj_im]
      linarith [hs z h0]
    have h2 : ‖ζ‖ ≤ ‖ζ - conj z‖ + ‖z‖ := by
      have := norm_le_norm_sub_add ζ (conj z)
      rwa [hsn] at this
    rw [hcdef, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h2 hκ.le]
  refine ⟨?_, ?_⟩
  · refine isWeakDbarSol_sectorSolution (s := conj) isOpen_upperHalfPlaneSet
      (by simp [upperHalfPlaneSet]) continuous_conj.measurable hsn hρ hc fun ζ hζ ↦
      .of_forall fun z h0 ↦ ?_
    exact le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg z)) hc.le)
      (hfar ζ hζ z h0)
  · exact exists_norm_sectorSolution_le (s := conj) continuous_conj.measurable hsn hρ
      (.of_forall hC) hc fun ζ hζ ↦ .of_forall (hfar ζ hζ)

/-- The splitting `f ∂̄χ = f χ₁ ∂̄χ₀ + f χ₀ ∂̄χ₁`, almost everywhere in `ℂ⁺`. -/
private lemma indicator_mul_dbar_ae_eq {k μ : ℝ} (hk : 0 < k) (hμ : 0 < μ) {χ₁ : ℂ → ℝ}
    (hχ₁ : ContDiff ℝ 1 χ₁) (f : ℂ → ℂ) :
    let χ₀ := corridorCutoff (fun t ↦ k * max t 0) μ
    upperHalfPlaneSet.indicator (fun z ↦ f z * dbar (cplx fun w ↦ χ₀ w * χ₁ w) z)
      =ᵐ[volume] upperHalfPlaneSet.indicator (fun z ↦ f z * (χ₁ z * dbar (cplx χ₀) z)) +
        upperHalfPlaneSet.indicator fun z ↦ f z * (χ₀ z * dbar (cplx χ₁) z) := by
  intro χ₀
  have hg0 (t : ℝ) : 0 ≤ k * max t 0 := mul_nonneg hk.le (le_max_right _ _)
  have hgL : LipschitzWith (‖k‖₊ * 1) fun t : ℝ ↦ k * max t 0 :=
    (lipschitzWith_smul k).comp (LipschitzWith.id.max_const 0)
  have hd := LocallyLipschitzOn.ae_differentiableAt_of_mem (μ := volume)
    (locallyLipschitzOn_corridorCutoff hμ hg0 hgL) isOpen_upperHalfPlaneSet
  filter_upwards [hd] with z hz
  rw [Pi.add_apply]
  by_cases hzH : z ∈ upperHalfPlaneSet
  · have h0 : DifferentiableAt ℝ (cplx χ₀) z := ofRealCLM.differentiableAt.comp z (hz hzH)
    have h1 : DifferentiableAt ℝ (cplx χ₁) z :=
      ofRealCLM.differentiableAt.comp z (hχ₁.differentiable one_ne_zero z)
    have e : (cplx fun w ↦ χ₀ w * χ₁ w) = fun w ↦ cplx χ₀ w * cplx χ₁ w := by
      ext w
      exact ofReal_mul _ _
    simp only [indicator_of_mem hzH, e]
    rw [dbar_mul h0 h1, cplx_apply, cplx_apply]
    ring
  · simp only [indicator_of_notMem hzH, add_zero]

/-- The part `ρ₁ = f χ₁ ∂̄χ₀`: it is integrable, `O(1/|z|)`, and it lives in a sector. -/
private lemma integrable_sector_part {k μ : ℝ} (hk : 0 < k) (hμ : 0 < μ) {χ₁ : ℂ → ℝ}
    (hχ₁ : ContDiff ℝ 1 χ₁) (hc : HasCompactSupport χ₁) {f : ℂ → ℂ}
    (hf : AEStronglyMeasurable f (volume.restrict upperHalfPlaneSet)) {M₀ : ℝ}
    (hfb : ∀ z ∈ upperHalfPlaneSet, ‖f z‖ ≤ M₀) :
    let χ₀ := corridorCutoff (fun t ↦ k * max t 0) μ
    let ρ₁ := upperHalfPlaneSet.indicator fun z ↦ f z * (χ₁ z * dbar (cplx χ₀) z)
    Integrable ρ₁ ∧ (∃ C : ℝ, ∀ z, ‖ρ₁ z‖ ≤ C / ‖z‖) ∧
      ∀ z, ρ₁ z ≠ 0 → 0 < z.im ∧ k / (1 + k) * ‖z‖ ≤ z.im := by
  intro χ₀ ρ₁
  have hHm : MeasurableSet upperHalfPlaneSet := isOpen_upperHalfPlaneSet.measurableSet
  have hM0 : 0 ≤ M₀ := (norm_nonneg _).trans (hfb I (by simp [upperHalfPlaneSet]))
  obtain ⟨R, hR⟩ := hc.isBounded.subset_closedBall (0 : ℂ)
  have hfm : AEStronglyMeasurable (upperHalfPlaneSet.indicator f) volume :=
    (aestronglyMeasurable_indicator_iff hHm).2 hf
  have hm₁ : AEStronglyMeasurable ρ₁ volume := by
    have : ρ₁ = fun z ↦ upperHalfPlaneSet.indicator f z * (χ₁ z * dbar (cplx χ₀) z) := by
      ext z
      by_cases hz : z ∈ upperHalfPlaneSet <;> simp [ρ₁, hz]
    rw [this]
    exact hfm.mul (((continuous_ofReal.comp hχ₁.continuous).measurable.mul
      (measurable_dbar (cplx χ₀))).aestronglyMeasurable)
  have hsupp₁ : Function.support ρ₁ ⊆ closedBall 0 R := by
    intro z hz
    refine hR (subset_tsupport _ fun h ↦ hz ?_)
    simp [ρ₁, indicator_apply, h]
  obtain ⟨A, hA0, hA⟩ := norm_mul_dbar_corridor_le hk hμ
  obtain ⟨B₁, hB₁⟩ := hχ₁.continuous.bounded_above_of_compact_support hc
  have hB₁0 : 0 ≤ B₁ := (norm_nonneg _).trans (hB₁ 0)
  have h₁ne (z : ℂ) (h : ρ₁ z ≠ 0) : 0 < z.im ∧ dbar (cplx χ₀) z ≠ 0 := by
    have hz : z ∈ upperHalfPlaneSet := mem_of_indicator_ne_zero h
    simp only [ρ₁, indicator_of_mem hz] at h
    exact ⟨hz, right_ne_zero_of_mul (right_ne_zero_of_mul h)⟩
  have h₁b (z : ℂ) : ‖ρ₁ z‖ ≤ M₀ * (B₁ * A) / ‖z‖ := by
    by_cases h : ρ₁ z = 0
    · rw [h, norm_zero]; positivity
    have hz : z ∈ upperHalfPlaneSet := mem_of_indicator_ne_zero h
    obtain ⟨hzim, hd⟩ := h₁ne z h
    simp only [ρ₁, indicator_of_mem hz]
    rw [norm_mul, norm_mul, norm_real, mul_div_assoc, mul_div_assoc]
    gcongr
    exacts [hfb z hz, hB₁ z, (hA z hzim hd).1]
  have hint₁ := integrable_of_norm_le_div_norm hm₁ h₁b hsupp₁
  exact ⟨hint₁, ⟨_, h₁b⟩, fun z h ↦ ⟨(h₁ne z h).1, (hA z (h₁ne z h).1 (h₁ne z h).2).2⟩⟩

/-- The part `ρ₂ = f χ₀ ∂̄χ₁`: it is integrable, bounded, with bounded support in `ℂ⁺`. -/
private lemma integrable_bounded_part {k μ : ℝ} (hk : 0 < k) (hμ : 0 < μ) {χ₁ : ℂ → ℝ}
    (hχ₁ : ContDiff ℝ 1 χ₁) (hc : HasCompactSupport χ₁) {f : ℂ → ℂ}
    (hf : AEStronglyMeasurable f (volume.restrict upperHalfPlaneSet)) {M₀ : ℝ}
    (hfb : ∀ z ∈ upperHalfPlaneSet, ‖f z‖ ≤ M₀) :
    let χ₀ := corridorCutoff (fun t ↦ k * max t 0) μ
    let ρ₂ := upperHalfPlaneSet.indicator fun z ↦ f z * (χ₀ z * dbar (cplx χ₁) z)
    Integrable ρ₂ ∧ ∃ M R : ℝ, (∀ z, ‖ρ₂ z‖ ≤ M) ∧ Function.support ρ₂ ⊆ closedBall 0 R := by
  intro χ₀ ρ₂
  have hg0 (t : ℝ) : 0 ≤ k * max t 0 := mul_nonneg hk.le (le_max_right _ _)
  have hgL : LipschitzWith (‖k‖₊ * 1) fun t : ℝ ↦ k * max t 0 :=
    (lipschitzWith_smul k).comp (LipschitzWith.id.max_const 0)
  have hHm : MeasurableSet upperHalfPlaneSet := isOpen_upperHalfPlaneSet.measurableSet
  have hM0 : 0 ≤ M₀ := (norm_nonneg _).trans (hfb I (by simp [upperHalfPlaneSet]))
  obtain ⟨R, hR⟩ := hc.isBounded.subset_closedBall (0 : ℂ)
  have hfm : AEStronglyMeasurable (upperHalfPlaneSet.indicator f) volume :=
    (aestronglyMeasurable_indicator_iff hHm).2 hf
  have hχ₀m : AEStronglyMeasurable (upperHalfPlaneSet.indicator (cplx χ₀)) volume :=
    (aestronglyMeasurable_indicator_iff hHm).2
      ((continuous_ofReal.comp_continuousOn
        (locallyLipschitzOn_corridorCutoff hμ hg0 hgL).continuousOn).aestronglyMeasurable hHm)
  have hm₂ : AEStronglyMeasurable ρ₂ volume := by
    have : ρ₂ = fun z ↦ upperHalfPlaneSet.indicator f z *
        (upperHalfPlaneSet.indicator (cplx χ₀) z * dbar (cplx χ₁) z) := by
      ext z
      by_cases hz : z ∈ upperHalfPlaneSet <;> simp [ρ₂, hz]
    rw [this]
    exact hfm.mul (hχ₀m.mul (measurable_dbar (cplx χ₁)).aestronglyMeasurable)
  have hsupp₂ : Function.support ρ₂ ⊆ closedBall 0 R := by
    intro z hz
    refine hR (by_contra fun h ↦ hz ?_)
    have : dbar (cplx χ₁) z = 0 := dbar_eq_zero_of_notMem_tsupport fun h' ↦
      h (tsupport_comp_subset ofReal_zero χ₁ h')
    simp [ρ₂, indicator_apply, this]
  obtain ⟨B₂, hB₂⟩ := (continuous_dbar (contDiff_cplx hχ₁)).bounded_above_of_compact_support
    (hasCompactSupport_dbar (hasCompactSupport_cplx hc))
  have hB₂0 : 0 ≤ B₂ := (norm_nonneg _).trans (hB₂ 0)
  have h₂b (z : ℂ) : ‖ρ₂ z‖ ≤ M₀ * B₂ := by
    by_cases hz : z ∈ upperHalfPlaneSet
    · have h01 := corridorCutoff_mem_Icc hμ hg0 z
      have : ‖(χ₀ z : ℂ)‖ ≤ 1 := by
        rw [norm_real, Real.norm_of_nonneg h01.1]; exact h01.2
      simp only [ρ₂, indicator_of_mem hz]
      rw [norm_mul, norm_mul]
      gcongr
      · exact hfb z hz
      · exact (mul_le_mul this (hB₂ z) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    · simp only [ρ₂, indicator_of_notMem hz, norm_zero]; positivity
  have hint₂ : Integrable ρ₂ :=
    (IntegrableOn.of_bound (measure_closedBall_lt_top (x := (0 : ℂ)) (r := R))
      hm₂.restrict _ (.of_forall h₂b)).integrable_of_forall_notMem_eq_zero
      fun z hz ↦ by_contra fun h ↦ hz (hsupp₂ h)
  exact ⟨hint₂, _, R, h₂b, hsupp₂⟩

/-- The integrals that define `C^ρ - a` converge for both parts, so it is additive. -/
private lemma sectorSolution_conj_add {ρ₁ ρ₂ : ℂ → ℂ} {C M R : ℝ} (h₁ : Integrable ρ₁)
    (h₂ : Integrable ρ₂) (h₁b : ∀ z, ‖ρ₁ z‖ ≤ C / ‖z‖) (h₂b : ∀ z, ‖ρ₂ z‖ ≤ M)
    (h₂s : Function.support ρ₂ ⊆ closedBall 0 R) (h₁i : ∀ z, ρ₁ z ≠ 0 → 0 < z.im)
    (h₂i : ∀ z, ρ₂ z ≠ 0 → 0 < z.im) {ζ : ℂ} (hζ : 0 < ζ.im) :
    sectorSolution conj (ρ₁ + ρ₂) ζ = sectorSolution conj ρ₁ ζ + sectorSolution conj ρ₂ ζ := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (h₂b 0)
  have hζ0 : ζ ≠ 0 := fun h ↦ by simp [h] at hζ
  have h₂C : ∀ z, ‖ρ₂ z‖ ≤ M * |R| / ‖z‖ := by
    intro z
    by_cases h : ρ₂ z = 0
    · rw [h, norm_zero]; positivity
    have hzn : 0 < ‖z‖ := (h₂i z h).trans_le (Complex.im_le_norm z)
    have hzR : ‖z‖ ≤ |R| := (mem_closedBall_zero_iff.1 (h₂s h)).trans (le_abs_self R)
    rw [le_div_iff₀ hzn]
    exact mul_le_mul (h₂b z) hzR (norm_nonneg _) hM0
  have hcorr (ρ : ℂ → ℂ) (hρ : Integrable ρ) (him : ∀ z, ρ z ≠ 0 → 0 < z.im) :
      Integrable fun z ↦ conj z / z * (ρ z / (ζ - conj z)) := by
    refine integrable_correction (s := conj) continuous_conj.measurable
      Complex.norm_conj hρ hζ (.of_forall fun z h ↦ ?_)
    refine le_trans ?_ (Complex.im_le_norm _)
    rw [sub_im, conj_im]
    linarith [him z h]
  exact sectorSolution_add (integrable_sub_inv_mul h₁ (.of_forall h₁b) hζ0)
    (integrable_sub_inv_mul h₂ (.of_forall h₂C) hζ0) (hcorr ρ₁ h₁ h₁i) (hcorr ρ₂ h₂ h₂i)

/-- **Section 1.6.** Let `χ = χ₀ χ₁`, where `χ₀` is the cutoff function of the corridor given by
`g(ξ) = k max(ξ, 0)` and `χ₁` is of class `C¹` with compact support. For `f` bounded in `ℂ⁺`, the
explicit function `C^ρ - a`, `ρ = f ∂̄χ` in `ℂ⁺`, is a bounded solution of `∂̄u = f ∂̄χ` in `ℂ⁺`.
(In the paper also `χ₁ = 1` near `S₁ ∪ S₂`, which is only needed for the reduction of Section 1.1.)
-/
theorem sectorSolution_spec {k μ : ℝ} (hk : 0 < k) (hμ : 0 < μ) {χ₁ : ℂ → ℝ}
    (hχ₁ : ContDiff ℝ 1 χ₁) (hc : HasCompactSupport χ₁)
    {f : ℂ → ℂ} (hf : AEStronglyMeasurable f (volume.restrict upperHalfPlaneSet)) {M₀ : ℝ}
    (hfb : ∀ z ∈ upperHalfPlaneSet, ‖f z‖ ≤ M₀) :
    let χ : ℂ → ℝ := fun z ↦ corridorCutoff (fun t ↦ k * max t 0) μ z * χ₁ z
    let ρ : ℂ → ℂ := upperHalfPlaneSet.indicator fun z ↦ f z * dbar (cplx χ) z
    IsWeakDbarSol upperHalfPlaneSet (sectorSolution conj ρ) (fun z ↦ f z * dbar (cplx χ) z) ∧
      ∃ M : ℝ, ∀ ζ ∈ upperHalfPlaneSet, ‖sectorSolution conj ρ ζ‖ ≤ M := by
  intro χ ρ
  set χ₀ := corridorCutoff (fun t ↦ k * max t 0) μ
  have hHm : MeasurableSet upperHalfPlaneSet := isOpen_upperHalfPlaneSet.measurableSet
  set ρ₁ : ℂ → ℂ := upperHalfPlaneSet.indicator fun z ↦ f z * (χ₁ z * dbar (cplx χ₀) z)
  set ρ₂ : ℂ → ℂ := upperHalfPlaneSet.indicator fun z ↦ f z * (χ₀ z * dbar (cplx χ₁) z)
  have hsplit : ρ =ᵐ[volume] ρ₁ + ρ₂ := indicator_mul_dbar_ae_eq hk hμ hχ₁ f
  obtain ⟨hint₁, ⟨C, h₁b⟩, h₁s⟩ := integrable_sector_part hk hμ hχ₁ hc hf hfb
  obtain ⟨hint₂, M, R, h₂b, hsupp₂⟩ := integrable_bounded_part hk hμ hχ₁ hc hf hfb
  have h₂i (z : ℂ) (h : ρ₂ z ≠ 0) : 0 < z.im := mem_of_indicator_ne_zero h
  -- the two solutions
  obtain ⟨w₁, N₁, hN₁⟩ := sectorSolution_conj_sector_data hint₁ h₁b
    (κ := k / (1 + k)) (by positivity) fun z h ↦ (h₁s z h).2
  obtain ⟨w₂, N₂, hN₂⟩ := sectorSolution_conj_bounded_data hint₂ h₂b hsupp₂ h₂i
  have hsum : ∀ ζ ∈ upperHalfPlaneSet, sectorSolution conj ρ ζ =
      sectorSolution conj ρ₁ ζ + sectorSolution conj ρ₂ ζ := by
    intro ζ hζ
    rw [sectorSolution_congr_ae hsplit]
    exact sectorSolution_conj_add hint₁ hint₂ h₁b h₂b hsupp₂ (fun z h ↦ (h₁s z h).1) h₂i hζ
  refine ⟨?_, N₁ + N₂, fun ζ hζ ↦ ?_⟩
  · refine (w₁.add w₂).congr_ae ?_ ?_
    · exact (ae_restrict_iff' hHm).2 (.of_forall fun ζ hζ ↦ (hsum ζ hζ).symm)
    · filter_upwards [ae_restrict_of_ae hsplit, ae_restrict_mem hHm] with z hz hzH
      rw [← hz]
      exact indicator_of_mem hzH _
  · rw [hsum ζ hζ]
    exact (norm_add_le _ _).trans (add_le_add (hN₁ ζ hζ) (hN₂ ζ hζ))

end SepSing
