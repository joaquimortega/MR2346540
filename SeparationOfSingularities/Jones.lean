/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Complex.WeakDbar
public import SeparationOfSingularities.Carleson
import AnalysisToolkit.Complex.CauchyTransform
import TauCeti.Analysis.Complex.CauchyKernel
import TauCeti.Analysis.Complex.ParametricIntegralHolomorphy

/-!
# Bounded solutions of the `∂̄`-equation: the formula of Jones (Theorem 2, Section 1.5)

The kernel of the paper is written with a majorant `σ ≥ |ρ|` in the exponent, so that for a fixed
`σ` the solution is linear in `ρ`; the formula printed in the paper is the case `σ = |ρ|`. Any real
number `α > 0` gives a bounded solution.

## Main results

* `isWeakDbarSol_jonesSolution`: `jonesSolution` solves `∂̄u = ρ` in the upper half-plane.
* `exists_norm_jonesSolution_le`: it is bounded when `σ dA` is Carleson and `σ Im z` is bounded.
* `theorem2`: Theorem 2 of the paper.
* `lintegral_exp_neg_measure_Iic_le_one`: the measure inequality behind the bound.
-/

@[expose] public noncomputable section

open Complex Set MeasureTheory Metric Filter Topology UpperHalfPlane AnalysisToolkit
open scoped ENNReal ComplexConjugate Real

namespace SepSing

/-- The exponent `∫_{0 < Im w ≤ Im ζ} (-i / (z - w̄) + i / (ζ - w̄)) σ(w) dA(w)` of the kernel of
Jones. -/
def jonesExponent (σ : ℂ → ℝ) (z ζ : ℂ) : ℂ :=
  ∫ w in {w : ℂ | 0 < w.im ∧ w.im ≤ ζ.im}, (-I / (z - conj w) + I / (ζ - conj w)) * (σ w : ℂ)

/-- The kernel of Jones,
`(2i/π) (z - ζ)⁻¹ Im ζ (z - ζ̄)⁻¹ exp(α ∫_{Im w ≤ Im ζ} (-i/(z - w̄) + i/(ζ - w̄)) σ(w) dA(w))`. -/
def jonesKernel (σ : ℂ → ℝ) (α : ℝ) (z ζ : ℂ) : ℂ :=
  2 * I / π * (1 / (z - ζ)) * ((ζ.im : ℂ) / (z - conj ζ)) * exp (α * jonesExponent σ z ζ)

/-- The solution `u(z) = ∫_{Im ζ > 0} K(z, ζ) ρ(ζ) dA(ζ)` of `∂̄u = ρ`. -/
def jonesSolution (σ : ℂ → ℝ) (α : ℝ) (ρ : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∫ ζ in upperHalfPlaneSet, jonesKernel σ α z ζ * ρ ζ

/-- The lower set `{t : m(-∞, t] < L}` has measure at most `L`. -/
private theorem measure_setOf_measure_Iic_toReal_lt_le (m : Measure ℝ) [IsFiniteMeasure m]
    (L : ℝ) : m {t | (m (Iic t)).toReal < L} ≤ ENNReal.ofReal L := by
  set F : ℝ → ℝ := fun t ↦ (m (Iic t)).toReal
  have hFmono : Monotone F := fun a b hab ↦
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Iic_subset_Iic.2 hab))
  have hle : ∀ t, F t < L → m (Iic t) ≤ ENNReal.ofReal L := fun t ht ↦
    ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _)
      (ENNReal.toReal_nonneg.trans ht.le) |>.2 ht.le
  change m {t | F t < L} ≤ ENNReal.ofReal L
  set E : Set ℝ := {t | F t < L}
  rcases E.eq_empty_or_nonempty with hE | hE
  · simp [hE]
  by_cases hbdd : BddAbove E
  · by_cases hmem : sSup E ∈ E
    · exact (measure_mono fun t ht ↦ le_csSup hbdd ht).trans (hle _ hmem)
    obtain ⟨u, humono, hulim, huE⟩ := exists_seq_tendsto_sSup hE hbdd
    have hsub : E ⊆ ⋃ n, Iic (u n) := by
      intro t ht
      have hlt : t < sSup E := (le_csSup hbdd ht).lt_of_ne fun h ↦ hmem (h ▸ ht)
      obtain ⟨n, hn⟩ := (hulim.eventually_const_lt hlt).exists
      exact mem_iUnion.2 ⟨n, hn.le⟩
    refine (measure_mono hsub).trans ?_
    have hmono : Monotone fun n ↦ Iic (u n) := fun a b h ↦ Iic_subset_Iic.2 (humono h)
    rw [hmono.measure_iUnion]
    exact iSup_le fun n ↦ hle _ (huE n)
  · have hsub : E ⊆ ⋃ n : ℕ, Iic (n : ℝ) := fun t _ ↦ mem_iUnion.2 (exists_nat_ge t)
    refine (measure_mono hsub).trans ?_
    have hmono : Monotone fun n : ℕ ↦ Iic (n : ℝ) := fun a b h ↦ Iic_subset_Iic.2 (Nat.cast_le.2 h)
    rw [hmono.measure_iUnion]
    refine iSup_le fun n ↦ ?_
    obtain ⟨t, htE, ht⟩ := not_bddAbove_iff.1 hbdd n
    exact hle _ ((hFmono ht.le).trans_lt htE)

/-- `∫ exp(-m(-∞, t]) dm(t) ≤ 1` for every finite measure on the line. This is the inequality of the
paper `∫₀^∞ f(r) exp(-∫₀^r f) dr ≤ 1`. -/
theorem lintegral_exp_neg_measure_Iic_le_one (m : Measure ℝ) [IsFiniteMeasure m] :
    ∫⁻ t, ENNReal.ofReal (Real.exp (-(m (Iic t)).toReal)) ∂m ≤ 1 := by
  set F : ℝ → ℝ := fun t ↦ (m (Iic t)).toReal
  have hFmono : Monotone F := fun a b hab ↦
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Iic_subset_Iic.2 hab))
  have hF : Measurable F := hFmono.measurable
  -- `e^{-s} = ∫₀^∞ 1_{s < L} e^{-L} dL`
  have hexp : ∀ x : ℝ, ∫⁻ L in Ioi x, ENNReal.ofReal (Real.exp (-L)) =
      ENNReal.ofReal (Real.exp (-x)) := fun x ↦ by
    rw [← ofReal_integral_eq_lintegral_ofReal (exp_neg_integrableOn_Ioi x one_pos |>.congr_fun
      (fun L _ ↦ by simp) measurableSet_Ioi) (ae_of_all _ fun L ↦ (Real.exp_pos _).le),
      integral_exp_neg_Ioi]
  set S : Set (ℝ × ℝ) := {p | F p.1 < p.2}
  have hS : MeasurableSet S := measurableSet_lt (hF.comp measurable_fst) measurable_snd
  set G : ℝ → ℝ → ℝ≥0∞ := fun t L ↦ S.indicator (fun p ↦ ENNReal.ofReal (Real.exp (-p.2))) (t, L)
  have hG : Measurable (Function.uncurry G) :=
    Measurable.indicator (by fun_prop) hS
  have h1 : ∀ t, ∫⁻ L in Ioi (0 : ℝ), G t L = ENNReal.ofReal (Real.exp (-F t)) := fun t ↦ by
    have : G t = (Ioi (F t)).indicator fun L ↦ ENNReal.ofReal (Real.exp (-L)) := by
      funext L
      simp only [G, S, indicator_apply, mem_ofPred_eq, mem_Ioi]
    rw [this, setLIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi,
      max_eq_left ENNReal.toReal_nonneg, hexp]
  -- `∫₀^∞ L e^{-L} dL = 1`
  have h3 : ∫⁻ L in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-L) * L) = 1 := by
    have hint := Real.GammaIntegral_convergent (s := 2) two_pos
    have hval := Real.Gamma_eq_integral (s := 2) two_pos
    norm_num [Real.Gamma_two] at hint hval
    rw [← ofReal_integral_eq_lintegral_ofReal hint, ← hval, ENNReal.ofReal_one]
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with L hL
    exact mul_nonneg (Real.exp_pos _).le (le_of_lt hL)
  calc ∫⁻ t, ENNReal.ofReal (Real.exp (-F t)) ∂m
      = ∫⁻ t, (∫⁻ L in Ioi (0 : ℝ), G t L) ∂m := by simp only [h1]
    _ = ∫⁻ L in Ioi (0 : ℝ), ∫⁻ t, G t L ∂m := lintegral_lintegral_swap hG.aemeasurable
    _ ≤ ∫⁻ L in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-L) * L) := by
        refine lintegral_mono fun L ↦ ?_
        have : (fun t ↦ G t L) =
            {t | F t < L}.indicator fun _ ↦ ENNReal.ofReal (Real.exp (-L)) := by
          funext t
          simp only [G, S, indicator_apply, mem_ofPred_eq]
        rw [this, lintegral_indicator_const (measurableSet_lt hF measurable_const),
          ENNReal.ofReal_mul (Real.exp_pos _).le]
        exact mul_le_mul_right (measure_setOf_measure_Iic_toReal_lt_le m L) _
    _ = 1 := h3

variable {σ : ℂ → ℝ} {α : ℝ} {ρ : ℂ → ℂ}

/-! ### The exponent -/

private theorem im_add_im_le_norm (z w : ℂ) : z.im + w.im ≤ ‖z - conj w‖ := by
  simpa using im_le_norm (z - conj w)

private theorem measurableSet_strip (y : ℝ) : MeasurableSet {w : ℂ | 0 < w.im ∧ w.im ≤ y} :=
  (measurable_im measurableSet_Ioi).inter (measurable_im measurableSet_Iic)

private theorem strip_subset (y : ℝ) :
    {w : ℂ | 0 < w.im ∧ w.im ≤ y} ⊆ upperHalfPlaneSet := fun _ hw ↦ hw.1

private theorem norm_inv_sub_conj_le {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) (c : ℂ)
    (hc : ‖c‖ = 1) : ‖c / (z - conj w)‖ ≤ 1 / z.im := by
  rw [norm_div, hc]
  exact one_div_le_one_div_of_le hz (by linarith [im_add_im_le_norm z w])

private theorem norm_jonesIntegrand_le {z ζ w : ℂ} (hz : 0 < z.im) (hζ : 0 < ζ.im)
    (hw : 0 < w.im) (x : ℝ) :
    ‖(-I / (z - conj w) + I / (ζ - conj w)) * (x : ℂ)‖ ≤ (1 / z.im + 1 / ζ.im) * ‖x‖ := by
  rw [norm_mul, norm_real]
  exact mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans (add_le_add
    (norm_inv_sub_conj_le hz hw _ (by simp)) (norm_inv_sub_conj_le hζ hw _ (by simp))))
    (norm_nonneg _)

private theorem aestronglyMeasurable_jonesIntegrand (hσ : IntegrableOn σ upperHalfPlaneSet)
    (z ζ : ℂ) (y : ℝ) :
    AEStronglyMeasurable (fun w ↦ (-I / (z - conj w) + I / (ζ - conj w)) * (σ w : ℂ))
      (volume.restrict {w : ℂ | 0 < w.im ∧ w.im ≤ y}) := by
  refine (Measurable.aestronglyMeasurable (by fun_prop)).mul ?_
  exact continuous_ofReal.comp_aestronglyMeasurable
    (hσ.mono_set (strip_subset y)).aestronglyMeasurable

private theorem integrableOn_jonesIntegrand (hσ : IntegrableOn σ upperHalfPlaneSet) {z ζ : ℂ}
    (hz : 0 < z.im) (hζ : 0 < ζ.im) :
    IntegrableOn (fun w ↦ (-I / (z - conj w) + I / (ζ - conj w)) * (σ w : ℂ))
      {w : ℂ | 0 < w.im ∧ w.im ≤ ζ.im} := by
  refine Integrable.mono' ((hσ.mono_set (strip_subset _)).norm.const_mul (1 / z.im + 1 / ζ.im))
    (aestronglyMeasurable_jonesIntegrand hσ z ζ _) ?_
  filter_upwards [ae_restrict_mem (measurableSet_strip _)] with w hw
  exact norm_jonesIntegrand_le hz hζ hw.1 _

private theorem jonesExponent_self (σ : ℂ → ℝ) (ζ : ℂ) : jonesExponent σ ζ ζ = 0 := by
  have h : ∀ w : ℂ, -I / (ζ - conj w) + I / (ζ - conj w) = 0 := fun w ↦ by ring
  simp [jonesExponent, h]

private theorem differentiableOn_jonesExponent (hσ : IntegrableOn σ upperHalfPlaneSet) {ζ : ℂ}
    (hζ : 0 < ζ.im) : DifferentiableOn ℂ (fun z ↦ jonesExponent σ z ζ) upperHalfPlaneSet := by
  intro z₀ hz₀
  have hz₀ : 0 < z₀.im := hz₀
  set U : Set ℂ := {z | z₀.im / 2 < z.im}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_im
  have hpos : ∀ z ∈ U, 0 < z.im := fun z hz ↦ (half_pos hz₀).trans hz
  refine (TauCeti.hasDerivAt_integral_of_dominated_of_differentiableOn
    (μ := volume.restrict {w : ℂ | 0 < w.im ∧ w.im ≤ ζ.im})
    (F := fun z w ↦ (-I / (z - conj w) + I / (ζ - conj w)) * (σ w : ℂ))
    (bound := fun w ↦ (1 / (z₀.im / 2) + 1 / ζ.im) * ‖σ w‖) hU (half_lt_self hz₀)
    (fun z _ ↦ aestronglyMeasurable_jonesIntegrand hσ z ζ _) ?_
    ((hσ.mono_set (strip_subset _)).norm.const_mul _) ?_).differentiableAt.differentiableWithinAt
  · filter_upwards [ae_restrict_mem (measurableSet_strip _)] with w hw z hz
    refine (norm_jonesIntegrand_le (hpos z hz) hζ hw.1 _).trans ?_
    gcongr
    exact le_of_lt hz
  · filter_upwards [ae_restrict_mem (measurableSet_strip _)] with w hw z hz
    refine DifferentiableAt.differentiableWithinAt ?_
    have hne : z - conj w ≠ 0 := norm_pos_iff.1 <|
      (add_pos (hpos z hz) hw.1).trans_le (im_add_im_le_norm z w)
    fun_prop (disch := exact hne)

/-! ### The real part of the exponent -/

/-- The kernel `(Im z + Im w) / |z - w̄|²`, which is `-Re (-i / (z - w̄))`. -/
private def poissonTerm (z w : ℂ) : ℝ := (z.im + w.im) / ‖z - conj w‖ ^ 2

private theorem poissonTerm_nonneg {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) :
    0 ≤ poissonTerm z w := div_nonneg (add_pos hz hw).le (sq_nonneg _)

private theorem poissonTerm_le {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) :
    poissonTerm z w ≤ 1 / z.im := by
  have h := im_add_im_le_norm z w
  have hn : 0 < ‖z - conj w‖ := (add_pos hz hw).trans_le h
  rw [poissonTerm, div_le_div_iff₀ (pow_pos hn 2) hz]
  nlinarith [mul_le_mul h (h.trans' (le_add_of_nonneg_right hw.le)) hz.le hn.le]

private theorem integrableOn_poissonTerm (hσ : IntegrableOn σ upperHalfPlaneSet) {z : ℂ}
    (hz : 0 < z.im) (y : ℝ) :
    IntegrableOn (fun w ↦ poissonTerm z w * σ w) {w : ℂ | 0 < w.im ∧ w.im ≤ y} := by
  have hm : Measurable (poissonTerm z) := by unfold poissonTerm; fun_prop
  refine (hσ.mono_set (strip_subset y)).bdd_mul (c := 1 / z.im) hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_strip _)] with w hw
  rw [Real.norm_of_nonneg (poissonTerm_nonneg hz hw.1)]
  exact poissonTerm_le hz hw.1

private theorem re_jonesExponent (hσ : IntegrableOn σ upperHalfPlaneSet) {z ζ : ℂ}
    (hz : 0 < z.im) (hζ : 0 < ζ.im) :
    (jonesExponent σ z ζ).re =
      (∫ w in {w : ℂ | 0 < w.im ∧ w.im ≤ ζ.im}, poissonTerm ζ w * σ w) -
        ∫ w in {w : ℂ | 0 < w.im ∧ w.im ≤ ζ.im}, poissonTerm z w * σ w := by
  rw [jonesExponent, ← integral_sub (integrableOn_poissonTerm hσ hζ _)
    (integrableOn_poissonTerm hσ hz _), ← RCLike.re_eq_complex_re,
    ← integral_re (integrableOn_jonesIntegrand hσ hz hζ)]
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  simp only [RCLike.re_eq_complex_re, poissonTerm, Complex.sq_norm, mul_re, add_re, add_im,
    div_re, neg_re, neg_im, Complex.I_re, Complex.I_im, sub_im, conj_im, ofReal_re, ofReal_im]
  ring

/-- The Carleson bound for `∫_{P(ζ)} (Im ζ + Im w) / |ζ - w̄|² σ`. -/
private theorem exists_integral_poissonTerm_le (hσ : IntegrableOn σ upperHalfPlaneSet)
    (hσ0 : ∀ᵐ z ∂volume.restrict upperHalfPlaneSet, 0 ≤ σ z)
    (hC : IsCarlesonHalfPlane
      ((volume.restrict upperHalfPlaneSet).withDensity fun z ↦ ENNReal.ofReal (σ z))) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ζ : ℂ, 0 < ζ.im →
      ∫ w in {w : ℂ | 0 < w.im ∧ w.im ≤ ζ.im}, poissonTerm ζ w * σ w ≤ 2 * K := by
  obtain ⟨K, hK0, hK⟩ := hC.exists_lintegral_le
  refine ⟨K, hK0, fun ζ hζ ↦ ?_⟩
  set P : Set ℂ := {w : ℂ | 0 < w.im ∧ w.im ≤ ζ.im}
  have hP : MeasurableSet P := measurableSet_strip _
  have hσm : AEMeasurable (fun z ↦ ENNReal.ofReal (σ z)) (volume.restrict upperHalfPlaneSet) :=
    hσ.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hg : Measurable fun w : ℂ ↦ ENNReal.ofReal (ζ.im / ‖w - conj ζ‖ ^ 2) := by fun_prop
  have hKζ := hK ζ hζ
  rw [restrict_withDensity hP,
    Measure.restrict_restrict_of_subset (strip_subset _),
    lintegral_withDensity_eq_lintegral_mul₀ (hσm.mono_set (strip_subset _))
      hg.aemeasurable] at hKζ
  have h0 : ∀ᵐ w ∂volume.restrict P, 0 ≤ poissonTerm ζ w * σ w := by
    filter_upwards [ae_restrict_mem hP,
      ae_restrict_of_ae_restrict_of_subset (strip_subset _) hσ0] with w hw hσw
    exact mul_nonneg (poissonTerm_nonneg hζ hw.1) hσw
  rw [integral_eq_lintegral_of_nonneg_ae h0
    (integrableOn_poissonTerm hσ hζ _).aestronglyMeasurable]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  rw [ENNReal.ofReal_mul two_pos.le]
  refine le_trans ?_ (mul_le_mul_right hKζ _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem hP,
    ae_restrict_of_ae_restrict_of_subset (strip_subset _) hσ0] with w hw hσw
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul hσw, ← ENNReal.ofReal_mul two_pos.le]
  refine ENNReal.ofReal_le_ofReal ?_
  have hn : ‖ζ - conj w‖ = ‖w - conj ζ‖ := by
    rw [← norm_conj, map_sub, conj_conj, norm_sub_rev]
  calc poissonTerm ζ w * σ w ≤ 2 * ζ.im / ‖w - conj ζ‖ ^ 2 * σ w := by
        rw [poissonTerm, hn]
        gcongr
        linarith [hw.2]
    _ = 2 * (σ w * (ζ.im / ‖w - conj ζ‖ ^ 2)) := by ring

private theorem integral_poissonTerm_mul_nonneg
    (hσ0 : ∀ᵐ z ∂volume.restrict upperHalfPlaneSet, 0 ≤ σ z) {z : ℂ} (hz : 0 < z.im) (y : ℝ) :
    0 ≤ ∫ w in {w : ℂ | 0 < w.im ∧ w.im ≤ y}, poissonTerm z w * σ w := by
  refine integral_nonneg_of_ae ?_
  filter_upwards [ae_restrict_mem (measurableSet_strip _),
    ae_restrict_of_ae_restrict_of_subset (strip_subset _) hσ0] with w hw hσw
  exact mul_nonneg (poissonTerm_nonneg hz hw.1) hσw

/-! ### The kernel -/

private theorem norm_jonesKernel {z ζ : ℂ} (hζ : 0 < ζ.im) :
    ‖jonesKernel σ α z ζ‖ = 2 / π * ‖z - ζ‖⁻¹ * (ζ.im / ‖z - conj ζ‖) *
      Real.exp (α * (jonesExponent σ z ζ).re) := by
  simp only [jonesKernel, norm_mul, norm_div, norm_one, Complex.norm_ofNat, norm_I, norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Real.norm_of_nonneg hζ.le, Complex.norm_exp,
    re_ofReal_mul]
  ring

private theorem measurable_jonesKernel (hσ : IntegrableOn σ upperHalfPlaneSet) (α : ℝ) :
    Measurable fun p : ℂ × ℂ ↦ jonesKernel σ α p.1 p.2 := by
  -- `σ` may be replaced by a measurable function without changing the exponent
  set τ := hσ.aestronglyMeasurable.mk σ
  have hτ : Measurable τ := hσ.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hE : ∀ z ζ, jonesExponent σ z ζ = jonesExponent τ z ζ := fun z ζ ↦ by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (strip_subset _)
      hσ.aestronglyMeasurable.ae_eq_mk] with w hw
    rw [hw]
  set S : Set ((ℂ × ℂ) × ℂ) := {q | 0 < q.2.im ∧ q.2.im ≤ q.1.2.im}
  have hS : MeasurableSet S := by
    have h1 : Measurable fun q : (ℂ × ℂ) × ℂ ↦ q.2.im := measurable_im.comp measurable_snd
    have h2 : Measurable fun q : (ℂ × ℂ) × ℂ ↦ q.1.2.im :=
      measurable_im.comp (measurable_snd.comp measurable_fst)
    exact (measurableSet_lt measurable_const h1).inter (measurableSet_le h1 h2)
  set G : (ℂ × ℂ) × ℂ → ℂ := S.indicator fun q ↦
    (-I / (q.1.1 - conj q.2) + I / (q.1.2 - conj q.2)) * (τ q.2 : ℂ)
  have hG : StronglyMeasurable G := by
    refine (Measurable.indicator ?_ hS).stronglyMeasurable
    fun_prop
  have hm : Measurable fun p : ℂ × ℂ ↦ jonesExponent σ p.1 p.2 := by
    have : (fun p : ℂ × ℂ ↦ jonesExponent σ p.1 p.2) = fun p ↦ ∫ w, G (p, w) := by
      funext p
      rw [hE, jonesExponent, ← integral_indicator (measurableSet_strip _)]
      rfl
    rw [this]
    exact hG.integral_prod_right'.measurable
  unfold jonesKernel
  fun_prop

/-- The bound of the kernel for `Im z ≥ δ > 0`, for any real `α`. -/
private theorem norm_jonesKernel_le_of_le_im (hσ : IntegrableOn σ upperHalfPlaneSet)
    (hσ0 : ∀ᵐ z ∂volume.restrict upperHalfPlaneSet, 0 ≤ σ z) (α : ℝ) {K δ : ℝ} (hK0 : 0 ≤ K)
    (hδ : 0 < δ) {z ζ : ℂ} (hδz : δ ≤ z.im) (hζ : 0 < ζ.im)
    (hK : ∫ w in {w : ℂ | 0 < w.im ∧ w.im ≤ ζ.im}, poissonTerm ζ w * σ w ≤ 2 * K) :
    ‖jonesKernel σ α z ζ‖ ≤
      2 / π * Real.exp (|α| * (2 * K + (∫ w in upperHalfPlaneSet, σ w) / δ)) * ‖(z - ζ)⁻¹‖ := by
  have hz0 : 0 < z.im := hδ.trans_le hδz
  set S : ℝ := ∫ w in upperHalfPlaneSet, σ w
  have hS0 : 0 ≤ S := integral_nonneg_of_ae hσ0
  have h1 : ζ.im / ‖z - conj ζ‖ ≤ 1 :=
    div_le_one_of_le₀ (by linarith [im_add_im_le_norm z ζ]) (norm_nonneg _)
  have hQ0 := integral_poissonTerm_mul_nonneg hσ0 hz0 ζ.im
  have hP0 := integral_poissonTerm_mul_nonneg hσ0 hζ ζ.im
  have hQ : ∫ w in {w : ℂ | 0 < w.im ∧ w.im ≤ ζ.im}, poissonTerm z w * σ w ≤ S / δ := by
    calc _ ≤ ∫ w in {w : ℂ | 0 < w.im ∧ w.im ≤ ζ.im}, 1 / δ * σ w := by
          refine integral_mono_ae (integrableOn_poissonTerm hσ hz0 _)
            ((hσ.mono_set (strip_subset _)).const_mul _) ?_
          filter_upwards [ae_restrict_mem (measurableSet_strip _),
            ae_restrict_of_ae_restrict_of_subset (strip_subset _) hσ0] with w hw hσw
          exact mul_le_mul_of_nonneg_right
            ((poissonTerm_le hz0 hw.1).trans (one_div_le_one_div_of_le hδ hδz)) hσw
      _ ≤ ∫ w in upperHalfPlaneSet, 1 / δ * σ w := by
          refine setIntegral_mono_set (hσ.const_mul _) ?_ (ae_of_all _ fun _ hw ↦ strip_subset _ hw)
          filter_upwards [hσ0] with w hw
          exact mul_nonneg (one_div_nonneg.2 hδ.le) hw
      _ = S / δ := by rw [integral_const_mul]; ring
  have hre : |(jonesExponent σ z ζ).re| ≤ 2 * K + S / δ := by
    rw [re_jonesExponent hσ hz0 hζ, abs_le]
    have : 0 ≤ S / δ := div_nonneg hS0 hδ.le
    constructor <;> linarith
  have hexp : α * (jonesExponent σ z ζ).re ≤ |α| * (2 * K + S / δ) :=
    (le_abs_self _).trans <| by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hre (abs_nonneg _)
  rw [norm_jonesKernel hζ, norm_inv]
  calc _ ≤ 2 / π * ‖z - ζ‖⁻¹ * 1 * Real.exp (|α| * (2 * K + S / δ)) := by gcongr
    _ = _ := by ring

/-- `K(z, ζ) ρ(ζ)` is integrable for `z` in a compact subset of `ℂ⁺` and `ζ` in `ℂ⁺`. -/
private theorem integrable_jonesKernel_mul (hσ : IntegrableOn σ upperHalfPlaneSet)
    (hσ0 : ∀ᵐ z ∂volume.restrict upperHalfPlaneSet, 0 ≤ σ z)
    (hC : IsCarlesonHalfPlane
      ((volume.restrict upperHalfPlaneSet).withDensity fun z ↦ ENNReal.ofReal (σ z)))
    (hρ : IntegrableOn ρ upperHalfPlaneSet) (α : ℝ) {k : Set ℂ} (hk : IsCompact k)
    (hkH : k ⊆ upperHalfPlaneSet) :
    Integrable (fun p : ℂ × ℂ ↦ jonesKernel σ α p.1 p.2 * ρ p.2)
      ((volume.restrict k).prod (volume.restrict upperHalfPlaneSet)) := by
  have hH : MeasurableSet upperHalfPlaneSet := isOpen_upperHalfPlaneSet.measurableSet
  obtain ⟨δ, hδ, hδk⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ k, δ ≤ z.im := by
    rcases k.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    obtain ⟨z₀, hz₀, hmin⟩ := hk.exists_isMinOn h continuous_im.continuousOn
    exact ⟨z₀.im, hkH hz₀, fun z hz ↦ hmin hz⟩
  obtain ⟨K, hK0, hK⟩ := exists_integral_poissonTerm_le hσ hσ0 hC
  set B : ℝ := 2 / π * Real.exp (|α| * (2 * K + (∫ w in upperHalfPlaneSet, σ w) / δ))
  have hbound : ∀ z ∈ k, ∀ ζ ∈ upperHalfPlaneSet,
      ‖jonesKernel σ α z ζ‖ ≤ B * ‖(z - ζ)⁻¹‖ := fun z hz ζ hζ ↦
    norm_jonesKernel_le_of_le_im hσ hσ0 α hK0 hδ (hδk z hz) hζ (hK ζ hζ)
  have hmeas : AEStronglyMeasurable (fun p : ℂ × ℂ ↦ jonesKernel σ α p.1 p.2 * ρ p.2)
      ((volume.restrict k).prod (volume.restrict upperHalfPlaneSet)) :=
    (measurable_jonesKernel hσ α).aestronglyMeasurable.mul hρ.aestronglyMeasurable.comp_snd
  refine ⟨hmeas, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, lintegral_prod_symm _ hmeas.eNorm]
  set c : ℝ≥0∞ := ENNReal.ofReal B * (ENNReal.ofReal (2 * π) + volume k)
  have hc : c ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, hk.measure_lt_top.ne⟩)
  refine lt_of_le_of_lt (lintegral_mono_ae (g := fun ζ ↦ c * ‖ρ ζ‖ₑ) ?_) ?_
  · filter_upwards [ae_restrict_mem hH] with ζ hζ
    simp only [eNorm_mul]
    rw [lintegral_mul_const' _ _ eNorm_ne_top]
    refine mul_le_mul_left ?_ _
    calc ∫⁻ z in k, ‖jonesKernel σ α z ζ‖ₑ
        ≤ ∫⁻ z in k, ENNReal.ofReal B * ‖(z - ζ)⁻¹‖ₑ := by
          refine setLIntegral_mono' hk.measurableSet fun z hz ↦ ?_
          rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (hbound z hz ζ hζ)
      _ ≤ c := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact mul_le_mul_right (TauCeti.setLIntegral_enorm_sub_inv_le k ζ) _
  · rw [lintegral_const_mul' _ _ hc]
    exact ENNReal.mul_lt_top hc.lt_top hρ.hasFiniteIntegral

/-- Pompeiu's formula for the kernel of Jones: `K(·, ζ)` is a fundamental solution of `∂̄`. -/
private theorem integral_jonesKernel_mul_dbar (hσ : IntegrableOn σ upperHalfPlaneSet) (α : ℝ)
    {a : ℂ → ℂ} (ha : ContDiff ℝ 1 a) (hc : HasCompactSupport a)
    (hs : tsupport a ⊆ upperHalfPlaneSet) {ζ : ℂ} (hζ : 0 < ζ.im) :
    ∫ z, jonesKernel σ α z ζ * dbar a z = -a ζ := by
  set H : ℂ → ℂ := fun z ↦
    2 * I * (ζ.im : ℂ) / (z - conj ζ) * exp (α * jonesExponent σ z ζ)
  have hH : DifferentiableOn ℂ H upperHalfPlaneSet := by
    refine DifferentiableOn.mul ?_
      ((differentiableOn_jonesExponent hσ hζ).const_mul (α : ℂ)).cexp
    refine (differentiableOn_const _).div (differentiableOn_id.sub_const _) fun z hz ↦ ?_
    exact norm_pos_iff.1 ((add_pos hz hζ).trans_le (im_add_im_le_norm z ζ))
  have hHζ : H ζ = 1 := by
    have h1 : ζ - conj ζ = 2 * I * (ζ.im : ℂ) := by
      rw [sub_conj]; push_cast; ring
    have h2 : (2 * I * (ζ.im : ℂ)) ≠ 0 := by simp [hζ.ne']
    simp only [H, jonesExponent_self, mul_zero, Complex.exp_zero, mul_one, h1, div_self h2]
  have hP := cauchyTransform_mul_dbar isOpen_upperHalfPlaneSet hH ha hc hs ζ
  rw [TauCeti.cauchyTransform_apply, hHζ, one_mul, smul_eq_mul] at hP
  rw [← hP, ← integral_const_mul, ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  have h : (1 : ℂ) / (z - ζ) = -(ζ - z)⁻¹ := by rw [one_div, ← inv_neg, neg_sub]
  simp only [jonesKernel, H, smul_eq_mul, h]
  ring

/-- The function of Jones solves `∂̄u = ρ` in the upper half-plane, for every real `α`. -/
theorem isWeakDbarSol_jonesSolution (hσ : IntegrableOn σ upperHalfPlaneSet)
    (hC : IsCarlesonHalfPlane
      ((volume.restrict upperHalfPlaneSet).withDensity fun z ↦ ENNReal.ofReal (σ z)))
    (hρ : AEStronglyMeasurable ρ (volume.restrict upperHalfPlaneSet))
    (hρσ : ∀ᵐ z ∂volume.restrict upperHalfPlaneSet, ‖ρ z‖ ≤ σ z) :
    IsWeakDbarSol upperHalfPlaneSet (jonesSolution σ α ρ) ρ := by
  have hH : MeasurableSet upperHalfPlaneSet := isOpen_upperHalfPlaneSet.measurableSet
  have hσ0 : ∀ᵐ z ∂volume.restrict upperHalfPlaneSet, 0 ≤ σ z :=
    hρσ.mono fun _ h ↦ (norm_nonneg _).trans h
  have hρi : IntegrableOn ρ upperHalfPlaneSet := Integrable.mono' hσ hρ hρσ
  have hu : ∀ k ⊆ upperHalfPlaneSet, IsCompact k → IntegrableOn (jonesSolution σ α ρ) k :=
    fun k hkH hk ↦ (integrable_jonesKernel_mul hσ hσ0 hC hρi α hk hkH).integral_prod_left
  refine ⟨(locallyIntegrableOn_iff isOpen_upperHalfPlaneSet.isLocallyClosed).2 hu,
    hρi.locallyIntegrableOn, fun a ha hc hs ↦ ?_⟩
  have ha1 : ContDiff ℝ 1 a := ha.of_le (by exact_mod_cast le_top)
  set k : Set ℂ := tsupport a
  have hk : IsCompact k := hc
  have hd0 : ∀ z ∉ k, dbar a z = 0 := fun z hz ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hz (tsupport_dbar_subset a h)
  obtain ⟨D, hD⟩ := (hasCompactSupport_dbar hc).exists_bound_of_continuous (continuous_dbar ha1)
  have hint : Integrable (fun p : ℂ × ℂ ↦ jonesKernel σ α p.1 p.2 * ρ p.2 * dbar a p.1)
      ((volume.restrict k).prod (volume.restrict upperHalfPlaneSet)) :=
    (integrable_jonesKernel_mul hσ hσ0 hC hρi α hk hs).mul_bdd (c := D)
      (continuous_dbar ha1).aestronglyMeasurable.comp_fst (ae_of_all _ fun p ↦ hD p.1)
  have hinner : ∀ ζ ∈ upperHalfPlaneSet,
      ∫ z in k, jonesKernel σ α z ζ * ρ ζ * dbar a z = -(ρ ζ * a ζ) := by
    intro ζ hζ
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by rw [hd0 z hz, mul_zero]]
    simp only [mul_right_comm _ (ρ ζ)]
    rw [integral_mul_const, integral_jonesKernel_mul_dbar hσ α ha1 hc hs hζ]
    ring
  calc ∫ z, jonesSolution σ α ρ z * dbar a z
      = ∫ z in k, jonesSolution σ α ρ z * dbar a z :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
          rw [hd0 z hz, mul_zero]).symm
    _ = ∫ z in k, ∫ ζ in upperHalfPlaneSet, jonesKernel σ α z ζ * ρ ζ * dbar a z := by
        simp only [jonesSolution, integral_mul_const]
    _ = ∫ ζ in upperHalfPlaneSet, ∫ z in k, jonesKernel σ α z ζ * ρ ζ * dbar a z :=
        integral_integral_swap hint
    _ = ∫ ζ in upperHalfPlaneSet, -(ρ ζ * a ζ) := setIntegral_congr_fun hH hinner
    _ = -∫ z, ρ z * a z := by
        rw [integral_neg, setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
          rw [image_eq_zero_of_notMem_tsupport fun h ↦ hz (hs h), mul_zero]]

/-- The integrand of the part far from the diagonal. -/
private def farTerm (σ : ℂ → ℝ) (α : ℝ) (z ζ : ℂ) : ℝ :=
  ζ.im / ‖z - conj ζ‖ ^ 2 * σ ζ *
    Real.exp (-(α * ∫ w in {w : ℂ | 0 < w.im ∧ w.im ≤ ζ.im}, w.im / ‖z - conj w‖ ^ 2 * σ w))

/-- The integral over the region far from the diagonal, by the inequality
`∫ exp(-m(-∞, t]) dm(t) ≤ 1` for the image `m` under `Im` of `α Im w / |z - w̄|² σ dA`. -/
private theorem lintegral_far_le (hα : 0 < α) (hσ : IntegrableOn σ upperHalfPlaneSet)
    (hσ0 : ∀ᵐ z ∂volume.restrict upperHalfPlaneSet, 0 ≤ σ z) {z : ℂ} (hz : 0 < z.im) :
    ∫⁻ ζ in upperHalfPlaneSet, ENNReal.ofReal (farTerm σ α z ζ) ≤ ENNReal.ofReal α⁻¹ := by
  have hH : MeasurableSet upperHalfPlaneSet := isOpen_upperHalfPlaneSet.measurableSet
  set f : ℂ → ℝ := fun w ↦ w.im / ‖z - conj w‖ ^ 2
  have hf : Measurable f := by fun_prop
  have hf0 : ∀ w : ℂ, 0 < w.im → 0 ≤ f w := fun w hw ↦ div_nonneg hw.le (sq_nonneg _)
  have hfle : ∀ w : ℂ, 0 < w.im → f w ≤ 1 / z.im := fun w hw ↦ by
    refine le_trans ?_ (poissonTerm_le hz hw)
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_left hz.le) (sq_nonneg _)
  have hfσ : IntegrableOn (fun w ↦ α * (f w * σ w)) upperHalfPlaneSet := by
    refine (hσ.bdd_mul (c := 1 / z.im) hf.aestronglyMeasurable ?_).const_mul α
    filter_upwards [ae_restrict_mem hH] with w hw
    rw [Real.norm_of_nonneg (hf0 w hw)]
    exact hfle w hw
  have hfσ0 : ∀ᵐ w ∂volume.restrict upperHalfPlaneSet, 0 ≤ α * (f w * σ w) := by
    filter_upwards [ae_restrict_mem hH, hσ0] with w hw hσw
    exact mul_nonneg hα.le (mul_nonneg (hf0 w hw) hσw)
  set d : ℂ → ℝ≥0∞ := fun w ↦ ENNReal.ofReal (α * (f w * σ w))
  have hd : AEMeasurable d (volume.restrict upperHalfPlaneSet) :=
    hfσ.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  set ν := (volume.restrict upperHalfPlaneSet).withDensity d
  have : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal hfσ.hasFiniteIntegral
  set m : Measure ℝ := ν.map Complex.im
  have hm : ∀ t : ℝ, (m (Iic t)).toReal =
      α * ∫ w in {w : ℂ | 0 < w.im ∧ w.im ≤ t}, f w * σ w := by
    intro t
    have hset : Complex.im ⁻¹' Iic t ∩ upperHalfPlaneSet = {w : ℂ | 0 < w.im ∧ w.im ≤ t} :=
      inter_comm _ _
    have h0 := ae_restrict_of_ae_restrict_of_subset (strip_subset t) hfσ0
    rw [Measure.map_apply measurable_im measurableSet_Iic,
      withDensity_apply _ (measurable_im measurableSet_Iic),
      Measure.restrict_restrict (measurable_im measurableSet_Iic), hset,
      ← integral_const_mul, integral_eq_lintegral_of_nonneg_ae h0
      (hfσ.mono_set (strip_subset t)).aestronglyMeasurable]
  set g : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (Real.exp (-(m (Iic t)).toReal))
  have hg : Measurable g := by
    have : Measurable fun t ↦ m (Iic t) :=
      Monotone.measurable fun _ _ h ↦ measure_mono (Iic_subset_Iic.2 h)
    exact this.ennreal_toReal.neg.exp.ennreal_ofReal
  have hmain : ∫⁻ w in upperHalfPlaneSet, d w * g w.im ≤ 1 := by
    have h := lintegral_exp_neg_measure_Iic_le_one m
    rw [lintegral_map hg measurable_im] at h
    change ∫⁻ w, g w.im ∂ν ≤ 1 at h
    rwa [lintegral_withDensity_eq_lintegral_mul₀ hd
      (g := fun w ↦ g w.im) (hg.comp measurable_im).aemeasurable] at h
  refine le_trans ?_ (mul_le_of_le_one_right' (a := ENNReal.ofReal α⁻¹) hmain)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun w ↦ le_of_eq ?_
  simp only [farTerm, d, g, hm]
  rw [← ENNReal.ofReal_mul' (Real.exp_pos _).le, ← ENNReal.ofReal_mul (inv_nonneg.2 hα.le)]
  simp only [f]
  congr 1
  field_simp

/-- `∫_{|ζ - z| ≤ r} dA(ζ) / |ζ - z| = 2 π r`. -/
private theorem setLIntegral_closedBall_enorm_inv {r : ℝ} (hr : 0 ≤ r) (z : ℂ) :
    ∫⁻ ζ in closedBall z r, ‖(ζ - z)⁻¹‖ₑ = ENNReal.ofReal (2 * π * r) := by
  have hi : IntegrableOn (fun ζ : ℂ ↦ (ζ - z)⁻¹) (closedBall z r) :=
    ((Complex.locallyIntegrable_sub_inv z).integrableOn_isCompact
      (isCompact_closedBall z r)).neg.congr
      (ae_of_all _ fun ζ ↦ by rw [Pi.neg_apply, ← inv_neg, neg_sub])
  rw [← TauCeti.integral_norm_sub_inv_closedBall hr z,
    ofReal_integral_eq_lintegral_ofReal (by simpa only [norm_inv] using hi.norm)
      (ae_of_all _ fun _ ↦ inv_nonneg.2 (norm_nonneg _))]
  simp only [← norm_inv, ofReal_norm]

/-- The pointwise bound of the integrand of Jones by the far and the near parts. -/
private theorem ofReal_norm_jonesKernel_mul_le (hα : 0 < α)
    (hσ : IntegrableOn σ upperHalfPlaneSet)
    (hσ0 : ∀ᵐ z ∂volume.restrict upperHalfPlaneSet, 0 ≤ σ z) {K C : ℝ} (hC : 0 ≤ C) {z ζ r : ℂ}
    (hz : 0 < z.im) (hζ : 0 < ζ.im) (hr : ‖r‖ ≤ σ ζ) (hCζ : σ ζ * ζ.im ≤ C)
    (hK : ∫ w in {w : ℂ | 0 < w.im ∧ w.im ≤ ζ.im}, poissonTerm ζ w * σ w ≤ 2 * K) :
    ENNReal.ofReal ‖jonesKernel σ α z ζ * r‖ ≤
      ENNReal.ofReal (2 / π * Real.exp (α * (2 * K))) *
        (5 * ENNReal.ofReal (farTerm σ α z ζ) + ENNReal.ofReal (C / z.im) *
          (closedBall z (z.im / 2)).indicator (fun ζ ↦ ‖(ζ - z)⁻¹‖ₑ) ζ) := by
  have hσζ : 0 ≤ σ ζ := (norm_nonneg _).trans hr
  set A : ℝ := 2 / π * Real.exp (α * (2 * K))
  have hA : 0 ≤ A := by positivity
  set Q' := ∫ w in {w : ℂ | 0 < w.im ∧ w.im ≤ ζ.im}, w.im / ‖z - conj w‖ ^ 2 * σ w
  have h0 : ∀ᵐ w ∂volume.restrict {w : ℂ | 0 < w.im ∧ w.im ≤ ζ.im},
      0 ≤ w.im / ‖z - conj w‖ ^ 2 * σ w ∧
        w.im / ‖z - conj w‖ ^ 2 * σ w ≤ poissonTerm z w * σ w := by
    filter_upwards [ae_restrict_mem (measurableSet_strip _),
      ae_restrict_of_ae_restrict_of_subset (strip_subset _) hσ0] with w hw hσw
    refine ⟨mul_nonneg (div_nonneg hw.1.le (sq_nonneg _)) hσw,
      mul_le_mul_of_nonneg_right ?_ hσw⟩
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_left hz.le) (sq_nonneg _)
  have hQ0 : 0 ≤ Q' := integral_nonneg_of_ae (h0.mono fun _ h ↦ h.1)
  have hQ : Q' ≤ ∫ w in {w : ℂ | 0 < w.im ∧ w.im ≤ ζ.im}, poissonTerm z w * σ w :=
    integral_mono_of_nonneg (h0.mono fun _ h ↦ h.1) (integrableOn_poissonTerm hσ hz _)
      (h0.mono fun _ h ↦ h.2)
  have hexp : Real.exp (α * (jonesExponent σ z ζ).re) ≤
      Real.exp (α * (2 * K)) * Real.exp (-(α * Q')) := by
    rw [← Real.exp_add, Real.exp_le_exp, ← sub_eq_add_neg, ← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ hα.le
    rw [re_jonesExponent hσ hz hζ]
    linarith
  have hker : ‖jonesKernel σ α z ζ * r‖ ≤
      A * (‖z - ζ‖⁻¹ * (ζ.im / ‖z - conj ζ‖) * σ ζ * Real.exp (-(α * Q'))) := by
    rw [norm_mul, norm_jonesKernel hζ]
    calc _ ≤ 2 / π * ‖z - ζ‖⁻¹ * (ζ.im / ‖z - conj ζ‖) *
          (Real.exp (α * (2 * K)) * Real.exp (-(α * Q'))) * σ ζ := by gcongr
      _ = _ := by ring
  have hn : z.im ≤ ‖z - conj ζ‖ := by linarith [im_add_im_le_norm z ζ]
  refine (ENNReal.ofReal_le_ofReal hker).trans ?_
  rw [ENNReal.ofReal_mul hA]
  refine mul_le_mul_right ?_ _
  rcases le_or_gt z.im (2 * ‖z - ζ‖) with h | h
  · refine le_trans ?_ le_self_add
    rw [← ENNReal.ofReal_ofNat 5, ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h5 : ‖z - conj ζ‖ ≤ 5 * ‖z - ζ‖ := by
      have h1 : ‖z - conj z‖ = 2 * z.im := by
        rw [sub_conj, norm_mul, norm_I, mul_one, norm_real,
          Real.norm_of_nonneg (by positivity)]
      have h2 : ‖conj z - conj ζ‖ = ‖z - ζ‖ := by rw [← map_sub, norm_conj]
      have h3 := norm_sub_le_norm_sub_add_norm_sub z (conj z) (conj ζ)
      linarith
    have hinv : ‖z - ζ‖⁻¹ ≤ 5 / ‖z - conj ζ‖ := by
      have h1 : 0 < ‖z - ζ‖ := by linarith
      rw [inv_eq_one_div, div_le_div_iff₀ h1 (hz.trans_le hn), one_mul]
      exact h5
    calc _ ≤ 5 / ‖z - conj ζ‖ * (ζ.im / ‖z - conj ζ‖) * σ ζ * Real.exp (-(α * Q')) := by
          gcongr
      _ = 5 * farTerm σ α z ζ := by simp only [farTerm, Q']; ring
  · refine le_trans ?_ le_add_self
    have hmem : ζ ∈ closedBall z (z.im / 2) := by
      rw [mem_closedBall, dist_comm, dist_eq_norm]; linarith
    simp only [indicator_of_mem hmem]
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (div_nonneg hC hz.le), norm_inv, norm_sub_rev ζ]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : ζ.im / ‖z - conj ζ‖ * σ ζ ≤ C / z.im := by
      rw [div_mul_eq_mul_div, mul_comm ζ.im]
      exact div_le_div₀ hC (hCζ) hz hn
    have h2 : Real.exp (-(α * Q')) ≤ 1 :=
      Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hα.le hQ0))
    calc _ = ‖z - ζ‖⁻¹ * (ζ.im / ‖z - conj ζ‖ * σ ζ) * Real.exp (-(α * Q')) := by ring
      _ ≤ ‖z - ζ‖⁻¹ * (C / z.im) * 1 := by gcongr
      _ = C / z.im * ‖z - ζ‖⁻¹ := by ring

/-- The function of Jones is bounded, with a bound that depends only on `σ` and `α`. -/
theorem exists_norm_jonesSolution_le (hα : 0 < α) (hσ : IntegrableOn σ upperHalfPlaneSet)
    (hC : IsCarlesonHalfPlane
      ((volume.restrict upperHalfPlaneSet).withDensity fun z ↦ ENNReal.ofReal (σ z)))
    (hb : ∃ C : ℝ, ∀ᵐ z ∂volume.restrict upperHalfPlaneSet, σ z * z.im ≤ C) :
    ∃ M : ℝ, ∀ ρ : ℂ → ℂ, (∀ᵐ z ∂volume.restrict upperHalfPlaneSet, ‖ρ z‖ ≤ σ z) →
      ∀ z ∈ upperHalfPlaneSet, ‖jonesSolution σ α ρ z‖ ≤ M := by
  by_cases hσ0 : ∀ᵐ z ∂volume.restrict upperHalfPlaneSet, 0 ≤ σ z
  swap
  · exact ⟨0, fun ρ hρ ↦ (hσ0 (hρ.mono fun _ h ↦ (norm_nonneg _).trans h)).elim⟩
  have hH : MeasurableSet upperHalfPlaneSet := isOpen_upperHalfPlaneSet.measurableSet
  obtain ⟨K, -, hK⟩ := exists_integral_poissonTerm_le hσ hσ0 hC
  obtain ⟨C, hCb⟩ := hb
  set C' := max C 0
  have hC' : 0 ≤ C' := le_max_right _ _
  set A : ℝ := 2 / π * Real.exp (α * (2 * K))
  have hA : 0 ≤ A := by positivity
  refine ⟨A * (5 * α⁻¹ + π * C'), fun ρ hρ z hz ↦ ?_⟩
  have hz : 0 < z.im := hz
  set near : ℂ → ℝ≥0∞ := (closedBall z (z.im / 2)).indicator fun ζ ↦ ‖(ζ - z)⁻¹‖ₑ
  have hnear : Measurable near :=
    Measurable.indicator (by fun_prop) measurableSet_closedBall
  have hpt : ∀ᵐ ζ ∂volume.restrict upperHalfPlaneSet,
      ENNReal.ofReal ‖jonesKernel σ α z ζ * ρ ζ‖ ≤ ENNReal.ofReal A *
        (5 * ENNReal.ofReal (farTerm σ α z ζ) + ENNReal.ofReal (C' / z.im) * near ζ) := by
    filter_upwards [ae_restrict_mem hH, hρ, hCb] with ζ hζ hρζ hCζ
    exact ofReal_norm_jonesKernel_mul_le hα hσ hσ0 hC' hz hζ hρζ
      (hCζ.trans (le_max_left _ _)) (hK ζ hζ)
  have htot : ∫⁻ ζ in upperHalfPlaneSet, ENNReal.ofReal ‖jonesKernel σ α z ζ * ρ ζ‖ ≤
      ENNReal.ofReal (A * (5 * α⁻¹ + π * C')) := by
    refine (lintegral_mono_ae hpt).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_right _ (hnear.const_mul _),
      lintegral_const_mul' _ _ (ENNReal.ofNat_ne_top),
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul hA]
    refine mul_le_mul_right ?_ _
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 5), ENNReal.ofReal_ofNat]
    refine add_le_add (mul_le_mul_right (lintegral_far_le hα hσ hσ0 hz) _) ?_
    have hI : ∫⁻ ζ in upperHalfPlaneSet, near ζ ≤ ENNReal.ofReal (π * z.im) := by
      refine (setLIntegral_le_lintegral _ _).trans_eq ?_
      rw [lintegral_indicator measurableSet_closedBall,
        setLIntegral_closedBall_enorm_inv (half_pos hz).le]
      congr 1
      ring
    refine (mul_le_mul_right hI _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (div_nonneg hC' hz.le)]
    congr 1
    field_simp
  exact (norm_integral_le_lintegral_norm _).trans
    (ENNReal.toReal_le_of_le_ofReal (mul_nonneg hA (by positivity)) htot)

/-- **Theorem 2.** Let `ρ ∈ L¹(ℂ⁺)`, let `|ρ| dA` be a Carleson measure in `ℂ⁺`, and let `ρ Im z` be
bounded in `ℂ⁺`. Then `∂̄u = ρ` has a bounded solution in `ℂ⁺`. (The paper also assumes that `ρ`
vanishes for `|z| > R`, which is not needed.) -/
theorem theorem2 (hρ : IntegrableOn ρ upperHalfPlaneSet)
    (ha : IsCarlesonHalfPlane ((volume.restrict upperHalfPlaneSet).withDensity fun z ↦ ‖ρ z‖ₑ))
    (hb : ∃ C : ℝ, ∀ᵐ z ∂volume.restrict upperHalfPlaneSet, ‖ρ z‖ * z.im ≤ C) :
    ∃ u : ℂ → ℂ, IsWeakDbarSol upperHalfPlaneSet u ρ ∧
      ∃ M : ℝ, ∀ z ∈ upperHalfPlaneSet, ‖u z‖ ≤ M := by
  set σ : ℂ → ℝ := fun z ↦ ‖ρ z‖
  have hσ : IntegrableOn σ upperHalfPlaneSet := hρ.norm
  have hC : IsCarlesonHalfPlane
      ((volume.restrict upperHalfPlaneSet).withDensity fun z ↦ ENNReal.ofReal (σ z)) := by
    simpa only [σ, ofReal_norm] using ha
  have hle : ∀ᵐ z ∂volume.restrict upperHalfPlaneSet, ‖ρ z‖ ≤ σ z := ae_of_all _ fun _ ↦ le_rfl
  obtain ⟨M, hM⟩ := exists_norm_jonesSolution_le one_pos hσ hC hb
  exact ⟨jonesSolution σ 1 ρ,
    isWeakDbarSol_jonesSolution hσ hC hρ.aestronglyMeasurable hle, M, hM ρ hle⟩

end SepSing
