/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Complex.WeakDbar
public import SeparationOfSingularities.Basic
import TauCeti.Analysis.Calculus.Rademacher

/-!
# Reduction to a `∂̄`-problem (Section 1.1)

* A locally Lipschitz function `u` solves `∂̄u = dbar u` in the sense of distributions, where
  `dbar u` is the pointwise derivative, which exists almost everywhere.
* If `χ` is a bounded locally Lipschitz function with `χ = 0` near `S₁` and `χ = 1` near `S₂`, and
  `∂̄u = f ∂̄χ` has a bounded solution for every `f ∈ H^∞(O \ (S₁ ∪ S₂))`, then `(S₁, S₂)` is a
  bs-pair in `O`.
-/

public section

open Complex Set MeasureTheory Metric Filter Topology AnalysisToolkit
open scoped ENNReal ComplexConjugate Real NNReal

namespace SepSing

variable {O S₁ S₂ U₁ U₂ : Set ℂ}

/-- The product of two real functions that are locally Lipschitz on `S` is locally Lipschitz on `S`.
-/
theorem locallyLipschitzOn_mul_real {S : Set ℂ} {u v : ℂ → ℝ} (hu : LocallyLipschitzOn S u)
    (hv : LocallyLipschitzOn S v) : LocallyLipschitzOn S fun z ↦ u z * v z := by
  have hm : LocallyLipschitz fun p : ℝ × ℝ ↦ p.1 * p.2 :=
    (contDiff_fst.mul contDiff_snd : ContDiff ℝ 1 fun p : ℝ × ℝ ↦ p.1 * p.2).locallyLipschitz
  rw [locallyLipschitzOn_iff_restrict] at hu hv ⊢
  exact hm.comp (hu.prodMk hv)

/-- The pointwise `∂̄` of any function is measurable. -/
theorem measurable_dbar (u : ℂ → ℂ) : Measurable (dbar u) :=
  measurable_const.mul ((measurable_fderiv_apply_const ℝ u 1).add
    (measurable_const.mul (measurable_fderiv_apply_const ℝ u I)))

/-- The directional derivatives of a locally Lipschitz function are locally integrable. -/
private theorem locallyIntegrableOn_fderiv_apply {u : ℂ → ℂ} (hO : IsOpen O)
    (hu : LocallyLipschitzOn O u) (e : ℂ) :
    LocallyIntegrableOn (fun z ↦ fderiv ℝ u z e) O := by
  intro x hx
  obtain ⟨K, t, ht, hK⟩ := hu hx
  rw [hO.nhdsWithin_eq hx] at ht
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 ht
  refine ⟨ball x r, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hr), ?_⟩
  refine IntegrableOn.of_bound measure_ball_lt_top
    (measurable_fderiv_apply_const ℝ u e).aestronglyMeasurable (K * ‖e‖) ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
    (norm_fderiv_le_of_lipschitzOn ℝ (isOpen_ball.mem_nhds hz) (hK.mono hball)) (norm_nonneg e))

/-- The pointwise `∂̄` of a locally Lipschitz function is locally integrable. -/
private theorem locallyIntegrableOn_dbar {u : ℂ → ℂ} (hO : IsOpen O)
    (hu : LocallyLipschitzOn O u) : LocallyIntegrableOn (dbar u) O := by
  have h := ((locallyIntegrableOn_fderiv_apply hO hu 1).add
    ((locallyIntegrableOn_fderiv_apply hO hu I).smul I)).smul (1 / 2 : ℂ)
  exact h

/-- Integration by parts against a real Lipschitz function with compact support in the other
factor. -/
private theorem integral_lineDeriv_smul_eq_neg {g : ℂ → ℝ} {K : ℝ≥0} (hg : LipschitzWith K g)
    {α : ℂ → ℂ} (hα : ContDiff ℝ 1 α) (hc : HasCompactSupport α) (e : ℂ) :
    ∫ z, lineDeriv ℝ g z e • α z = -∫ z, g z • fderiv ℝ α z e := by
  have hdα : Continuous fun z ↦ fderiv ℝ α z e :=
    (hα.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have i₁ : Integrable fun z ↦ lineDeriv ℝ g z e • α z :=
    (hg.locallyIntegrable_lineDeriv e).integrable_smul_right_of_hasCompactSupport
      hα.continuous hc
  have i₂ : Integrable fun z ↦ g z • fderiv ℝ α z e :=
    hg.continuous.locallyIntegrable.integrable_smul_right_of_hasCompactSupport hdα
      (hc.fderiv_apply ℝ e)
  have key : ∀ L : ℂ →L[ℝ] ℝ,
      L (∫ z, lineDeriv ℝ g z e • α z) = L (-∫ z, g z • fderiv ℝ α z e) := by
    intro L
    have ha : ContDiff ℝ 1 (L ∘ α) := L.contDiff.comp hα
    have hac : HasCompactSupport (L ∘ α) := hc.comp_left (map_zero L)
    obtain ⟨D, hD⟩ := ha.lipschitzWith_of_hasCompactSupport hac one_ne_zero
    have hL : ∀ z, lineDeriv ℝ (L ∘ α) z (-e) = -L (fderiv ℝ α z e) := fun z ↦ by
      rw [(ha.differentiable one_ne_zero z).lineDeriv_eq_fderiv,
        (L.hasFDerivAt.comp z (hα.differentiable one_ne_zero z).hasFDerivAt).fderiv]
      simp
    rw [map_neg, ← L.integral_comp_comm i₁, ← L.integral_comp_comm i₂]
    have := hg.integral_lineDeriv_mul_eq (μ := volume) hD hac e
    simp only [hL, neg_mul, integral_neg] at this
    simpa only [map_smul, smul_eq_mul, Function.comp_apply, mul_comm] using this
  exact Complex.ext (key reCLM) (key imCLM)

/-- Integration by parts for a locally Lipschitz function and a test function. -/
private theorem integral_fderiv_mul_eq_neg {u α : ℂ → ℂ} (hO : IsOpen O)
    (hu : LocallyLipschitzOn O u) (hα : ContDiff ℝ 1 α) (hc : HasCompactSupport α)
    (hs : tsupport α ⊆ O) (e : ℂ) :
    ∫ z, fderiv ℝ u z e * α z = -∫ z, u z * fderiv ℝ α z e := by
  obtain ⟨r, hr, hQO⟩ := hc.isCompact.exists_cthickening_subset_open hO hs
  set Q' := cthickening r (tsupport α)
  obtain ⟨K, hK⟩ := (hu.mono hQO).exists_lipschitzOnWith_of_compact hc.isCompact.cthickening
  obtain ⟨g₁, hg₁, he₁⟩ := (reCLM.lipschitzWith.comp_lipschitzOnWith hK).extend_real
  obtain ⟨g₂, hg₂, he₂⟩ := (imCLM.lipschitzWith.comp_lipschitzOnWith hK).extend_real
  have hu' : ∀ z ∈ Q', u z = g₁ z + g₂ z * I := fun z hz ↦ by
    have a : (u z).re = g₁ z := he₁ hz
    have b : (u z).im = g₂ z := he₂ hz
    rw [← a, ← b, re_add_im]
  have hnhds : ∀ z ∈ tsupport α, Q' ∈ 𝓝 z := fun z hz ↦
    mem_of_superset (ball_mem_nhds z hr) ((ball_subset_closedBall).trans
      (closedBall_subset_cthickening hz r))
  have hR : ∀ z, u z * fderiv ℝ α z e
      = g₁ z • fderiv ℝ α z e + I * (g₂ z • fderiv ℝ α z e) := fun z ↦ by
    by_cases hz : z ∈ tsupport α
    · rw [hu' z (mem_of_mem_nhds (hnhds z hz)), real_smul, real_smul]; ring
    · simp [fderiv_of_notMem_tsupport ℝ hz]
  have hL : ∀ᵐ z, fderiv ℝ u z e * α z
      = lineDeriv ℝ g₁ z e • α z + I * (lineDeriv ℝ g₂ z e • α z) := by
    filter_upwards [hg₁.ae_differentiableAt (μ := volume),
      hg₂.ae_differentiableAt (μ := volume)] with z d₁ d₂
    by_cases hz : z ∈ tsupport α
    · have he : u =ᶠ[𝓝 z] fun w ↦ (g₁ w : ℂ) + (g₂ w : ℂ) * I :=
        mem_of_superset (hnhds z hz) hu'
      have hder : HasFDerivAt (fun w ↦ (g₁ w : ℂ) + (g₂ w : ℂ) * I)
          (ofRealCLM.comp (fderiv ℝ g₁ z) + (ofRealCLM.comp (fderiv ℝ g₂ z)).smulRight I) z :=
        (ofRealCLM.hasFDerivAt.comp z d₁.hasFDerivAt).add
          ((ofRealCLM.hasFDerivAt.comp z d₂.hasFDerivAt).mul_const' I)
      rw [he.fderiv_eq, hder.fderiv, d₁.lineDeriv_eq_fderiv, d₂.lineDeriv_eq_fderiv,
        real_smul, real_smul]
      simp
      ring
    · simp [image_eq_zero_of_notMem_tsupport hz]
  have hdα : Continuous fun z ↦ fderiv ℝ α z e :=
    (hα.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have i₂ : ∀ g : ℂ → ℝ, Continuous g → Integrable fun z ↦ g z • fderiv ℝ α z e :=
    fun g hg ↦ hg.locallyIntegrable.integrable_smul_right_of_hasCompactSupport hdα
      (hc.fderiv_apply ℝ e)
  have K₁ : LipschitzWith (‖reCLM‖₊ * K) g₁ := hg₁
  have K₂ : LipschitzWith (‖imCLM‖₊ * K) g₂ := hg₂
  have j₁ : Integrable fun z ↦ lineDeriv ℝ g₁ z e • α z :=
    (K₁.locallyIntegrable_lineDeriv e).integrable_smul_right_of_hasCompactSupport
      hα.continuous hc
  have j₂ : Integrable fun z ↦ lineDeriv ℝ g₂ z e • α z :=
    (K₂.locallyIntegrable_lineDeriv e).integrable_smul_right_of_hasCompactSupport
      hα.continuous hc
  rw [integral_congr_ae hL, integral_congr_ae (ae_of_all _ hR),
    integral_add j₁ (j₂.const_mul I),
    integral_add (i₂ g₁ K₁.continuous) ((i₂ g₂ K₂.continuous).const_mul I),
    integral_const_mul, integral_const_mul, integral_lineDeriv_smul_eq_neg K₁ hα hc,
    integral_lineDeriv_smul_eq_neg K₂ hα hc]
  ring

/-- Weak holomorphy on two open sets gives one holomorphic representative on their union. -/
private theorem exists_differentiableOn_ae_eq_union {A B : Set ℂ} {w : ℂ → ℂ} (hA : IsOpen A)
    (hB : IsOpen B) (hwA : IsWeakDbarSol A w 0) (hwB : IsWeakDbarSol B w 0) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (A ∪ B) ∧ w =ᵐ[volume.restrict (A ∪ B)] H := by
  classical
  obtain ⟨F, hF, eF⟩ := hwA.exists_differentiableOn_ae_eq hA
  obtain ⟨G, hG, eG⟩ := hwB.exists_differentiableOn_ae_eq hB
  have hFG : EqOn F G (A ∩ B) := by
    refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ (hA.inter hB)
      (hF.continuousOn.mono inter_subset_left) (hG.continuousOn.mono inter_subset_right)
    have a : w =ᵐ[volume.restrict (A ∩ B)] F :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_left eF
    have b : w =ᵐ[volume.restrict (A ∩ B)] G :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_right eG
    exact a.symm.trans b
  have h₁ : EqOn (A.piecewise F G) F A := piecewise_eqOn A F G
  have h₂ : EqOn (A.piecewise F G) G B := fun z hz ↦ by
    by_cases hzA : z ∈ A
    · rw [h₁ hzA, hFG ⟨hzA, hz⟩]
    · exact piecewise_eq_of_notMem A F G hzA
  refine ⟨A.piecewise F G, (hF.congr h₁).union_of_isOpen (hG.congr h₂) hA hB, ?_⟩
  refine (ae_restrict_union_iff _ _ _).2 ⟨?_, ?_⟩
  · filter_upwards [eF, ae_restrict_mem hA.measurableSet] with z e hz
    rw [e, h₁ hz]
  · filter_upwards [eG, ae_restrict_mem hB.measurableSet] with z e hz
    rw [e, h₂ hz]

/-- `∂̄χ = 0` where the real function `χ` is constant on an open set. -/
private theorem dbar_cplx_eq_zero_of_const {U : Set ℂ} {χ : ℂ → ℝ} {a : ℝ} (hO : IsOpen O)
    (hU : IsOpen U) (ha : ∀ z ∈ O ∩ U, χ z = a) : ∀ z ∈ O ∩ U, dbar (cplx χ) z = 0 := by
  intro z hz
  have he : cplx χ =ᶠ[𝓝 z] fun _ ↦ (a : ℂ) :=
    mem_of_superset ((hO.inter hU).mem_nhds hz) fun w hw ↦ by simp [ha w hw]
  simp [dbar, he.fderiv_eq]

/-- Where `χ` is constant, a solution of `∂̄u = f ∂̄χ` is a weak solution of `∂̄u = 0`. -/
private theorem isWeakDbarSol_zero_of_const {U V : Set ℂ} {χ : ℂ → ℝ} {a : ℝ} {f u : ℂ → ℂ}
    (hO : IsOpen O) (hU : IsOpen U) (ha : ∀ z ∈ O ∩ U, χ z = a)
    (hu : IsWeakDbarSol V u fun z ↦ f z * dbar (cplx χ) z) (hV : IsOpen V) (hVU : V ⊆ O ∩ U) :
    IsWeakDbarSol V u 0 :=
  hu.congr hV.measurableSet (eqOn_refl _ _) fun z hz ↦ by
    simp [dbar_cplx_eq_zero_of_const hO hU ha z (hVU hz)]

/-- Gluing: `O \ T` is covered by `A` and by the part of `O \ T` in the neighbourhood `U` of the
other set `S`. -/
private theorem exists_differentiableOn_ae_eq_diff {A G U S : Set ℂ} {w : ℂ → ℂ} (hA : IsOpen A)
    (hG : IsOpen G) (hU : IsOpen U) (hSU : S ⊆ U) (hsub : A ⊆ G)
    (hcov : ∀ z ∈ G, z ∉ S → z ∈ A) (hwA : IsWeakDbarSol A w 0)
    (hwB : IsWeakDbarSol (G ∩ U) w 0) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H G ∧ w =ᵐ[volume.restrict G] H := by
  have cov : A ∪ G ∩ U = G := by
    refine Subset.antisymm (union_subset hsub inter_subset_left) fun z hz ↦ ?_
    by_cases h : z ∈ S
    exacts [Or.inr ⟨hz, hSU h⟩, Or.inl (hcov z hz h)]
  have := exists_differentiableOn_ae_eq_union hA (hG.inter hU) hwA hwB
  rwa [cov] at this

/-- A holomorphic representative of an almost everywhere bounded function is in `H^∞`. -/
private theorem isHInf_of_ae_repr {V W : Set ℂ} {g F : ℂ → ℂ} {C : ℝ} (hV : IsOpen V) (hVW : V ⊆ W)
    (hF : DifferentiableOn ℂ F V) (he : g =ᵐ[volume.restrict V] F)
    (hg : ∀ᵐ z ∂volume.restrict W, ‖g z‖ ≤ C) : IsHInf F V := by
  refine isHInf_of_ae_bound hV hF (M := C) ?_
  filter_upwards [he, ae_restrict_of_ae_restrict_of_subset hVW hg] with z h1 h2
  exact h1 ▸ h2

/-- A locally Lipschitz function on an open set is a weak solution of `∂̄u = dbar u`. -/
theorem isWeakDbarSol_dbar_of_locallyLipschitzOn {u : ℂ → ℂ} (hO : IsOpen O)
    (hu : LocallyLipschitzOn O u) : IsWeakDbarSol O u (dbar u) := by
  refine ⟨hu.continuousOn.locallyIntegrableOn hO.measurableSet,
    locallyIntegrableOn_dbar hO hu, fun α hα hc hs ↦ ?_⟩
  have hα1 : ContDiff ℝ 1 α := hα.of_le (by exact_mod_cast le_top)
  have h1 := integral_fderiv_mul_eq_neg hO hu hα1 hc hs 1
  have hI := integral_fderiv_mul_eq_neg hO hu hα1 hc hs I
  have hint₁ : ∀ e : ℂ, Integrable fun z ↦ u z * fderiv ℝ α z e := fun e ↦ by
    have := (hu.continuousOn.locallyIntegrableOn (μ := volume) hO.measurableSet)
    refine (integrableOn_iff_integrable_of_support_subset (s := tsupport α) ?_).1 ?_
    · refine (Function.support_mul_subset_right _ _).trans fun z hz ↦ ?_
      exact support_fderiv_subset ℝ fun h ↦ hz (by simp [h])
    · exact ((hu.continuousOn.mono hs).mul
        ((hα1.continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousOn
          ).integrableOn_compact hc
  have hint₂ : ∀ e : ℂ, Integrable fun z ↦ fderiv ℝ u z e * α z := fun e ↦ by
    have hl : LocallyIntegrableOn (fun z ↦ fderiv ℝ u z e) O :=
      locallyIntegrableOn_fderiv_apply hO hu e
    refine (integrableOn_iff_integrable_of_support_subset (s := tsupport α) ?_).1 ?_
    · exact (Function.support_mul_subset_right _ _).trans (subset_tsupport α)
    · exact (hl.integrableOn_compact_subset hs hc).mul_continuousOn hα.continuous.continuousOn hc
  have e₁ : ∀ z, u z * dbar α z =
      (1 / 2 : ℂ) * (u z * fderiv ℝ α z 1 + I * (u z * fderiv ℝ α z I)) := fun z ↦ by
    simp only [dbar]; ring
  have e₂ : ∀ z, dbar u z * α z =
      (1 / 2 : ℂ) * (fderiv ℝ u z 1 * α z + I * (fderiv ℝ u z I * α z)) := fun z ↦ by
    simp only [dbar]; ring
  simp_rw [e₁, e₂]
  rw [integral_const_mul, integral_const_mul, integral_add (hint₁ 1) ((hint₁ I).const_mul I),
    integral_add (hint₂ 1) ((hint₂ I).const_mul I), integral_const_mul, integral_const_mul, h1, hI]
  ring

/-- `2 |∂̄χ| = |∇χ|` for a real function `χ` (also where `χ` is not differentiable: both sides are
`0`). -/
theorem two_mul_norm_dbar_cplx (χ : ℂ → ℝ) (z : ℂ) :
    2 * ‖dbar (cplx χ) z‖ = ‖fderiv ℝ χ z‖ := by
  set a : ℝ := fderiv ℝ χ z 1
  set b : ℝ := fderiv ℝ χ z I
  have hL : fderiv ℝ χ z = InnerProductSpace.toDual ℝ ℂ (a + b * I) := by
    refine ContinuousLinearMap.ext fun w ↦ ?_
    have hw : w = w.re • (1 : ℂ) + w.im • I := by apply Complex.ext <;> simp
    conv_lhs => rw [hw]
    rw [map_add, map_smul, map_smul, InnerProductSpace.toDual_apply_apply, Complex.inner]
    simp [a, b, Complex.mul_re, mul_comm]
  have hd : dbar (cplx χ) z = (1 / 2 : ℂ) * (a + b * I) := by
    simp only [dbar, fderiv_cplx, ContinuousLinearMap.comp_apply, ofRealCLM_apply, a, b]
    ring
  rw [hd, hL, LinearIsometryEquiv.norm_map, norm_mul]
  norm_num
  ring

/-- **Section 1.1.** Let `χ` be bounded and locally Lipschitz in `O`, `χ = 0` near `S₁` and `χ = 1`
near `S₂`. If for every `f ∈ H^∞(O \ S)` the equation `∂̄u = f ∂̄χ` has a bounded solution in `O`,
then `(S₁, S₂)` is a bs-pair in `O`. (On `S = S₁ ∪ S₂` the values of `f` do not matter, because
`∂̄χ = 0` there.) -/
theorem isBSPair_of_exists_bounded_solution (hO : IsOpen O) (h₁ : IsRelClosed S₁ O)
    (h₂ : IsRelClosed S₂ O) {χ : ℂ → ℝ} (hχ : LocallyLipschitzOn O χ)
    (hb : ∃ C : ℝ, ∀ z ∈ O, |χ z| ≤ C) (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (hSU₁ : S₁ ⊆ U₁)
    (hSU₂ : S₂ ⊆ U₂) (hχ₁ : ∀ z ∈ O ∩ U₁, χ z = 0) (hχ₂ : ∀ z ∈ O ∩ U₂, χ z = 1)
    (h : ∀ f : ℂ → ℂ, IsHInf f (O \ (S₁ ∪ S₂)) →
      ∃ u : ℂ → ℂ, IsWeakDbarSol O u (fun z ↦ f z * dbar (cplx χ) z) ∧
        ∃ M : ℝ, ∀ᵐ z ∂volume.restrict O, ‖u z‖ ≤ M) :
    IsBSPair O S₁ S₂ := by
  classical
  intro f hf
  obtain ⟨u, hu, M, hM⟩ := h f hf
  set A : Set ℂ := O \ (S₁ ∪ S₂)
  have hA : IsOpen A := by
    have : A = (O \ S₁) ∩ (O \ S₂) := sdiff_inter_sdiff.symm
    exact this ▸ (h₁.isOpen_diff hO).inter (h₂.isOpen_diff hO)
  have hAO : A ⊆ O := sdiff_subset
  set ft : ℂ → ℂ := A.indicator f
  have hft : ∀ z ∈ A, ft z = f z := fun z hz ↦ indicator_of_mem hz f
  set f₂ : ℂ → ℂ := fun z ↦ ft z * cplx χ z - u z with hf₂
  set f₁ : ℂ → ℂ := fun z ↦ ft z - f₂ z with hf₁
  -- `∂̄(fχ) = f ∂̄χ` weakly on `O \ S`
  have hχA : LocallyLipschitzOn A (cplx χ) := by
    have h := locallyLipschitzOn_iff_restrict.1 (hχ.mono hAO)
    exact locallyLipschitzOn_iff_restrict.2 (ofRealCLM.lipschitzWith.locallyLipschitz.comp h)
  have hfχ := (isWeakDbarSol_dbar_of_locallyLipschitzOn hA hχA).mul_of_differentiableOn hA
    hf.differentiableOn
  have h₂A : IsWeakDbarSol A f₂ 0 := by
    refine (hfχ.sub (hu.mono hAO)).congr hA.measurableSet (fun z hz ↦ ?_) fun z _ ↦ by simp
    simp [hf₂, hft z hz]
  have h₁A : IsWeakDbarSol A f₁ 0 := by
    have h := (hf.differentiableOn.isWeakDbarSol_zero hA).sub h₂A
    rw [sub_zero] at h
    exact h.congr hA.measurableSet (fun z hz ↦ by simp [hf₁, hft z hz]) (eqOn_refl _ _)
  -- the equations near `S₁` and near `S₂`
  have h₂B : IsWeakDbarSol ((O \ S₂) ∩ U₁) f₂ 0 := by
    have hB : IsOpen ((O \ S₂) ∩ U₁) := (h₂.isOpen_diff hO).inter hU₁
    have hsub : (O \ S₂) ∩ U₁ ⊆ O := inter_subset_left.trans sdiff_subset
    have h := (isWeakDbarSol_zero_of_const hO hU₁ hχ₁ (hu.mono hsub)
      hB fun z hz ↦ ⟨hz.1.1, hz.2⟩).neg
    rw [neg_zero] at h
    refine h.congr hB.measurableSet (fun z hz ↦ ?_) (eqOn_refl _ _)
    simp [hf₂, hχ₁ z ⟨hz.1.1, hz.2⟩]
  have h₁B : IsWeakDbarSol ((O \ S₁) ∩ U₂) f₁ 0 := by
    have hB : IsOpen ((O \ S₁) ∩ U₂) := (h₁.isOpen_diff hO).inter hU₂
    refine (isWeakDbarSol_zero_of_const hO hU₂ hχ₂ (hu.mono (inter_subset_left.trans sdiff_subset))
      hB fun z hz ↦ ⟨hz.1.1, hz.2⟩).congr hB.measurableSet
      (fun z hz ↦ ?_) (eqOn_refl _ _)
    simp [hf₁, hf₂, hχ₂ z ⟨hz.1.1, hz.2⟩]
  have hA₁ : A ⊆ O \ S₁ := sdiff_subset_sdiff_right subset_union_left
  have hA₂ : A ⊆ O \ S₂ := sdiff_subset_sdiff_right subset_union_right
  obtain ⟨F₁, hF₁, he₁⟩ := exists_differentiableOn_ae_eq_diff hA (h₁.isOpen_diff hO) hU₂ hSU₂
    hA₁ (fun z hz hz₂ ↦ ⟨hz.1, not_or.2 ⟨hz.2, hz₂⟩⟩) h₁A h₁B
  obtain ⟨F₂, hF₂, he₂⟩ := exists_differentiableOn_ae_eq_diff hA (h₂.isOpen_diff hO) hU₁ hSU₁
    hA₂ (fun z hz hz₁ ↦ ⟨hz.1, not_or.2 ⟨hz₁, hz.2⟩⟩) h₂A h₂B
  -- boundedness
  obtain ⟨Cf, hCf⟩ := hf.exists_bound
  obtain ⟨Cχ, hCχ⟩ := hb
  have hftb : ∀ z, ‖ft z‖ ≤ max Cf 0 := fun z ↦ by
    by_cases hz : z ∈ A
    · exact (hft z hz).symm ▸ (hCf z hz).trans (le_max_left _ _)
    · simp [ft, indicator_of_notMem hz]
  have hf₂b : ∀ᵐ z ∂volume.restrict O, ‖f₂ z‖ ≤ max Cf 0 * Cχ + M := by
    filter_upwards [hM, ae_restrict_mem hO.measurableSet] with z hz hzO
    refine (norm_sub_le _ _).trans (add_le_add ?_ hz)
    rw [norm_mul, cplx_apply, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (hftb z) (hCχ z hzO) (abs_nonneg _) (le_max_right _ _)
  have hf₁b : ∀ᵐ z ∂volume.restrict O, ‖f₁ z‖ ≤ max Cf 0 + (max Cf 0 * Cχ + M) := by
    filter_upwards [hf₂b] with z hz
    exact (norm_sub_le _ _).trans (add_le_add (hftb z) hz)
  refine ⟨F₁, F₂, isHInf_of_ae_repr (h₁.isOpen_diff hO) sdiff_subset hF₁ he₁ hf₁b,
    isHInf_of_ae_repr (h₂.isOpen_diff hO) sdiff_subset hF₂ he₂ hf₂b, ?_⟩
  -- the sum
  have hsum : f =ᵐ[volume.restrict A] fun z ↦ F₁ z + F₂ z := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hA₁ he₁,
      ae_restrict_of_ae_restrict_of_subset hA₂ he₂, ae_restrict_mem hA.measurableSet]
      with z e1 e2 hz
    rw [← e1, ← e2, ← hft z hz]
    simp [hf₁]
  exact Measure.eqOn_open_of_ae_eq hsum hA hf.differentiableOn.continuousOn
    ((hF₁.mono hA₁).add (hF₂.mono hA₂)).continuousOn

end SepSing
