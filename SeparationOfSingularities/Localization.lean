/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module


public import SeparationOfSingularities.Basic
public import TauCeti.Analysis.Complex.Pompeiu.Basic
import AnalysisToolkit.Complex.CauchyTransform
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Complex.Pompeiu.Pointwise

/-!
# Localization of singularities

The results that the paper quotes from [HN01] and that are proved with the Vitushkin operator
`T_κ f = κ f - C[f ∂̄κ]`, where `C` is the Cauchy transform and `κ` a smooth function with compact
support:

* the *preseparation* `f = T + r`, where the singularities of `T` are in `supp κ` and those of `r`
  are off the set where `κ = 1` (Corollary 3.3 of [HN01], used in Section 3.2);
* sets at a positive distance form a bs-pair;
* the bs-property depends only on the germs of `S₁` and `S₂` at `k = Clos S₁ ∩ Clos S₂`.
-/

@[expose] public noncomputable section

open Complex Set MeasureTheory Metric Filter Topology AnalysisToolkit
open scoped ENNReal Real

namespace SepSing

variable {O S S₁ S₂ v : Set ℂ}

/-! ### Auxiliary facts -/

/-- The union of two relatively closed sets is relatively closed. -/
private theorem IsRelClosed.union (h₁ : IsRelClosed S₁ O) (h₂ : IsRelClosed S₂ O) :
    IsRelClosed (S₁ ∪ S₂) O := by
  obtain ⟨F₁, hF₁, rfl⟩ := h₁
  obtain ⟨F₂, hF₂, rfl⟩ := h₂
  exact ⟨F₁ ∪ F₂, hF₁.union hF₂, (inter_union_distrib_left _ _ _).symm⟩

/-- A relatively closed set minus an open set is relatively closed. -/
private theorem IsRelClosed.diff (h : IsRelClosed S O) (hv : IsOpen v) :
    IsRelClosed (S \ v) O := by
  obtain ⟨F, hF, rfl⟩ := h
  exact ⟨F ∩ vᶜ, hF.inter hv.isClosed_compl, by rw [sdiff_eq, inter_assoc]⟩

/-- A function of class `H^∞` on two open sets is of class `H^∞` on their union. -/
private theorem isHInf_union {f : ℂ → ℂ} {A B : Set ℂ} (hA : IsOpen A) (hB : IsOpen B)
    (h₁ : IsHInf f A) (h₂ : IsHInf f B) : IsHInf f (A ∪ B) := by
  obtain ⟨C, hC⟩ := h₁.exists_bound
  obtain ⟨D, hD⟩ := h₂.exists_bound
  refine ⟨h₁.differentiableOn.union_of_isOpen h₂.differentiableOn hA hB, max C D, ?_⟩
  rintro z (hz | hz)
  exacts [(hC z hz).trans (le_max_left _ _), (hD z hz).trans (le_max_right _ _)]

/-- A compact set and a closed set that are disjoint are at a positive distance. -/
private theorem exists_pos_forall_le_dist (h : Disjoint (closure S₁) (closure S₂))
    (h₁ : IsCompact (closure S₁)) (h₂ : IsClosed (closure S₂)) :
    ∃ d : ℝ, 0 < d ∧ ∀ x ∈ S₁, ∀ y ∈ S₂, d ≤ dist x y := by
  obtain ⟨d, hd, hdis⟩ := h.exists_thickenings h₁ h₂
  refine ⟨d, hd, fun x hx y hy ↦ le_of_not_gt fun hlt ↦ disjoint_left.1 hdis ?_
    (self_subset_thickening hd _ (subset_closure hy))⟩
  exact mem_thickening_iff.2 ⟨x, subset_closure hx, by rwa [dist_comm]⟩

/-- The Cauchy transform of a bounded function with bounded support is bounded in the plane. -/
theorem exists_norm_cauchyTransform_le {ρ : ℂ → ℂ} {M R : ℝ} (hM : ∀ᵐ z, ‖ρ z‖ ≤ M)
    (hR : Function.support ρ ⊆ closedBall 0 R) :
    ∃ C : ℝ, ∀ w, ‖TauCeti.cauchyTransform ρ w‖ ≤ C := by
  obtain ⟨R', hR'0, hR'⟩ : ∃ R' : ℝ, 0 < R' ∧ Function.support ρ ⊆ closedBall 0 R' :=
    ⟨max R 1, by positivity, hR.trans (closedBall_subset_closedBall (le_max_left _ _))⟩
  have hM0 : 0 ≤ M := let ⟨_, hz⟩ := hM.exists; (norm_nonneg _).trans hz
  refine ⟨2 * M * (R' + 2 * R'), fun w ↦ ?_⟩
  rcases le_or_gt ‖w‖ (2 * R') with hw | hw
  · exact norm_cauchyTransform_le_of_support_subset hR'0.le hM hR' (by simpa using hw)
  have hb : ∀ᵐ z, ‖(w - z)⁻¹ • ρ z‖ ≤ (closedBall (0 : ℂ) R').indicator (fun _ ↦ M / R') z := by
    filter_upwards [hM] with z hz
    by_cases hzm : z ∈ closedBall (0 : ℂ) R'
    · have hzn : ‖z‖ ≤ R' := by simpa using hzm
      have hwz : R' ≤ ‖w - z‖ := by linarith [norm_sub_norm_le w z]
      rw [indicator_of_mem hzm, norm_smul, norm_inv, div_eq_inv_mul]
      gcongr
    · have hρ : ρ z = 0 := Function.notMem_support.1 fun h ↦ hzm (hR' h)
      simp [hρ, hzm]
  have hint : Integrable ((closedBall (0 : ℂ) R').indicator fun _ ↦ M / R') :=
    (integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const measure_closedBall_lt_top.ne)
  have h := norm_integral_le_of_norm_le hint hb
  have hvol : volume.real (closedBall (0 : ℂ) R') = π * R' ^ 2 := by
    rw [measureReal_def, Complex.volume_closedBall]
    simp [hR'0.le, mul_comm]
  rw [integral_indicator_const _ measurableSet_closedBall, hvol, smul_eq_mul] at h
  rw [TauCeti.cauchyTransform_apply, TauCeti.norm_pi_inv_smul]
  have := Real.pi_pos
  calc π⁻¹ * ‖∫ z, (w - z)⁻¹ • ρ z‖ ≤ π⁻¹ * (π * R' ^ 2 * (M / R')) := by gcongr
    _ = M * R' := by field_simp
    _ ≤ 2 * M * (R' + 2 * R') := by nlinarith [mul_nonneg hM0 hR'0.le]

/-- **Preseparation** (the Vitushkin operator; Corollary 3.3 of [HN01]). Let `f ∈ H^∞(O \ S)` and
let `κ` be a function of class `C¹` with compact support. Then `f = T + r` in `O \ S`, where `T` is
bounded and analytic in `O \ S` and off the support of `κ`, and `r` is bounded and analytic in `O \
S` and near the points of `O` in the interior of `{κ = 1}`. -/
theorem exists_preseparation (hO : IsOpen O) (hS : IsRelClosed S O) {f : ℂ → ℂ}
    (hf : IsHInf f (O \ S)) {κ : ℂ → ℝ} (hκ : ContDiff ℝ 1 κ) (hc : HasCompactSupport κ) :
    ∃ T r : ℂ → ℂ, IsHInf T ((tsupport κ)ᶜ ∪ (O \ S)) ∧
      IsHInf r (O \ (S \ interior {z | κ z = 1})) ∧ ∀ z ∈ O \ S, f z = T z + r z := by
  have hU : IsOpen (O \ S) := hS.isOpen_diff hO
  obtain ⟨C, hC⟩ := hf.exists_bound
  set g : ℂ → ℂ := (O \ S).indicator f with hg
  have hgC : ∀ z, ‖g z‖ ≤ max C 0 := fun z ↦ by
    by_cases hz : z ∈ O \ S
    · rw [hg, indicator_of_mem hz]; exact (hC z hz).trans (le_max_left _ _)
    · simp [hg, hz]
  have hgm : AEStronglyMeasurable g volume :=
    (aestronglyMeasurable_indicator_iff hU.measurableSet).2
      (hf.differentiableOn.continuousOn.aestronglyMeasurable hU.measurableSet)
  have hκc : ContDiff ℝ 1 (cplx κ) := Complex.ofRealCLM.contDiff.comp hκ
  have hcc : HasCompactSupport (cplx κ) := hc.comp_left Complex.ofReal_zero
  set ρ : ℂ → ℂ := fun z ↦ g z * dbar (cplx κ) z with hρ
  obtain ⟨D, hD⟩ := (hasCompactSupport_dbar hcc).exists_bound_of_continuous (continuous_dbar hκc)
  have hρM : ∀ z, ‖ρ z‖ ≤ max C 0 * D := fun z ↦ by
    rw [hρ, norm_mul]
    exact mul_le_mul (hgC z) (hD z) (norm_nonneg _) (le_max_right _ _)
  have hρc : HasCompactSupport ρ := (hasCompactSupport_dbar hcc).mul_left
  have hρm : AEStronglyMeasurable ρ volume :=
    hgm.mul (continuous_dbar hκc).aestronglyMeasurable
  obtain ⟨R, hR⟩ := hρc.isCompact.isBounded.subset_closedBall 0
  have hsupp : Function.support ρ ⊆ closedBall 0 R := (subset_tsupport ρ).trans hR
  have hρi : Integrable ρ := (integrableOn_iff_integrable_of_support_subset hsupp).1
    (IntegrableOn.of_bound measure_closedBall_lt_top hρm.restrict _ (ae_of_all _ hρM))
  set Cρ := TauCeti.cauchyTransform ρ
  have hcont : Continuous Cρ :=
    TauCeti.continuous_cauchyTransform_of_norm_le hρm hsupp (ae_of_all _ hρM)
  obtain ⟨B, hB⟩ := exists_norm_cauchyTransform_le (ae_of_all _ hρM) hsupp
  obtain ⟨K, hK⟩ := hc.exists_bound_of_continuous hκ.continuous
  have hweak : ∀ W : Set ℂ, IsWeakDbarSol W Cρ ρ := isWeakDbarSol_cauchyTransform hρi
  have hzero : ∀ W : Set ℂ, IsOpen W → (∀ z ∈ W, dbar (cplx κ) z = 0) →
      DifferentiableOn ℂ Cρ W := fun W hW h0 ↦
    ((hweak W).congr (g' := 0) hW.measurableSet (fun _ _ ↦ rfl) fun z hz ↦ by
      simp [hρ, h0 z hz]).differentiableOn hW hcont.continuousOn
  set T : ℂ → ℂ := fun z ↦ cplx κ z * g z - Cρ z with hT
  have hTU : DifferentiableOn ℂ T (O \ S) := by
    have hfc : ContDiffOn ℝ 1 f (O \ S) :=
      (hf.differentiableOn.contDiffOn hU).restrict_scalars ℝ
    have hprod : ContDiffOn ℝ 1 (fun z ↦ cplx κ z * f z) (O \ S) := hκc.contDiffOn.mul hfc
    have h1 := (isWeakDbarSol_of_contDiffOn hU hprod).sub (hweak (O \ S))
    have hTeq : ∀ z ∈ O \ S, T z = cplx κ z * f z - Cρ z := fun z hz ↦ by
      simp only [hT, hg, indicator_of_mem hz]
    refine DifferentiableOn.congr ?_ hTeq
    refine (h1.congr (g' := 0) hU.measurableSet (fun _ _ ↦ rfl) fun z hz ↦ ?_).differentiableOn hU
      (hprod.continuousOn.sub hcont.continuousOn)
    have hfz : DifferentiableAt ℂ f z := hf.differentiableOn.differentiableAt (hU.mem_nhds hz)
    rw [Pi.sub_apply, dbar_mul (hκc.differentiable one_ne_zero z) (hfz.restrictScalars ℝ),
      dbar_eq_zero_of_differentiableAt hfz]
    simp only [hρ, hg, indicator_of_mem hz, Pi.zero_apply]
    ring
  have hTc : DifferentiableOn ℂ T (tsupport κ)ᶜ := by
    have hW : IsOpen (tsupport κ)ᶜ := (isClosed_tsupport κ).isOpen_compl
    have h0 : ∀ z ∈ (tsupport κ)ᶜ, dbar (cplx κ) z = 0 := fun z hz ↦ by
      have : cplx κ =ᶠ[𝓝 z] fun _ ↦ 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hz] with x hx
        simp [hx]
      rw [dbar_congr this, dbar_const]
    refine (hzero _ hW h0).neg.congr fun z hz ↦ ?_
    simp [hT, image_eq_zero_of_notMem_tsupport hz]
  have hTb : ∀ z, ‖T z‖ ≤ K * max C 0 + B := fun z ↦ by
    refine (norm_sub_le _ _).trans (add_le_add ?_ (hB z))
    rw [norm_mul, cplx_apply, Complex.norm_real]
    exact mul_le_mul (hK z) (hgC z) (norm_nonneg _) ((norm_nonneg _).trans (hK z))
  have hrb : ∀ z, ‖g z - T z‖ ≤ max C 0 + (K * max C 0 + B) := fun z ↦
    (norm_sub_le _ _).trans (add_le_add (hgC z) (hTb z))
  have hrU : DifferentiableOn ℂ (fun z ↦ g z - T z) (O \ S) :=
    (hf.differentiableOn.sub hTU).congr fun z hz ↦ by
      simp only [hg, indicator_of_mem hz, Pi.sub_apply]
  have hrI : DifferentiableOn ℂ (fun z ↦ g z - T z) (O ∩ interior {z | κ z = 1}) := by
    have h0 : ∀ z ∈ O ∩ interior {z | κ z = 1}, dbar (cplx κ) z = 0 := fun z hz ↦ by
      have : cplx κ =ᶠ[𝓝 z] fun _ ↦ 1 := by
        filter_upwards [mem_interior_iff_mem_nhds.1 hz.2] with x (hx : κ x = 1)
        simp [hx]
      rw [dbar_congr this, dbar_const]
    refine (hzero _ (hO.inter isOpen_interior) h0).congr fun z hz ↦ ?_
    have h1 : κ z = 1 := interior_subset (s := {z | κ z = 1}) hz.2
    simp [hT, h1]
  have hsets : O \ (S \ interior {z | κ z = 1}) = (O \ S) ∪ (O ∩ interior {z | κ z = 1}) := by
    rw [Set.sdiff_sdiff_right]
  refine ⟨T, fun z ↦ g z - T z, ⟨?_, _, fun z _ ↦ hTb z⟩, ⟨?_, _, fun z _ ↦ hrb z⟩,
    fun z hz ↦ ?_⟩
  · exact hTc.union_of_isOpen hTU (isClosed_tsupport κ).isOpen_compl hU
  · rw [hsets]
    exact hrU.union_of_isOpen hrI hU (hO.inter isOpen_interior)
  · simp only [hg, indicator_of_mem hz, add_sub_cancel]

/-- Sets separated by a smooth cutoff form a bs-pair. -/
private theorem isBSPair_of_cutoff (hO : IsOpen O) (h₁ : IsRelClosed S₁ O)
    (h₂ : IsRelClosed S₂ O) {κ : ℂ → ℝ} (hκ : ContDiff ℝ 1 κ) (hc : HasCompactSupport κ)
    (hS₁ : S₁ ⊆ interior {z | κ z = 1}) (hS₂ : Disjoint (tsupport κ) S₂) : IsBSPair O S₁ S₂ := by
  intro f hf
  obtain ⟨T, r, hT, hr, hsum⟩ := exists_preseparation hO (h₁.union h₂) hf hκ hc
  refine ⟨T, r, hT.mono ?_, hr.mono ?_, hsum⟩
  · rintro z ⟨hzO, hz⟩
    by_cases hz₂ : z ∈ S₂
    · exact Or.inl fun h ↦ disjoint_left.1 hS₂ h hz₂
    · exact Or.inr ⟨hzO, fun h ↦ h.elim hz hz₂⟩
  · rintro z ⟨hzO, hz⟩
    exact ⟨hzO, fun h ↦ h.2 (hS₁ (h.1.resolve_right hz))⟩

/-- If `S₁`, `S₂` are relatively closed in `O`, `S₁` is bounded and `dist(S₁, S₂) > 0`, then `(S₁,
S₂)` is a bs-pair in `O`. -/
theorem isBSPair_of_dist_pos (hO : IsOpen O) (h₁ : IsRelClosed S₁ O) (h₂ : IsRelClosed S₂ O)
    (hb : Bornology.IsBounded S₁) {d : ℝ} (hd : 0 < d) (h : ∀ x ∈ S₁, ∀ y ∈ S₂, d ≤ dist x y) :
    IsBSPair O S₁ S₂ := by
  obtain ⟨κ, hκ, -, h1, hc, hs⟩ := hb.isCompact_closure.exists_contDiff_cutoff
    (isOpen_thickening (δ := d / 2) (E := S₁)) (closure_subset_thickening (half_pos hd) S₁)
  refine isBSPair_of_cutoff hO h₁ h₂ (hκ.of_le (mod_cast le_top)) hc
    (subset_closure.trans h1) (disjoint_left.2 fun y hy hy₂ ↦ ?_)
  obtain ⟨x, hx, hxy⟩ := mem_thickening_iff.1 (hs hy)
  have := h x hx y hy₂
  rw [dist_comm] at this
  linarith

/-- Two disjoint compact sets form a bs-pair in `ℂ`. -/
theorem isBSPair_of_isCompact (h₁ : IsCompact S₁) (h₂ : IsCompact S₂) (h : Disjoint S₁ S₂) :
    IsBSPair univ S₁ S₂ := by
  have h' : Disjoint (closure S₁) (closure S₂) := by
    rwa [h₁.isClosed.closure_eq, h₂.isClosed.closure_eq]
  obtain ⟨d, hd, hdist⟩ :=
    exists_pos_forall_le_dist h' (by rwa [h₁.isClosed.closure_eq]) isClosed_closure
  exact isBSPair_of_dist_pos isOpen_univ ⟨S₁, h₁.isClosed, (univ_inter _).symm⟩
    ⟨S₂, h₂.isClosed, (univ_inter _).symm⟩ h₁.isBounded hd hdist

open scoped Classical in
/-- The first summand in the splitting of `f` with singularities on `(S₁ ∪ S₂) ∩ v`: it is `f₁`
off `S₁` and `f - f₂` on `S₁`. -/
private theorem isHInf_piecewise (hO : IsOpen O) (h₁ : IsRelClosed S₁ O) (h₂ : IsRelClosed S₂ O)
    (hd : Disjoint S₁ S₂) (hv : IsClosed v) {f f₁ f₂ : ℂ → ℂ}
    (hf : IsHInf f (O \ ((S₁ ∪ S₂) ∩ v))) (hf₁ : IsHInf f₁ (O \ S₁))
    (hf₂ : IsHInf f₂ (O \ S₂)) (hsum : ∀ z ∈ O \ (S₁ ∪ S₂), f z = f₁ z + f₂ z) :
    IsHInf (S₁.piecewise (fun z ↦ f z - f₂ z) f₁) (O \ (S₁ ∩ v)) := by
  set W := O \ ((S₁ ∪ S₂) ∩ v ∪ S₂) with hW
  have hrel : IsRelClosed ((S₁ ∪ S₂) ∩ v) O := by
    obtain ⟨F, hF, hFS⟩ := h₁.union h₂
    exact ⟨F ∩ v, hF.inter hv, by rw [hFS, inter_assoc]⟩
  have hsets : O \ (S₁ ∩ v) = (O \ S₁) ∪ W := by
    ext z
    have := fun h : z ∈ S₁ ↦ disjoint_left.1 hd h
    simp only [hW, Set.mem_sdiff, mem_union, mem_inter_iff]
    tauto
  have hA : IsHInf (S₁.piecewise (fun z ↦ f z - f₂ z) f₁) (O \ S₁) :=
    hf₁.congr fun z hz ↦ piecewise_eq_of_notMem _ _ _ hz.2
  have hB : IsHInf (S₁.piecewise (fun z ↦ f z - f₂ z) f₁) W := by
    refine ((hf.mono (sdiff_subset_sdiff_right subset_union_left)).sub
      (hf₂.mono (sdiff_subset_sdiff_right subset_union_right))).congr fun z hz ↦ ?_
    by_cases hz₁ : z ∈ S₁
    · exact piecewise_eq_of_mem _ _ _ hz₁
    · have hz₂ : z ∉ S₂ := fun h ↦ hz.2 (Or.inr h)
      rw [piecewise_eq_of_notMem _ _ _ hz₁, hsum z ⟨hz.1, fun h ↦ h.elim hz₁ hz₂⟩,
        add_sub_cancel_right]
  rw [hsets]
  exact isHInf_union (h₁.isOpen_diff hO) ((hrel.union h₂).isOpen_diff hO) hA hB

/-- If `(S₁, S₂)` is a bs-pair in `O`, then so is `(S₁ ∩ v, S₂ ∩ v)` for every closed set `v`. -/
theorem IsBSPair.inter (hO : IsOpen O) (h₁ : IsRelClosed S₁ O) (h₂ : IsRelClosed S₂ O)
    (hd : Disjoint S₁ S₂) (hv : IsClosed v) (h : IsBSPair O S₁ S₂) :
    IsBSPair O (S₁ ∩ v) (S₂ ∩ v) := by
  intro f hf
  rw [← union_inter_distrib_right] at hf ⊢
  obtain ⟨f₁, f₂, hf₁, hf₂, hsum⟩ :=
    h f (hf.mono (sdiff_subset_sdiff_right inter_subset_left))
  have hF₁ := isHInf_piecewise hO h₁ h₂ hd hv hf hf₁ hf₂ hsum
  have hF₂ := isHInf_piecewise (f := f) (f₁ := f₂) (f₂ := f₁) hO h₂ h₁ hd.symm hv
    (by rwa [union_comm]) hf₂ hf₁ (fun z hz ↦ by rw [add_comm]; exact hsum z (by rwa [union_comm]))
  refine ⟨_, _, hF₁, hF₂, fun z hz ↦ ?_⟩
  by_cases hz₁ : z ∈ S₁
  · have hz₂ : z ∉ S₂ := disjoint_left.1 hd hz₁
    simp [hz₁, hz₂]
  by_cases hz₂ : z ∈ S₂
  · simp [hz₁, hz₂]
  · simpa [hz₁, hz₂] using hsum z ⟨hz.1, fun h ↦ h.elim hz₁ hz₂⟩

/-- **The localization theorem of [HN01].** Let `S₁`, `S₂` be disjoint and relatively closed in the
open set `O`, `S₁` bounded, and let `v` be a closed neighbourhood of `k = Clos S₁ ∩ Clos S₂`. Then
`(S₁, S₂)` is a bs-pair in `O` if and only if `(S₁ ∩ v, S₂ ∩ v)` is a bs-pair in `O`. -/
theorem isBSPair_inter_iff (hO : IsOpen O) (h₁ : IsRelClosed S₁ O) (h₂ : IsRelClosed S₂ O)
    (hb : Bornology.IsBounded S₁) (hd : Disjoint S₁ S₂)
    (hv : IsClosed v) (hk : closure S₁ ∩ closure S₂ ⊆ interior v) :
    IsBSPair O (S₁ ∩ v) (S₂ ∩ v) ↔ IsBSPair O S₁ S₂ := by
  refine ⟨fun h f hf ↦ ?_, IsBSPair.inter hO h₁ h₂ hd hv⟩
  have hkc : IsCompact (closure S₁ ∩ closure S₂) :=
    hb.isCompact_closure.inter_right isClosed_closure
  obtain ⟨κ, hκ, -, h1, hc, hs⟩ := hkc.exists_contDiff_cutoff isOpen_interior hk
  change closure S₁ ∩ closure S₂ ⊆ interior {z | κ z = 1} at h1
  obtain ⟨T, r, hT, hr, hsum⟩ :=
    exists_preseparation hO (h₁.union h₂) hf (hκ.of_le (mod_cast le_top)) hc
  have hsub : O \ (S₁ ∩ v ∪ S₂ ∩ v) ⊆ (tsupport κ)ᶜ ∪ (O \ (S₁ ∪ S₂)) := by
    rintro z ⟨hzO, hz⟩
    by_cases hzS : z ∈ S₁ ∪ S₂
    · refine Or.inl fun hzκ ↦ hz ?_
      rw [← union_inter_distrib_right]
      exact ⟨hzS, interior_subset (hs hzκ)⟩
    · exact Or.inr ⟨hzO, hzS⟩
  obtain ⟨T₁, T₂, hT₁, hT₂, hTsum⟩ := h T (hT.mono hsub)
  have hd' : Disjoint (closure (S₁ \ interior {z | κ z = 1}))
      (closure (S₂ \ interior {z | κ z = 1})) := by
    have hcl : ∀ A : Set ℂ, closure (A \ interior {z | κ z = 1}) ⊆
        closure A ∩ (interior {z | κ z = 1})ᶜ := fun A ↦
      closure_minimal (fun x hx ↦ ⟨subset_closure hx.1, hx.2⟩)
        (isClosed_closure.inter isOpen_interior.isClosed_compl)
    refine disjoint_left.2 fun z hz₁ hz₂ ↦ ?_
    exact (hcl S₁ hz₁).2 (h1 ⟨(hcl S₁ hz₁).1, (hcl S₂ hz₂).1⟩)
  have hb' : Bornology.IsBounded (S₁ \ interior {z | κ z = 1}) := hb.subset sdiff_subset
  obtain ⟨d, hd0, hdist⟩ :=
    exists_pos_forall_le_dist hd' hb'.isCompact_closure isClosed_closure
  have hbs := isBSPair_of_dist_pos hO (h₁.diff isOpen_interior) (h₂.diff isOpen_interior) hb'
    hd0 hdist
  rw [union_sdiff_distrib] at hr
  obtain ⟨r₁, r₂, hr₁, hr₂, hrsum⟩ := hbs r hr
  have hm : ∀ A B : Set ℂ, O \ A ⊆ O \ (A ∩ B) := fun A B ↦
    sdiff_subset_sdiff_right inter_subset_left
  refine ⟨fun z ↦ T₁ z + r₁ z, fun z ↦ T₂ z + r₂ z,
    (hT₁.mono (hm _ _)).add (hr₁.mono (sdiff_subset_sdiff_right sdiff_subset)),
    (hT₂.mono (hm _ _)).add (hr₂.mono (sdiff_subset_sdiff_right sdiff_subset)), fun z hz ↦ ?_⟩
  have hzT : z ∈ O \ (S₁ ∩ v ∪ S₂ ∩ v) :=
    ⟨hz.1, fun h ↦ hz.2 (h.imp And.left And.left)⟩
  have hzr : z ∈ O \ (S₁ \ interior {z | κ z = 1} ∪ S₂ \ interior {z | κ z = 1}) :=
    ⟨hz.1, fun h ↦ hz.2 (h.imp And.left And.left)⟩
  rw [hsum z hz, hTsum z hzT, hrsum z hzr]
  ring

end SepSing
