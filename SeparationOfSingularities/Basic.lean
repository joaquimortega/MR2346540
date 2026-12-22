/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import SeparationOfSingularities.Defs

/-!
# Bounded separation pairs: first properties

The remarks of the introduction of the paper: the class `H^∞(U)`, symmetry of the notion of
bs-pair, removal of the intersection `S₁ ∩ S₂`, invariance under conformal maps and under the
reflection `z ↦ -z̄`.

## Main results

* `isHInf_of_ae_bound`: a holomorphic function on an open set that is bounded a.e. is in `H^∞`.
* `isRelClosed_iff`, `IsRelClosed.union`, `IsRelClosed.inter`, `IsRelClosed.diff`,
  `isRelClosed_sdiff`: relatively closed sets.
* `isBSPair_iff_splitsBoundedly`, `IsBSPair.symm`: first properties of bs-pairs.
* `isBSPair_diff_inter_iff`: the common part of `S₁` and `S₂` may be removed.
* `isBSPair_image_iff`, `isBSPair_neg_conj_image_iff`: conformal and reflection invariance.
-/

public section

open Complex Set MeasureTheory Metric Filter Topology UpperHalfPlane
open scoped ENNReal ComplexConjugate Real

namespace SepSing

variable {f g : ℂ → ℂ} {U V O O' S S₁ S₂ G₁ G₂ : Set ℂ}

/-- One direction of the conformal invariance. -/
private theorem isBSPair_image {φ ψ : ℂ → ℂ} (hψ : DifferentiableOn ℂ ψ O')
    (hφ : DifferentiableOn ℂ φ O) (hφO : MapsTo φ O O') (hψO : MapsTo ψ O' O)
    (hl : LeftInvOn ψ φ O) (hr : LeftInvOn φ ψ O') (h₁ : S₁ ⊆ O) (h₂ : S₂ ⊆ O)
    (h : IsBSPair O S₁ S₂) : IsBSPair O' (φ '' S₁) (φ '' S₂) := by
  have mφ : ∀ T ⊆ O, MapsTo φ (O \ T) (O' \ (φ '' T)) := by
    rintro T hT z ⟨hz, hzT⟩
    refine ⟨hφO hz, fun ⟨t, ht, e⟩ ↦ hzT ?_⟩
    rwa [← hl.injOn (hT ht) hz e]
  have mψ : ∀ T ⊆ O, MapsTo ψ (O' \ (φ '' T)) (O \ T) := fun T _ w hw ↦
    ⟨hψO hw.1, fun hwT ↦ hw.2 ⟨ψ w, hwT, hr hw.1⟩⟩
  intro f hf
  have hS : S₁ ∪ S₂ ⊆ O := union_subset h₁ h₂
  obtain ⟨C, hC⟩ := hf.exists_bound
  rw [← image_union] at hC
  have hfd := hf.differentiableOn
  rw [← image_union] at hfd ⊢
  obtain ⟨g₁, g₂, hg₁, hg₂, he⟩ := h (fun z ↦ f (φ z))
    ⟨hfd.comp (hφ.mono sdiff_subset) (mφ _ hS), C, fun z hz ↦ hC _ (mφ _ hS hz)⟩
  have back : ∀ T ⊆ O, ∀ g : ℂ → ℂ, IsHInf g (O \ T) →
      IsHInf (fun w ↦ g (ψ w)) (O' \ (φ '' T)) := by
    intro T hT g hg
    obtain ⟨D, hD⟩ := hg.exists_bound
    exact ⟨hg.differentiableOn.comp (hψ.mono sdiff_subset) (mψ T hT), D,
      fun w hw ↦ hD _ (mψ T hT hw)⟩
  refine ⟨_, _, back S₁ h₁ g₁ hg₁, back S₂ h₂ g₂ hg₂, fun w hw ↦ ?_⟩
  have := he (ψ w) (mψ _ hS hw)
  rwa [hr hw.1] at this

/-- The reflection `f*(z) = conj (f (-z̄))` of a function holomorphic on an arbitrary set. -/
private theorem differentiableOn_reflect {f : ℂ → ℂ} {U : Set ℂ} (hf : DifferentiableOn ℂ f U) :
    DifferentiableOn ℂ (fun z ↦ conj (f (-conj z))) ((fun z ↦ -conj z) '' U) := by
  rintro _ ⟨z, hz, rfl⟩
  have h := (hf z hz).hasDerivWithinAt
  rw [hasDerivWithinAt_iff_isLittleO] at h
  refine HasDerivWithinAt.differentiableWithinAt (f' := -conj (derivWithin f U z)) ?_
  rw [hasDerivWithinAt_iff_isLittleO]
  have ht : Tendsto (fun w : ℂ ↦ -conj w) (𝓝[(fun z ↦ -conj z) '' U] (-conj z)) (𝓝[U] z) := by
    have hc : Continuous fun w : ℂ ↦ -conj w := by fun_prop
    have := (hc.continuousWithinAt (s := (fun z ↦ -conj z) '' U) (x := -conj z)).tendsto_nhdsWithin
      (t := U) (by rintro _ ⟨w, hw, rfl⟩; simpa using hw)
    simpa using this
  refine ((h.comp_tendsto ht).norm_left.norm_right.congr (fun w ↦ ?_)
    (fun w ↦ ?_)).of_norm_left.of_norm_right
  · simp only [Function.comp_apply]
    rw [← Complex.norm_conj]
    congr 1
    simp; ring
  · simp only [Function.comp_apply]
    rw [← Complex.norm_conj, ← norm_neg]
    congr 1
    simp; ring

/-- One direction of the invariance under the reflection. -/
private theorem isBSPair_neg_conj_image (h : IsBSPair O S₁ S₂) :
    IsBSPair ((fun z ↦ -conj z) '' O) ((fun z ↦ -conj z) '' S₁) ((fun z ↦ -conj z) '' S₂) := by
  set c : ℂ → ℂ := fun z ↦ -conj z with hc
  have cc : ∀ z, c (c z) = z := fun z ↦ by simp [hc]
  have cinj : Function.Injective c := Function.LeftInverse.injective cc
  have key : ∀ T : Set ℂ, c '' (c '' T) = T := fun T ↦ by simp [image_image, cc]
  have refl : ∀ (g : ℂ → ℂ) (T : Set ℂ), IsHInf g T →
      IsHInf (fun z ↦ conj (g (c z))) (c '' T) := by
    intro g T hg
    obtain ⟨C, hC⟩ := hg.exists_bound
    refine ⟨differentiableOn_reflect hg.differentiableOn, C, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    rw [Complex.norm_conj, cc]
    exact hC z hz
  intro f hf
  rw [← image_union, ← image_sdiff cinj] at hf
  have hf' := refl f _ hf
  rw [key] at hf'
  obtain ⟨g₁, g₂, hg₁, hg₂, he⟩ := h _ hf'
  refine ⟨_, _, image_sdiff cinj O S₁ ▸ refl g₁ _ hg₁, image_sdiff cinj O S₂ ▸ refl g₂ _ hg₂,
    fun z hz ↦ ?_⟩
  rw [← image_union, ← image_sdiff cinj] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  have := congrArg conj (he w hw)
  rw [conj_conj, map_add] at this
  simpa only [cc] using this

/-! ### The class `H^∞(U)` -/

/-- Restriction to a smaller set. -/
theorem IsHInf.mono (hf : IsHInf f U) (h : V ⊆ U) : IsHInf f V := by
  obtain ⟨C, hC⟩ := hf.exists_bound
  exact ⟨hf.differentiableOn.mono h, C, fun z hz ↦ hC z (h hz)⟩

/-- The class only depends on the values on `U`. -/
theorem IsHInf.congr (hf : IsHInf f U) (h : ∀ z ∈ U, g z = f z) : IsHInf g U := by
  obtain ⟨C, hC⟩ := hf.exists_bound
  exact ⟨hf.differentiableOn.congr h, C, fun z hz ↦ h z hz ▸ hC z hz⟩

/-- Sums. -/
theorem IsHInf.add (hf : IsHInf f U) (hg : IsHInf g U) : IsHInf (fun z ↦ f z + g z) U :=
  (hInfSubmodule U).add_mem hf hg

/-- Differences. -/
theorem IsHInf.sub (hf : IsHInf f U) (hg : IsHInf g U) : IsHInf (fun z ↦ f z - g z) U :=
  (hInfSubmodule U).sub_mem hf hg

/-- A function analytic on an open set and bounded almost everywhere on it is in `H^∞`. -/
theorem isHInf_of_ae_bound (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) {M : ℝ}
    (hM : ∀ᵐ z ∂volume.restrict U, ‖f z‖ ≤ M) : IsHInf f U := by
  refine ⟨hf, M, fun z₀ hz₀ ↦ ?_⟩
  by_contra hlt
  have hopen : IsOpen (U ∩ (fun z ↦ ‖f z‖) ⁻¹' Ioi M) :=
    hf.continuousOn.norm.isOpen_inter_preimage hU isOpen_Ioi
  refine hopen.measure_ne_zero volume ⟨z₀, hz₀, not_le.1 hlt⟩ ?_
  rw [ae_restrict_iff' hU.measurableSet] at hM
  exact measure_mono_null (t := {z | ¬(z ∈ U → ‖f z‖ ≤ M)})
    (fun z hz h ↦ not_le.2 hz.2 (h hz.1)) (ae_iff.1 hM)

/-! ### Relatively closed sets -/

/-- A relatively closed subset of `O` is a subset of `O`. -/
theorem IsRelClosed.subset (h : IsRelClosed S O) : S ⊆ O := by
  obtain ⟨F, -, rfl⟩ := h
  exact inter_subset_left

/-- The complement in an open set of a relatively closed subset is open. -/
theorem IsRelClosed.isOpen_diff (h : IsRelClosed S O) (hO : IsOpen O) : IsOpen (O \ S) := by
  obtain ⟨F, hF, rfl⟩ := h
  rw [sdiff_self_inter]
  exact hO.sdiff hF

/-- For `O` open, `S` is relatively closed in `O` if and only if `S ⊆ O` and `O \ S` is open. -/
theorem isRelClosed_iff (hO : IsOpen O) : IsRelClosed S O ↔ S ⊆ O ∧ IsOpen (O \ S) := by
  refine ⟨fun h ↦ ⟨h.subset, h.isOpen_diff hO⟩, fun ⟨hS, hd⟩ ↦
    ⟨(O \ S)ᶜ, hd.isClosed_compl, ?_⟩⟩
  rw [← sdiff_eq, sdiff_sdiff_cancel_left hS]

/-- The real part of a point of a graph. -/
@[simp] lemma graphPt_re (φ : ℝ → ℝ) (t : ℝ) : (graphPt φ t).re = t := by
  simp [graphPt]

/-- The imaginary part of a point of a graph. -/
@[simp] lemma graphPt_im (φ : ℝ → ℝ) (t : ℝ) : (graphPt φ t).im = φ t := by
  simp [graphPt]

/-- The graphs of two functions that are different at every point of `T` are disjoint over `T`. -/
theorem disjoint_graphPt_image {φ₁ φ₂ : ℝ → ℝ} {T : Set ℝ} (h : ∀ t ∈ T, φ₁ t ≠ φ₂ t) :
    Disjoint (graphPt φ₁ '' T) (graphPt φ₂ '' T) := by
  rw [Set.disjoint_left]
  rintro z ⟨t, ht, rfl⟩ ⟨s, -, hs⟩
  have h1 : s = t := by simpa using congrArg Complex.re hs
  have h2 : φ₂ t = φ₁ t := by simpa [h1] using congrArg Complex.im hs
  exact h t ht h2.symm

/-- The sector `A_k` is open. -/
lemma isOpen_sector (k : ℝ) : IsOpen (sector k) :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_im.abs (continuous_const.mul Complex.continuous_re))

/-- The set `O \ G`, `G` open, is relatively closed in `O`. -/
theorem isRelClosed_sdiff {O G : Set ℂ} (hG : IsOpen G) : IsRelClosed (O \ G) O :=
  ⟨Gᶜ, hG.isClosed_compl, sdiff_eq _ _⟩

/-- The union of two relatively closed sets is relatively closed. -/
theorem IsRelClosed.union (h₁ : IsRelClosed S₁ O) (h₂ : IsRelClosed S₂ O) :
    IsRelClosed (S₁ ∪ S₂) O := by
  obtain ⟨F₁, hF₁, rfl⟩ := h₁
  obtain ⟨F₂, hF₂, rfl⟩ := h₂
  exact ⟨F₁ ∪ F₂, hF₁.union hF₂, (inter_union_distrib_left _ _ _).symm⟩

/-- The intersection of a relatively closed set with a closed set is relatively closed. -/
theorem IsRelClosed.inter (h : IsRelClosed S O) {v : Set ℂ} (hv : IsClosed v) :
    IsRelClosed (S ∩ v) O := by
  obtain ⟨F, hF, rfl⟩ := h
  exact ⟨F ∩ v, hF.inter hv, inter_assoc _ _ _⟩

/-- A relatively closed set minus an open set is relatively closed. -/
theorem IsRelClosed.diff (h : IsRelClosed S O) {v : Set ℂ} (hv : IsOpen v) :
    IsRelClosed (S \ v) O :=
  sdiff_eq S v ▸ h.inter hv.isClosed_compl

/-! ### Restriction of flat functions -/

/-- Restriction of a flat function to a smaller interval. -/
theorem IsFlatAtZero.mono {φ : ℝ → ℝ} {b b' : ℝ} (hφ : IsFlatAtZero φ b) (h0 : 0 < b')
    (h : b' ≤ b) : IsFlatAtZero φ b' := by
  have hsub : Icc 0 b' ⊆ Icc 0 b := Icc_subset_Icc_right h
  refine ⟨hφ.contDiffOn.mono hsub, hφ.map_zero, ?_⟩
  have h00 : (0 : ℝ) ∈ Icc 0 b' := left_mem_Icc.2 h0.le
  rw [derivWithin_subset hsub (uniqueDiffOn_Icc h0 0 h00)
    (hφ.contDiffOn.differentiableOn one_ne_zero 0 (hsub h00))]
  exact hφ.derivWithin_zero

/-- Restriction of a flat function of class `C^{1+ε}` to a smaller interval. -/
theorem IsHolderFlatAtZero.mono {φ : ℝ → ℝ} {b b' : ℝ} (hφ : IsHolderFlatAtZero φ b)
    (h0 : 0 < b') (h : b' ≤ b) : IsHolderFlatAtZero φ b' := by
  refine ⟨hφ.toIsFlatAtZero.mono h0 h, ?_⟩
  obtain ⟨ε, H, hε, hH⟩ := hφ.holder
  have hsub : Icc 0 b' ⊆ Icc 0 b := Icc_subset_Icc_right h
  have key : ∀ t ∈ Icc 0 b', derivWithin φ (Icc 0 b') t = derivWithin φ (Icc 0 b) t :=
    fun t ht ↦ derivWithin_subset hsub (uniqueDiffOn_Icc h0 t ht)
      (hφ.contDiffOn.differentiableOn one_ne_zero t (hsub ht))
  refine ⟨ε, H, hε, fun s hs t ht ↦ ?_⟩
  rw [key s hs, key t ht]
  exact hH s (hsub hs) t (hsub ht)

/-! ### Bounded separation pairs -/

/-- `(S₁, S₂)` is a bs-pair in `O` if and only if `H^∞` functions split for the two sets
`O \ S₁` and `O \ S₂`. -/
theorem isBSPair_iff_splitsBoundedly :
    IsBSPair O S₁ S₂ ↔ SplitsBoundedly (O \ S₁) (O \ S₂) := by
  have h : (O \ S₁) ∩ (O \ S₂) = O \ (S₁ ∪ S₂) := sdiff_inter_sdiff
  simp only [IsBSPair, SplitsBoundedly, h]

/-- The notion is symmetric in the two sets. -/
theorem SplitsBoundedly.symm (h : SplitsBoundedly G₁ G₂) : SplitsBoundedly G₂ G₁ := by
  intro f hf
  obtain ⟨f₁, f₂, h₁, h₂, he⟩ := h f (inter_comm G₂ G₁ ▸ hf)
  exact ⟨f₂, f₁, h₂, h₁, fun z hz ↦ (he z ⟨hz.2, hz.1⟩).trans (add_comm _ _)⟩

/-- The notion of bs-pair is symmetric in `S₁` and `S₂`. -/
theorem IsBSPair.symm (h : IsBSPair O S₁ S₂) : IsBSPair O S₂ S₁ :=
  isBSPair_iff_splitsBoundedly.2 (isBSPair_iff_splitsBoundedly.1 h).symm

/-- The common part `s = S₁ ∩ S₂` may be removed: `(S₁, S₂)` is a bs-pair in `O` if and only if
`(S₁ \ s, S₂ \ s)` is a bs-pair in `O \ s`. -/
theorem isBSPair_diff_inter_iff :
    IsBSPair (O \ (S₁ ∩ S₂)) (S₁ \ (S₁ ∩ S₂)) (S₂ \ (S₁ ∩ S₂)) ↔ IsBSPair O S₁ S₂ := by
  have h₁ : (O \ (S₁ ∩ S₂)) \ (S₁ \ (S₁ ∩ S₂)) = O \ S₁ := by
    ext z; simp only [Set.mem_sdiff, mem_inter_iff]; tauto
  have h₂ : (O \ (S₁ ∩ S₂)) \ (S₂ \ (S₁ ∩ S₂)) = O \ S₂ := by
    ext z; simp only [Set.mem_sdiff, mem_inter_iff]; tauto
  rw [isBSPair_iff_splitsBoundedly, isBSPair_iff_splitsBoundedly, h₁, h₂]

/-- Conformal invariance: if `φ : O → O'` is a holomorphic bijection with holomorphic inverse `ψ`,
then `(φ(S₁), φ(S₂))` is a bs-pair in `O'` if and only if `(S₁, S₂)` is a bs-pair in `O`. -/
theorem isBSPair_image_iff {φ ψ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ O)
    (hψ : DifferentiableOn ℂ ψ O') (hφO : MapsTo φ O O') (hψO : MapsTo ψ O' O)
    (hl : LeftInvOn ψ φ O) (hr : LeftInvOn φ ψ O') (h₁ : S₁ ⊆ O) (h₂ : S₂ ⊆ O) :
    IsBSPair O' (φ '' S₁) (φ '' S₂) ↔ IsBSPair O S₁ S₂ := by
  refine ⟨fun h ↦ ?_, isBSPair_image hψ hφ hφO hψO hl hr h₁ h₂⟩
  have key : ∀ T ⊆ O, ψ '' (φ '' T) = T := fun T hT ↦ (hl.mono hT).image_image
  have := isBSPair_image hφ hψ hψO hφO hr hl ((image_mono h₁).trans hφO.image_subset)
    ((image_mono h₂).trans hφO.image_subset) h
  rwa [key S₁ h₁, key S₂ h₂] at this

/-- Invariance under the reflection `z ↦ -z̄` in the imaginary axis. -/
theorem isBSPair_neg_conj_image_iff :
    IsBSPair ((fun z ↦ -conj z) '' O) ((fun z ↦ -conj z) '' S₁) ((fun z ↦ -conj z) '' S₂) ↔
      IsBSPair O S₁ S₂ := by
  refine ⟨fun h ↦ ?_, isBSPair_neg_conj_image⟩
  have key : ∀ T : Set ℂ, (fun z ↦ -conj z) '' ((fun z ↦ -conj z) '' T) = T := fun T ↦ by
    simp [image_image]
  have := isBSPair_neg_conj_image h
  rwa [key, key, key] at this

end SepSing
