/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module


public import SeparationOfSingularities.Basic
public import SeparationOfSingularities.Cells

/-!
# Pairs that do not admit bounded separation: the abstract scheme (Section 2.3)

If all functions of `H^∞(O \ (S₁ ∪ S₂))` split, the open mapping theorem gives a splitting with
bounds. Lemma 2 contradicts these bounds. The hypothesis of the paper that `S₁` and `S₂` are nowhere
dense is not needed.

## Main results

* `SepSing.SplitsBoundedly.exists_norm_le`: the splitting with bounds.
* `SepSing.IsBadQuintuple`: the data of 2.3.1.
* `SepSing.lemma2`: Lemma 2; `SepSing.scheme_2_3_2`: the scheme of 2.3.2.
-/

@[expose] public section

open Complex Set MeasureTheory Metric Filter Topology
open scoped ENNReal Real

namespace SepSing

variable {O S₁ S₂ G₁ G₂ : Set ℂ}

/-! ### The Banach space of bounded analytic functions on an open set -/

/-- The bounded continuous functions on `G` whose extension by `0` is analytic on `G`. -/
private def boundedHolomorphic (G : Set ℂ) : Submodule ℂ (BoundedContinuousFunction G ℂ) where
  carrier := {F | DifferentiableOn ℂ (Function.extend Subtype.val F 0) G}
  zero_mem' := by
    refine (differentiableOn_const (0 : ℂ)).congr fun z hz ↦ ?_
    exact Subtype.val_injective.extend_apply _ _ (⟨z, hz⟩ : G)
  add_mem' {F F'} hF hF' := by
    refine (DifferentiableOn.add hF hF').congr fun z hz ↦ ?_
    lift z to G using hz
    simp only [Pi.add_apply, Subtype.val_injective.extend_apply,
      add_apply]
  smul_mem' c F hF := by
    refine (DifferentiableOn.const_smul hF c).congr fun z hz ↦ ?_
    lift z to G using hz
    simp only [Pi.smul_apply, Subtype.val_injective.extend_apply,
      smul_apply]

private theorem isClosed_boundedHolomorphic {G : Set ℂ} (hG : IsOpen G) :
    IsClosed (boundedHolomorphic G : Set (BoundedContinuousFunction G ℂ)) := by
  refine IsSeqClosed.isClosed fun F F₀ hF hlim ↦ ?_
  have h : TendstoUniformlyOn (fun n ↦ Function.extend Subtype.val (F n) 0)
      (Function.extend Subtype.val F₀ 0) atTop G := by
    rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
    simpa only [Function.comp_def, Subtype.val_injective.extend_apply]
      using BoundedContinuousFunction.tendsto_iff_tendstoUniformly.1 hlim
  exact h.tendstoLocallyUniformlyOn.differentiableOn (Eventually.of_forall hF) hG

/-- A function of `H^∞(G)`, as an element of the Banach space. -/
private theorem exists_mem_boundedHolomorphic {G : Set ℂ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f G) {M : ℝ} (hM : 0 ≤ M) (hfM : ∀ z ∈ G, ‖f z‖ ≤ M) :
    ∃ F : boundedHolomorphic G, ‖F‖ ≤ M ∧ ∀ z : G, F.val z = f z := by
  set F : BoundedContinuousFunction G ℂ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun z : G ↦ f z) hf.continuousOn.domRestrict M fun z ↦ hfM z z.property
  refine ⟨⟨F, hf.congr fun z hz ↦ ?_⟩, ?_, fun z ↦ rfl⟩
  · exact Subtype.val_injective.extend_apply _ _ (⟨z, hz⟩ : G)
  · exact (BoundedContinuousFunction.norm_le hM).2 fun z ↦ hfM z z.property

/-- Restriction to a smaller set, as a continuous linear map. -/
private theorem exists_restriction {G G' : Set ℂ} (h : G' ⊆ G) :
    ∃ R : boundedHolomorphic G →L[ℂ] boundedHolomorphic G',
      ∀ (F : boundedHolomorphic G) (z : G'), (R F).val z = F.val ⟨z, h z.property⟩ := by
  let ι : C(G', G) := ⟨inclusion h, continuous_inclusion h⟩
  have hmem : ∀ F : boundedHolomorphic G, F.val.compContinuous ι ∈ boundedHolomorphic G' := by
    intro F
    refine (DifferentiableOn.mono F.property h).congr fun z hz ↦ ?_
    exact (Subtype.val_injective.extend_apply _ _ (⟨z, hz⟩ : G')).trans
      (Subtype.val_injective.extend_apply F.val 0 (⟨z, h hz⟩ : G)).symm
  let R : boundedHolomorphic G →ₗ[ℂ] boundedHolomorphic G' :=
    { toFun := fun F ↦ ⟨F.val.compContinuous ι, hmem F⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  refine ⟨R.mkContinuous 1 fun F ↦ ?_, fun _ _ ↦ rfl⟩
  rw [one_mul]
  exact (BoundedContinuousFunction.norm_le (norm_nonneg F)).2 fun z ↦
    F.val.norm_coe_le_norm _

/-- **Open mapping theorem for splittings.** If every function of `H^∞(G₁ ∩ G₂)` splits, there is a
constant `N` such that every `f` splits as `f₁ + f₂` with `‖f_j‖ ≤ N ‖f‖`. -/
theorem SplitsBoundedly.exists_norm_le (hG₁ : IsOpen G₁) (hG₂ : IsOpen G₂)
    (h : SplitsBoundedly G₁ G₂) :
    ∃ N : ℝ, 0 < N ∧ ∀ (f : ℂ → ℂ) (M : ℝ), 0 ≤ M → DifferentiableOn ℂ f (G₁ ∩ G₂) →
      (∀ z ∈ G₁ ∩ G₂, ‖f z‖ ≤ M) →
      ∃ f₁ f₂ : ℂ → ℂ, DifferentiableOn ℂ f₁ G₁ ∧ DifferentiableOn ℂ f₂ G₂ ∧
        (∀ z ∈ G₁ ∩ G₂, f z = f₁ z + f₂ z) ∧ (∀ z ∈ G₁, ‖f₁ z‖ ≤ N * M) ∧
        ∀ z ∈ G₂, ‖f₂ z‖ ≤ N * M := by
  have : CompleteSpace (boundedHolomorphic G₁) :=
    (isClosed_boundedHolomorphic hG₁).completeSpace_coe
  have : CompleteSpace (boundedHolomorphic G₂) :=
    (isClosed_boundedHolomorphic hG₂).completeSpace_coe
  have : CompleteSpace (boundedHolomorphic (G₁ ∩ G₂)) :=
    (isClosed_boundedHolomorphic (hG₁.inter hG₂)).completeSpace_coe
  obtain ⟨R₁, hR₁⟩ := exists_restriction (inter_subset_left : G₁ ∩ G₂ ⊆ G₁)
  obtain ⟨R₂, hR₂⟩ := exists_restriction (inter_subset_right : G₁ ∩ G₂ ⊆ G₂)
  have hsurj : Function.Surjective (R₁.coprod R₂) := by
    intro F
    have hF : IsHInf (Function.extend Subtype.val F.val 0) (G₁ ∩ G₂) := by
      refine ⟨F.property, ‖F.val‖, fun z hz ↦ ?_⟩
      lift z to ↥(G₁ ∩ G₂) using hz
      rw [Subtype.val_injective.extend_apply]
      exact F.val.norm_coe_le_norm z
    obtain ⟨f₁, f₂, ⟨hf₁, M₁, hM₁⟩, ⟨hf₂, M₂, hM₂⟩, hsum⟩ := h _ hF
    obtain ⟨F₁, -, hF₁⟩ := exists_mem_boundedHolomorphic hf₁ (le_max_right M₁ 0)
      fun z hz ↦ (hM₁ z hz).trans (le_max_left _ _)
    obtain ⟨F₂, -, hF₂⟩ := exists_mem_boundedHolomorphic hf₂ (le_max_right M₂ 0)
      fun z hz ↦ (hM₂ z hz).trans (le_max_left _ _)
    refine ⟨(F₁, F₂), Subtype.ext (BoundedContinuousFunction.ext fun z ↦ ?_)⟩
    change (R₁ F₁).val z + (R₂ F₂).val z = F.val z
    rw [hR₁, hR₂, hF₁, hF₂, ← hsum z z.property, Subtype.val_injective.extend_apply]
  obtain ⟨N, hN, hpre⟩ := (R₁.coprod R₂).exists_preimage_norm_le hsurj
  refine ⟨N, hN, fun f M hM hf hfM ↦ ?_⟩
  obtain ⟨F, hFM, hF⟩ := exists_mem_boundedHolomorphic hf hM hfM
  obtain ⟨⟨F₁, F₂⟩, hsum, hnorm⟩ := hpre F
  have hb : ‖(F₁, F₂)‖ ≤ N * M := hnorm.trans (mul_le_mul_of_nonneg_left hFM hN.le)
  refine ⟨Function.extend Subtype.val F₁.val 0, Function.extend Subtype.val F₂.val 0,
    F₁.property, F₂.property,
    fun z hz ↦ ?_, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · have h1 := congrArg (fun G ↦ G.val ⟨z, hz⟩) hsum
    change (R₁ F₁).val ⟨z, hz⟩ + (R₂ F₂).val ⟨z, hz⟩ = F.val ⟨z, hz⟩ at h1
    rw [hR₁, hR₂, hF] at h1
    rw [Subtype.val_injective.extend_apply F₁.val 0 (⟨z, hz.1⟩ : G₁),
      Subtype.val_injective.extend_apply F₂.val 0 (⟨z, hz.2⟩ : G₂)]
    exact h1.symm
  · rw [Subtype.val_injective.extend_apply F₁.val 0 (⟨z, hz⟩ : G₁)]
    exact (F₁.val.norm_coe_le_norm _).trans ((norm_fst_le (F₁, F₂)).trans hb)
  · rw [Subtype.val_injective.extend_apply F₂.val 0 (⟨z, hz⟩ : G₂)]
    exact (F₂.val.norm_coe_le_norm _).trans ((norm_snd_le (F₁, F₂)).trans hb)

/-- The quintuple of Section 2.3.1 for the constants `C` and `M`: a cell `g` with centre `A ∈ K₁`
and rotundity at least `C⁻¹`, disjoint compact sets `K₁ ⊆ g` and `K₂`, and functions `φ_j` analytic
in `ℂ \ K_j` such that `φ_j(∞) = 0`, `|φ₁ + φ₂| ≤ C` off `K₁ ∪ K₂` and `limsup_A |φ₁| > M`. As in
the paper; the proof of Lemma 2 does not use `disjoint`, `isCompact₂` and `tendsto₂`. -/
structure IsBadQuintuple (C M : ℝ) (g : Cell) (K₁ K₂ : Set ℂ) (φ₁ φ₂ : ℂ → ℂ) : Prop where
  /-- `K₁` is compact. -/
  isCompact₁ : IsCompact K₁
  /-- `K₂` is compact. -/
  isCompact₂ : IsCompact K₂
  /-- `K₁` and `K₂` are disjoint. -/
  disjoint : Disjoint K₁ K₂
  /-- `A ∈ K₁`. -/
  center_mem : g.center ∈ K₁
  /-- `K₁ ⊆ g`. -/
  subset : K₁ ⊆ g.domain
  /-- `ρ(g) ≥ C⁻¹`. -/
  rotundity_ge : C⁻¹ ≤ g.rotundity
  /-- `φ₁` is analytic off `K₁`. -/
  differentiableOn₁ : DifferentiableOn ℂ φ₁ K₁ᶜ
  /-- `φ₂` is analytic off `K₂`. -/
  differentiableOn₂ : DifferentiableOn ℂ φ₂ K₂ᶜ
  /-- `φ₁(∞) = 0`. -/
  tendsto₁ : Tendsto φ₁ (cocompact ℂ) (𝓝 0)
  /-- `φ₂(∞) = 0`. -/
  tendsto₂ : Tendsto φ₂ (cocompact ℂ) (𝓝 0)
  /-- `|φ₁ + φ₂| ≤ C` off `K₁ ∪ K₂`. -/
  norm_add_le : ∀ z ∈ (K₁ ∪ K₂)ᶜ, ‖φ₁ z + φ₂ z‖ ≤ C
  /-- `limsup_A |φ₁| > M` (formula (15)). -/
  lt_limsup : ENNReal.ofReal M < limsup (fun z ↦ ‖φ₁ z‖ₑ) (𝓝[K₁ᶜ] g.center)

/-- **Lemma 2.** Let `S₁`, `S₂` be disjoint relatively closed subsets of the open set `O`. If there
is a constant `C` such that for every `M` there are a cell in `O`, compact sets `K_j ⊆ S_j` and
functions `φ_j` as in 2.3.1, then `(S₁, S₂)` is not a bs-pair in `O`. -/
theorem lemma2 (hO : IsOpen O) (h₁ : IsRelClosed S₁ O) (h₂ : IsRelClosed S₂ O)
    (hd : Disjoint S₁ S₂) {C : ℝ} (hC : 0 < C)
    (h : ∀ M : ℝ, ∃ (g : Cell) (K₁ K₂ : Set ℂ) (φ₁ φ₂ : ℂ → ℂ), g.domain ⊆ O ∧ K₁ ⊆ S₁ ∧
      K₂ ⊆ S₂ ∧ IsBadQuintuple C M g K₁ K₂ φ₁ φ₂) :
    ¬ IsBSPair O S₁ S₂ := by
  intro hbs
  have hO₁ := h₁.isOpen_diff hO
  have hO₂ := h₂.isOpen_diff hO
  obtain ⟨N, hN, hsplit⟩ := SplitsBoundedly.exists_norm_le hO₁ hO₂
    (isBSPair_iff_splitsBoundedly.1 hbs)
  obtain ⟨g, K₁, K₂, φ₁, φ₂, hgO, hK₁, hK₂, hq⟩ := h (2 * C ^ 2 * (N + 1))
  have hoff : ∀ z, z ∉ S₁ → z ∉ S₂ → z ∈ (K₁ ∪ K₂)ᶜ := fun z hz₁ hz₂ hz ↦
    hz.elim (fun h ↦ hz₁ (hK₁ h)) fun h ↦ hz₂ (hK₂ h)
  have hf : DifferentiableOn ℂ (fun z ↦ φ₁ z + φ₂ z) ((O \ S₁) ∩ (O \ S₂)) :=
    (hq.differentiableOn₁.mono fun z (hz : z ∈ (O \ S₁) ∩ (O \ S₂)) h ↦ hz.1.2 (hK₁ h)).add
      (hq.differentiableOn₂.mono fun z (hz : z ∈ (O \ S₁) ∩ (O \ S₂)) h ↦ hz.2.2 (hK₂ h))
  obtain ⟨f₁, f₂, hf₁, hf₂, hsum, hb₁, hb₂⟩ := hsplit _ C hC.le hf
    fun z hz ↦ hq.norm_add_le z (hoff z hz.1.2 hz.2.2)
  classical
  set u : ℂ → ℂ := fun z ↦ if z ∈ S₁ then f₂ z - φ₂ z else φ₁ z - f₁ z
  have hu₁ : ∀ z ∈ O \ S₁, u z = φ₁ z - f₁ z := fun z hz ↦ ite_eq_right hz.2
  have hu₂ : ∀ z ∈ O \ S₂, u z = f₂ z - φ₂ z := fun z hz ↦ by
    by_cases hz₁ : z ∈ S₁
    · exact ite_eq_left hz₁
    rw [hu₁ z ⟨hz.1, hz₁⟩]
    linear_combination hsum z ⟨⟨hz.1, hz₁⟩, hz⟩
  have hud : DifferentiableOn ℂ u O := fun z hzO ↦ by
    refine DifferentiableAt.differentiableWithinAt ?_
    by_cases hz₁ : z ∈ S₁
    · have hz : z ∈ O \ S₂ := ⟨hzO, disjoint_left.1 hd hz₁⟩
      have hn := hO₂.mem_nhds hz
      have h2 : DifferentiableAt ℂ φ₂ z := hq.differentiableOn₂.differentiableAt
        (hq.isCompact₂.isClosed.isOpen_compl.mem_nhds fun h ↦ hz.2 (hK₂ h))
      exact ((hf₂.differentiableAt hn).sub h2).congr_of_eventuallyEq
        (eventually_of_mem hn hu₂)
    · have hz : z ∈ O \ S₁ := ⟨hzO, hz₁⟩
      have hn := hO₁.mem_nhds hz
      have h1 : DifferentiableAt ℂ φ₁ z := hq.differentiableOn₁.differentiableAt
        (hq.isCompact₁.isClosed.isOpen_compl.mem_nhds fun h ↦ hz.2 (hK₁ h))
      exact (h1.sub (hf₁.differentiableAt hn)).congr_of_eventuallyEq
        (eventually_of_mem hn hu₁)
  have hsup : ⨆ z ∈ g.domain \ K₁, ‖φ₁ z - u z‖ₑ ≤ ENNReal.ofReal ((N + 1) * C) := by
    refine iSup₂_le fun z hz ↦ ?_
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    have hzO := hgO hz.1
    by_cases hz₁ : z ∈ S₁
    · have hz₂ : z ∉ S₂ := disjoint_left.1 hd hz₁
      have hzK : z ∈ (K₁ ∪ K₂)ᶜ := fun h ↦ h.elim hz.2 fun h ↦ hz₂ (hK₂ h)
      rw [hu₂ z ⟨hzO, hz₂⟩, show φ₁ z - (f₂ z - φ₂ z) = (φ₁ z + φ₂ z) - f₂ z by ring]
      refine (norm_sub_le _ _).trans ?_
      have := add_le_add (hq.norm_add_le z hzK) (hb₂ z ⟨hzO, hz₂⟩)
      linarith
    · rw [hu₁ z ⟨hzO, hz₁⟩, sub_sub_cancel]
      refine (hb₁ z ⟨hzO, hz₁⟩).trans ?_
      nlinarith
  have hlemma := lemma1 g hq.isCompact₁ hq.subset hq.differentiableOn₁ hq.tendsto₁
    (hud.mono hgO)
  have hρ : C⁻¹ / 2 ≤ g.rotundity / 2 := by linarith [hq.rotundity_ge]
  have hlt : ENNReal.ofReal (C⁻¹ / 2) * ENNReal.ofReal (2 * C ^ 2 * (N + 1)) <
      ENNReal.ofReal (C⁻¹ / 2) * limsup (fun z ↦ ‖φ₁ z‖ₑ) (𝓝[K₁ᶜ] g.center) :=
    ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.2 (by positivity)).ne' ENNReal.ofReal_ne_top
      hq.lt_limsup
  have heq : C⁻¹ / 2 * (2 * C ^ 2 * (N + 1)) = (N + 1) * C := by field_simp
  rw [← ENNReal.ofReal_mul (by positivity), heq] at hlt
  refine hlt.not_ge (le_trans ?_ (hlemma.trans hsup))
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hρ) _

/-- **The scheme of Section 2.3.2.** A family of quintuples `(K₁ˣ, K₂ˣ, φ₁ˣ, φ₂ˣ, gˣ)`, `x ∈ E`,
with the properties (a)–(e) gives pairs `(S₁, S₂)` that are not bs-pairs in `O`: it is enough that
`gˣ ⊆ O` and `K_jˣ ⊆ S_j` for all `x`. (Property (a), `K₁ˣ ∩ K₂ˣ = ∅`, follows from `S₁ ∩ S₂ = ∅`.)
-/
theorem scheme_2_3_2 {E : Type*} {g : E → Cell} {K₁ K₂ : E → Set ℂ} {φ₁ φ₂ : E → ℂ → ℂ}
    (hK₁ : ∀ x, IsCompact (K₁ x)) (hK₂ : ∀ x, IsCompact (K₂ x))
    (hφ₁ : ∀ x, DifferentiableOn ℂ (φ₁ x) (K₁ x)ᶜ) (hφ₂ : ∀ x, DifferentiableOn ℂ (φ₂ x) (K₂ x)ᶜ)
    (hb₁ : ∀ x, Tendsto (φ₁ x) (cocompact ℂ) (𝓝 0))
    (hb₂ : ∀ x, Tendsto (φ₂ x) (cocompact ℂ) (𝓝 0))
    (hc : ∃ C : ℝ, ∀ x, ∀ z ∈ (K₁ x ∪ K₂ x)ᶜ, ‖φ₁ x z + φ₂ x z‖ ≤ C)
    (hA : ∀ x, (g x).center ∈ K₁ x)
    (hd : ⨆ x, limsup (fun z ↦ ‖φ₁ x z‖ₑ) (𝓝[(K₁ x)ᶜ] (g x).center) = ∞)
    (he : ∀ x, K₁ x ⊆ (g x).domain) (hrot : ∃ c : ℝ, 0 < c ∧ ∀ x, c ≤ (g x).rotundity)
    (hO : IsOpen O) (h₁ : IsRelClosed S₁ O) (h₂ : IsRelClosed S₂ O) (hdS : Disjoint S₁ S₂)
    (hgO : ∀ x, (g x).domain ⊆ O) (hKS₁ : ∀ x, K₁ x ⊆ S₁) (hKS₂ : ∀ x, K₂ x ⊆ S₂) :
    ¬ IsBSPair O S₁ S₂ := by
  obtain ⟨C₀, hC₀⟩ := hc
  obtain ⟨c, hc0, hc⟩ := hrot
  set C := max C₀ (max c⁻¹ 1)
  have hC0 : 0 < C := one_pos.trans_le ((le_max_right _ _).trans (le_max_right _ _))
  refine lemma2 hO h₁ h₂ hdS hC0 fun M ↦ ?_
  obtain ⟨x, hx⟩ := lt_iSup_iff.1 (hd ▸ ENNReal.ofReal_lt_top (r := M))
  have hrot : C⁻¹ ≤ (g x).rotundity :=
    (inv_le_of_inv_le₀ hc0 ((le_max_left _ _).trans (le_max_right _ _))).trans (hc x)
  exact ⟨g x, K₁ x, K₂ x, φ₁ x, φ₂ x, hgO x, hKS₁ x, hKS₂ x,
    { isCompact₁ := hK₁ x
      isCompact₂ := hK₂ x
      disjoint := hdS.mono (hKS₁ x) (hKS₂ x)
      center_mem := hA x
      subset := he x
      rotundity_ge := hrot
      differentiableOn₁ := hφ₁ x
      differentiableOn₂ := hφ₂ x
      tendsto₁ := hb₁ x
      tendsto₂ := hb₂ x
      norm_add_le := fun z hz ↦ (hC₀ x z hz).trans (le_max_left _ _)
      lt_limsup := hx }⟩

end SepSing
