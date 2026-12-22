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
-/

@[expose] public section

open Complex Set MeasureTheory Metric Filter Topology
open scoped ENNReal Real

namespace SepSing

variable {O S₁ S₂ G₁ G₂ : Set ℂ}

/-- **Open mapping theorem for splittings.** If every function of `H^∞(G₁ ∩ G₂)` splits, there is a
constant `N` such that every `f` splits as `f₁ + f₂` with `‖f_j‖ ≤ N ‖f‖`. -/
theorem SplitsBoundedly.exists_norm_le (hG₁ : IsOpen G₁) (hG₂ : IsOpen G₂)
    (h : SplitsBoundedly G₁ G₂) :
    ∃ N : ℝ, 0 < N ∧ ∀ (f : ℂ → ℂ) (M : ℝ), 0 ≤ M → DifferentiableOn ℂ f (G₁ ∩ G₂) →
      (∀ z ∈ G₁ ∩ G₂, ‖f z‖ ≤ M) →
      ∃ f₁ f₂ : ℂ → ℂ, DifferentiableOn ℂ f₁ G₁ ∧ DifferentiableOn ℂ f₂ G₂ ∧
        (∀ z ∈ G₁ ∩ G₂, f z = f₁ z + f₂ z) ∧ (∀ z ∈ G₁, ‖f₁ z‖ ≤ N * M) ∧
        ∀ z ∈ G₂, ‖f₂ z‖ ≤ N * M := sorry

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
    ¬ IsBSPair O S₁ S₂ := sorry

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
    ¬ IsBSPair O S₁ S₂ := sorry

end SepSing
