/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import SeparationOfSingularities.Defs
import SeparationOfSingularities.Basic
import TauCeti.Analysis.Complex.Cousin

/-!
# The Poincaré–Aronszajn theorem

Theorem 1 of the paper, without boundedness (`theorem1`). It is the additive Cousin problem for
the cover of `(O \ S₁) ∪ (O \ S₂)` by the two sets, which is a theorem of Tau Ceti.
-/

public section

open Complex Set

namespace SepSing

/-- **Theorem 1 (Aronszajn).** Let `S₁`, `S₂` be relatively closed subsets of the open set `O`. Any
function analytic in `O \ (S₁ ∪ S₂)` is `f₁ + f₂` with `f_j` analytic in `O \ S_j`. -/
theorem theorem1 {O S₁ S₂ : Set ℂ} (hO : IsOpen O) (h₁ : IsRelClosed S₁ O)
    (h₂ : IsRelClosed S₂ O) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (O \ (S₁ ∪ S₂))) :
    ∃ f₁ f₂ : ℂ → ℂ, DifferentiableOn ℂ f₁ (O \ S₁) ∧ DifferentiableOn ℂ f₂ (O \ S₂) ∧
      ∀ z ∈ O \ (S₁ ∪ S₂), f z = f₁ z + f₂ z := by
  classical
  set U : Bool → Set ℂ := fun i ↦ cond i (O \ S₁) (O \ S₂)
  set c : Bool → Bool → ℂ → ℂ := fun i j z ↦
    match i, j with
    | true, false => f z
    | false, true => -f z
    | _, _ => 0 with hcdef
  have hU : ∀ i, IsOpen (U i) := by
    rintro (_ | _)
    exacts [h₂.isOpen_diff hO, h₁.isOpen_diff hO]
  have hcap : (O \ S₁) ∩ (O \ S₂) = O \ (S₁ ∪ S₂) := sdiff_inter_sdiff
  have hc : ∀ i j, DifferentiableOn ℂ (c i j) (U i ∩ U j) := by
    rintro (_ | _) (_ | _)
    · exact differentiableOn_const 0
    · exact (hf.mono (inter_comm (U false) (U true) ▸ hcap.subset)).neg
    · exact hf.mono hcap.subset
    · exact differentiableOn_const 0
  have hcocycle : ∀ i j k, ∀ z ∈ U i ∩ U j ∩ U k, c i j z + c j k z + c k i z = 0 := by
    rintro (_ | _) (_ | _) (_ | _) z - <;> simp [hcdef]
  obtain ⟨b, hb, he⟩ := TauCeti.exists_differentiableOn_sub_eq_of_cocycle hU hc hcocycle
  refine ⟨b true, fun z ↦ -b false z, hb true, (hb false).neg, fun z hz ↦ ?_⟩
  rw [← sub_eq_add_neg]
  exact (he true false z (hcap.symm.subset hz)).symm

end SepSing
