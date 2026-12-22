/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import SeparationOfSingularities.Defs
import TauCeti.Analysis.Complex.Cousin

/-!
# The Poincaré–Aronszajn theorem

Theorem 1 of the paper, without boundedness. It is the additive Cousin problem for the cover of
`(O \ S₁) ∪ (O \ S₂)` by the two sets, which is a theorem of Tau Ceti.
-/

public section

open Complex Set

namespace SepSing

/-- **Theorem 1 (Aronszajn).** Let `S₁`, `S₂` be relatively closed subsets of the open set `O`. Any
function analytic in `O \ (S₁ ∪ S₂)` is `f₁ + f₂` with `f_j` analytic in `O \ S_j`. -/
theorem theorem1 {O S₁ S₂ : Set ℂ} (hO : IsOpen O) (h₁ : IsRelClosed S₁ O)
    (h₂ : IsRelClosed S₂ O) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (O \ (S₁ ∪ S₂))) :
    ∃ f₁ f₂ : ℂ → ℂ, DifferentiableOn ℂ f₁ (O \ S₁) ∧ DifferentiableOn ℂ f₂ (O \ S₂) ∧
      ∀ z ∈ O \ (S₁ ∪ S₂), f z = f₁ z + f₂ z := sorry

end SepSing
