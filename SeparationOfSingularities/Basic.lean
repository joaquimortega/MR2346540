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
-/

public section

open Complex Set MeasureTheory Metric Filter Topology UpperHalfPlane
open scoped ENNReal ComplexConjugate Real

namespace SepSing

variable {f g : ℂ → ℂ} {U V O O' S S₁ S₂ G₁ G₂ : Set ℂ}

/-! ### The class `H^∞(U)` -/

/-- Restriction to a smaller set. -/
theorem IsHInf.mono (hf : IsHInf f U) (h : V ⊆ U) : IsHInf f V := sorry

/-- The class only depends on the values on `U`. -/
theorem IsHInf.congr (hf : IsHInf f U) (h : ∀ z ∈ U, g z = f z) : IsHInf g U := sorry

/-- Sums. -/
theorem IsHInf.add (hf : IsHInf f U) (hg : IsHInf g U) : IsHInf (fun z ↦ f z + g z) U := sorry

/-- Differences. -/
theorem IsHInf.sub (hf : IsHInf f U) (hg : IsHInf g U) : IsHInf (fun z ↦ f z - g z) U := sorry

/-- A function analytic on an open set and bounded almost everywhere on it is in `H^∞`. -/
theorem isHInf_of_ae_bound (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) {M : ℝ}
    (hM : ∀ᵐ z ∂volume.restrict U, ‖f z‖ ≤ M) : IsHInf f U := sorry

/-! ### Relatively closed sets -/

/-- A relatively closed subset of `O` is a subset of `O`. -/
theorem IsRelClosed.subset (h : IsRelClosed S O) : S ⊆ O := sorry

/-- The complement in an open set of a relatively closed subset is open. -/
theorem IsRelClosed.isOpen_diff (h : IsRelClosed S O) (hO : IsOpen O) : IsOpen (O \ S) := sorry

/-- For `O` open, `S` is relatively closed in `O` if and only if `S ⊆ O` and `O \ S` is open. -/
theorem isRelClosed_iff (hO : IsOpen O) : IsRelClosed S O ↔ S ⊆ O ∧ IsOpen (O \ S) := sorry

/-! ### Restriction of flat functions -/

/-- Restriction of a flat function to a smaller interval. -/
theorem IsFlatAtZero.mono {φ : ℝ → ℝ} {b b' : ℝ} (hφ : IsFlatAtZero φ b) (h0 : 0 < b')
    (h : b' ≤ b) : IsFlatAtZero φ b' := sorry

/-- Restriction of a flat function of class `C^{1+ε}` to a smaller interval. -/
theorem IsHolderFlatAtZero.mono {φ : ℝ → ℝ} {b b' : ℝ} (hφ : IsHolderFlatAtZero φ b)
    (h0 : 0 < b') (h : b' ≤ b) : IsHolderFlatAtZero φ b' := sorry

/-! ### Bounded separation pairs -/

/-- `(S₁, S₂)` is a bs-pair in `O` if and only if `H^∞` functions split for the two sets
`O \ S₁` and `O \ S₂`. -/
theorem isBSPair_iff_splitsBoundedly :
    IsBSPair O S₁ S₂ ↔ SplitsBoundedly (O \ S₁) (O \ S₂) := sorry

/-- The notion is symmetric in the two sets. -/
theorem SplitsBoundedly.symm (h : SplitsBoundedly G₁ G₂) : SplitsBoundedly G₂ G₁ := sorry

/-- The notion of bs-pair is symmetric in `S₁` and `S₂`. -/
theorem IsBSPair.symm (h : IsBSPair O S₁ S₂) : IsBSPair O S₂ S₁ := sorry

/-- The common part `s = S₁ ∩ S₂` may be removed: `(S₁, S₂)` is a bs-pair in `O` if and only if
`(S₁ \ s, S₂ \ s)` is a bs-pair in `O \ s`. -/
theorem isBSPair_diff_inter_iff :
    IsBSPair (O \ (S₁ ∩ S₂)) (S₁ \ (S₁ ∩ S₂)) (S₂ \ (S₁ ∩ S₂)) ↔ IsBSPair O S₁ S₂ := sorry

/-- Conformal invariance: if `φ : O → O'` is a holomorphic bijection with holomorphic inverse `ψ`,
then `(φ(S₁), φ(S₂))` is a bs-pair in `O'` if and only if `(S₁, S₂)` is a bs-pair in `O`. -/
theorem isBSPair_image_iff {φ ψ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ O)
    (hψ : DifferentiableOn ℂ ψ O') (hφO : MapsTo φ O O') (hψO : MapsTo ψ O' O)
    (hl : LeftInvOn ψ φ O) (hr : LeftInvOn φ ψ O') (h₁ : S₁ ⊆ O) (h₂ : S₂ ⊆ O) :
    IsBSPair O' (φ '' S₁) (φ '' S₂) ↔ IsBSPair O S₁ S₂ := sorry

/-- Invariance under the reflection `z ↦ -z̄` in the imaginary axis. -/
theorem isBSPair_neg_conj_image_iff :
    IsBSPair ((fun z ↦ -conj z) '' O) ((fun z ↦ -conj z) '' S₁) ((fun z ↦ -conj z) '' S₂) ↔
      IsBSPair O S₁ S₂ := sorry

end SepSing
