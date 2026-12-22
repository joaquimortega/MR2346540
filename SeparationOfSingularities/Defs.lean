/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Complex.Wirtinger.Defs

/-!
# Statement-level definitions

V. P. Havin, A. H. Nersessian, J. Ortega-Cerdà, *Uniform estimates in the Poincaré–Aronszajn theorem
on the separation of singularities of analytic functions*, J. Anal. Math. **101** (2007), 65–93
(MR2346540).

This file contains the definitions that appear in the statements of the main theorems.

## Conventions

* Functions on a subset of the plane are functions `ℂ → ℂ` of which only the values on the subset
  matter. `IsHInf f U` says that `f` belongs to `H^∞(U)`.
* The upper half-plane `ℂ⁺` is the set `upperHalfPlaneSet = {z : ℂ | 0 < z.im}` of Mathlib.
* A relatively closed subset of `O` is the intersection of `O` with a closed set of the plane
  (`IsRelClosed`).
* `|∇χ|` is the norm of the real derivative `fderiv ℝ χ`, and the area element is `volume`.
-/

@[expose] public noncomputable section

open Complex Set MeasureTheory Metric Filter Topology UpperHalfPlane
open scoped ENNReal ComplexConjugate Real

namespace SepSing

/-! ### Bounded analytic functions and bounded separation pairs -/

/-- `f ∈ H^∞(U)`: `f` is analytic and bounded on the (open) set `U`. -/
structure IsHInf (f : ℂ → ℂ) (U : Set ℂ) : Prop where
  /-- `f` is analytic on `U`. -/
  differentiableOn : DifferentiableOn ℂ f U
  /-- `f` is bounded on `U`. -/
  exists_bound : ∃ C : ℝ, ∀ z ∈ U, ‖f z‖ ≤ C

/-- `H^∞(U)` as a subspace of the space of all functions `ℂ → ℂ`. -/
def hInfSubmodule (U : Set ℂ) : Submodule ℂ (ℂ → ℂ) where
  carrier := {f | IsHInf f U}
  zero_mem' := ⟨differentiableOn_const 0, 0, fun _ _ ↦ by simp⟩
  add_mem' := by
    rintro f g ⟨hf, C, hC⟩ ⟨hg, D, hD⟩
    exact ⟨hf.add hg, C + D, fun z hz ↦ (norm_add_le _ _).trans (add_le_add (hC z hz) (hD z hz))⟩
  smul_mem' := by
    rintro c f ⟨hf, C, hC⟩
    refine ⟨hf.const_smul c, ‖c‖ * C, fun z hz ↦ ?_⟩
    rw [Pi.smul_apply, norm_smul]
    exact mul_le_mul_of_nonneg_left (hC z hz) (norm_nonneg c)

/-- `S` is a relatively closed subset of `O`. -/
def IsRelClosed (S O : Set ℂ) : Prop := ∃ F : Set ℂ, IsClosed F ∧ S = O ∩ F

/-- `(S₁, S₂)` is a *bounded separation pair* (bs-pair) in `O`: every `f ∈ H^∞(O \ (S₁ ∪ S₂))` is
`f₁ + f₂` with `f_j ∈ H^∞(O \ S_j)`. The set `O` is meant to be open and `S₁`, `S₂` relatively
closed in it. -/
def IsBSPair (O S₁ S₂ : Set ℂ) : Prop :=
  ∀ f : ℂ → ℂ, IsHInf f (O \ (S₁ ∪ S₂)) →
    ∃ f₁ f₂ : ℂ → ℂ, IsHInf f₁ (O \ S₁) ∧ IsHInf f₂ (O \ S₂) ∧
      ∀ z ∈ O \ (S₁ ∪ S₂), f z = f₁ z + f₂ z

/-- The same property for two open sets: every `f ∈ H^∞(G₁ ∩ G₂)` is `f₁ + f₂` with
`f_j ∈ H^∞(G_j)`. -/
def SplitsBoundedly (G₁ G₂ : Set ℂ) : Prop :=
  ∀ f : ℂ → ℂ, IsHInf f (G₁ ∩ G₂) →
    ∃ f₁ f₂ : ℂ → ℂ, IsHInf f₁ G₁ ∧ IsHInf f₂ G₂ ∧ ∀ z ∈ G₁ ∩ G₂, f z = f₁ z + f₂ z

/-! ### Carleson measures in the half-plane -/

/-- `ν` is a Carleson measure in the upper half-plane: `ν(B) ≤ C (b - a)` for all the Carleson boxes
`B = (a, b) × (0, b - a)`. -/
def IsCarlesonHalfPlane (ν : Measure ℂ) : Prop :=
  ∃ C : ℝ, ∀ a b : ℝ, a < b → ν (Ioo a b ×ℂ Ioo 0 (b - a)) ≤ ENNReal.ofReal (C * (b - a))

/-! ### Sectors and graphs -/

/-- The sector `A_k = {ξ + iη : ξ > 0, |η| < k ξ}`. -/
def sector (k : ℝ) : Set ℂ := {z : ℂ | 0 < z.re ∧ |z.im| < k * z.re}

/-- The upper half `A_k⁺ = {ξ + iη : ξ > 0, 0 < η < k ξ}` of the sector `A_k`. -/
def upperSector (k : ℝ) : Set ℂ := {z : ℂ | 0 < z.re ∧ 0 < z.im ∧ z.im < k * z.re}

/-- The point `t + iφ(t)` of the graph of the real function `φ`. -/
def graphPt (φ : ℝ → ℝ) (t : ℝ) : ℂ := (t : ℂ) + (φ t : ℂ) * I

/-- `φ` is of class `C¹` on `[0, b]` and `φ(0) = φ'(0) = 0`. -/
structure IsFlatAtZero (φ : ℝ → ℝ) (b : ℝ) : Prop where
  /-- `φ` is of class `C¹` on `[0, b]`. -/
  contDiffOn : ContDiffOn ℝ 1 φ (Icc 0 b)
  /-- `φ(0) = 0`. -/
  map_zero : φ 0 = 0
  /-- `φ'(0) = 0`. -/
  derivWithin_zero : derivWithin φ (Icc 0 b) 0 = 0

/-- Condition (17) of the paper on one function: `φ` is of class `C^{1+ε}` on `[0, b]` for some
`ε > 0`, and `φ(0) = φ'(0) = 0`. -/
structure IsHolderFlatAtZero (φ : ℝ → ℝ) (b : ℝ) : Prop extends IsFlatAtZero φ b where
  /-- `φ'` is Hölder continuous on `[0, b]`. -/
  holder : ∃ ε H : ℝ, 0 < ε ∧ ∀ s ∈ Icc 0 b, ∀ t ∈ Icc 0 b,
    |derivWithin φ (Icc 0 b) s - derivWithin φ (Icc 0 b) t| ≤ H * |s - t| ^ ε

/-! ### Arcs -/

/-- `γ : [0, 1] → ℂ` is a simple regular arc of class `C^{1+ε}`, for some `ε > 0`, that starts at
`0` and lies in the upper half-plane for `t > 0`. -/
structure IsArc (γ : ℝ → ℂ) : Prop where
  /-- `γ` is of class `C¹` on `[0, 1]`. -/
  contDiffOn : ContDiffOn ℝ 1 γ (Icc 0 1)
  /-- `γ'` is Hölder continuous on `[0, 1]`. -/
  holder : ∃ ε H : ℝ, 0 < ε ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
    ‖derivWithin γ (Icc 0 1) s - derivWithin γ (Icc 0 1) t‖ ≤ H * |s - t| ^ ε
  /-- `γ` is simple. -/
  injOn : InjOn γ (Icc 0 1)
  /-- `γ'` does not vanish. -/
  derivWithin_ne_zero : ∀ t ∈ Icc (0 : ℝ) 1, derivWithin γ (Icc 0 1) t ≠ 0
  /-- `γ` starts at `0`. -/
  map_zero : γ 0 = 0
  /-- `γ(t)` is in the upper half-plane for `t > 0`. -/
  im_pos : ∀ t ∈ Ioc (0 : ℝ) 1, 0 < (γ t).im

/-- The trajectory of `γ` without its initial point. -/
def trajectory (γ : ℝ → ℂ) : Set ℂ := γ '' Ioc 0 1

/-- The unit tangent vector `τ` of `γ` at its initial point. -/
def unitTangent (γ : ℝ → ℂ) : ℂ :=
  derivWithin γ (Icc 0 1) 0 / (‖derivWithin γ (Icc 0 1) 0‖ : ℂ)

/-! ### Jordan domains -/

/-- A Jordan domain: a bounded connected open set whose boundary is a simple closed curve, that is,
homeomorphic to the circle. -/
structure IsJordanDomain (U : Set ℂ) : Prop where
  /-- `U` is open. -/
  isOpen : IsOpen U
  /-- `U` is connected. -/
  isConnected : IsConnected U
  /-- `U` is bounded. -/
  isBounded : Bornology.IsBounded U
  /-- The boundary of `U` is a simple closed curve. -/
  frontier : Nonempty (_root_.frontier U ≃ₜ Circle)

end SepSing
