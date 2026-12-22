/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import SeparationOfSingularities.Defs
import SeparationOfSingularities.Localization
import SeparationOfSingularities.SeparatedByGraphs
import SeparationOfSingularities.TangentGraphs

/-!
# Pairs of arcs in the half-plane (Theorem 7)

Two simple regular `C^{1+ε}` arcs that start at `0`, stay in `ℂ⁺` and have disjoint trajectories.
(The paper prints the hypothesis `γ₁(t) ≠ γ₂(t)`, which must be read as disjointness of the
trajectories; see `SeparationOfSingularities.Errata`.) As in the paper, the theorem follows from
Theorems 4, 5 and 6 by the localization theorem.
-/

public section

open Complex Set MeasureTheory Metric Filter Topology UpperHalfPlane
open scoped Real

namespace SepSing

variable {γ γ₁ γ₂ : ℝ → ℂ}

/-- The trajectory of an arc, without its initial point, is relatively closed in `ℂ⁺`. -/
theorem IsArc.isRelClosed_trajectory (hγ : IsArc γ) :
    IsRelClosed (trajectory γ) upperHalfPlaneSet := sorry

/-- The closure of the trajectory is the trajectory with the origin. -/
theorem IsArc.closure_trajectory (hγ : IsArc γ) :
    closure (trajectory γ) = insert 0 (trajectory γ) := sorry

/-- Near the origin an arc is a graph over its tangent: there are `b > 0` and `φ` with
`φ(0) = φ'(0) = 0` such that, in a disc centred at `0`, the trajectory is
`{τ (t + iφ(t)) : 0 < t ≤ b}`, and the trajectory contains this whole set. -/
theorem IsArc.exists_graph (hγ : IsArc γ) :
    ∃ (b δ : ℝ) (φ : ℝ → ℝ), 0 < b ∧ 0 < δ ∧ IsHolderFlatAtZero φ b ∧
      (∀ t ∈ Ioc 0 b, unitTangent γ * graphPt φ t ∈ trajectory γ) ∧
      ∀ z ∈ trajectory γ ∩ ball 0 δ, ∃ t ∈ Ioc 0 b, z = unitTangent γ * graphPt φ t := sorry

/-- **Theorem 7, I.** If the unit tangents `τ₁`, `τ₂` at the origin are different, then `(S₁, S₂)`
is a bs-pair in `ℂ⁺`. -/
theorem theorem7_I (hγ₁ : IsArc γ₁) (hγ₂ : IsArc γ₂)
    (hd : Disjoint (trajectory γ₁) (trajectory γ₂)) (hτ : unitTangent γ₁ ≠ unitTangent γ₂) :
    IsBSPair upperHalfPlaneSet (trajectory γ₁) (trajectory γ₂) := sorry

/-- **Theorem 7, II(a).** If `τ₁ = τ₂` and `Im τ₁ > 0`, then `(S₁, S₂)` is not a bs-pair in `ℂ⁺`. -/
theorem theorem7_IIa (hγ₁ : IsArc γ₁) (hγ₂ : IsArc γ₂)
    (hd : Disjoint (trajectory γ₁) (trajectory γ₂)) (hτ : unitTangent γ₁ = unitTangent γ₂)
    (him : 0 < (unitTangent γ₁).im) :
    ¬ IsBSPair upperHalfPlaneSet (trajectory γ₁) (trajectory γ₂) := sorry

/-- **Theorem 7, II(b).** Let `τ₁ = τ₂ = s` with `s = 1` or `s = -1`. Near the origin the arcs are
the graphs `{st + iφ_j(t) : 0 < t ≤ b}` of functions with `φ_j(0) = φ_j'(0) = 0`, and for any such
functions `(S₁, S₂)` is a bs-pair in `ℂ⁺` if and only if `liminf_{t → 0} |φ₁ - φ₂| / φ₁ > 0`. -/
theorem theorem7_IIb (hγ₁ : IsArc γ₁) (hγ₂ : IsArc γ₂)
    (hd : Disjoint (trajectory γ₁) (trajectory γ₂)) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hτ₁ : unitTangent γ₁ = s) (hτ₂ : unitTangent γ₂ = s) :
    (∃ (b δ : ℝ) (φ₁ φ₂ : ℝ → ℝ), 0 < b ∧ 0 < δ ∧ IsHolderFlatAtZero φ₁ b ∧
      IsHolderFlatAtZero φ₂ b ∧
      trajectory γ₁ ∩ ball 0 δ = (fun t : ℝ ↦ ((s * t : ℝ) : ℂ) + φ₁ t * I) '' Ioc 0 b ∩ ball 0 δ ∧
      trajectory γ₂ ∩ ball 0 δ =
        (fun t : ℝ ↦ ((s * t : ℝ) : ℂ) + φ₂ t * I) '' Ioc 0 b ∩ ball 0 δ) ∧
    ∀ (b δ : ℝ) (φ₁ φ₂ : ℝ → ℝ), 0 < b → 0 < δ → IsHolderFlatAtZero φ₁ b →
      IsHolderFlatAtZero φ₂ b →
      trajectory γ₁ ∩ ball 0 δ = (fun t : ℝ ↦ ((s * t : ℝ) : ℂ) + φ₁ t * I) '' Ioc 0 b ∩ ball 0 δ →
      trajectory γ₂ ∩ ball 0 δ =
        (fun t : ℝ ↦ ((s * t : ℝ) : ℂ) + φ₂ t * I) '' Ioc 0 b ∩ ball 0 δ →
      (IsBSPair upperHalfPlaneSet (trajectory γ₁) (trajectory γ₂) ↔
        0 < liminf (fun t ↦ ((|φ₁ t - φ₂ t| / φ₁ t : ℝ) : EReal)) (𝓝[>] 0)) := sorry

end SepSing
