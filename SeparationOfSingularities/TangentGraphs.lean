/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module


public import SeparationOfSingularities.Defs
public import SeparationOfSingularities.Cells
import SeparationOfSingularities.NoSplitting
import SeparationOfSingularities.GraphFunctions

/-!
# Tangent graphs that do not form a bs-pair (Theorems 5 and 6)

The graphs over `(0, b]` of two functions `φ₁ < φ₂` of class `C^{1+ε}` with `φ_j(0) = φ_j'(0) = 0`.
The cells are the truncated sectors `A_k ∩ {Re ζ < 3x}` for Theorem 5 and squares with centre `x +
iφ₁(x)` and side `2φ₁(x)` for Theorem 6.
-/

public section

open Complex Set MeasureTheory Metric Filter Topology
open scoped Real

namespace SepSing

variable {O : Set ℂ} {φ₁ φ₂ : ℝ → ℝ} {b k R : ℝ}

/-- The cells of Theorem 5: the triangles `A_k ∩ {Re ζ < 3x}` with centres `A` such that `Re A = x`
and `|Im A| ≤ kx/2` are uniformly rotund. -/
theorem exists_sector_cell (hk : 0 < k) :
    ∃ c : ℝ, 0 < c ∧ ∀ (x : ℝ) (A : ℂ), 0 < x → A.re = x → |A.im| ≤ k * x / 2 →
      ∃ g : Cell, g.domain = sector k ∩ {z | z.re < 3 * x} ∧ g.center = A ∧ c ≤ g.rotundity := sorry

/-- The cells of Theorem 6: the open squares are uniformly rotund. -/
theorem exists_square_cell :
    ∃ c : ℝ, 0 < c ∧ ∀ (A : ℂ) (r : ℝ), 0 < r →
      ∃ g : Cell, g.domain = Ioo (A.re - r) (A.re + r) ×ℂ Ioo (A.im - r) (A.im + r) ∧
        g.center = A ∧ c ≤ g.rotundity := sorry

/-- The graph over `(0, b]` is relatively closed in every open set that contains it but not the
origin. -/
theorem isRelClosed_graph {φ : ℝ → ℝ} (hφ : IsFlatAtZero φ b) (h0 : (0 : ℂ) ∉ O)
    (h : graphPt φ '' Ioc 0 b ⊆ O) : IsRelClosed (graphPt φ '' Ioc 0 b) O := sorry

/-- **Theorem 5.** Let `S_j` be the graph over `(0, b]` of `φ_j`, where `φ₁ < φ₂` on `(0, b]`, `φ_j`
is of class `C^{1+ε}` and `φ_j(0) = φ_j'(0) = 0`. If the open set `O` contains `S₁`, `S₂` and `A_k ∩
{|ζ| < R}`, but not the origin, then `(S₁, S₂)` is not a bs-pair in `O`. (The hypothesis `0 ∉ O` is
implicit in the paper: it means that `S₁` and `S₂` are relatively closed in `O`.) -/
theorem theorem5 (hO : IsOpen O) (h0 : (0 : ℂ) ∉ O) (hb : 0 < b) (hφ₁ : IsHolderFlatAtZero φ₁ b)
    (hφ₂ : IsHolderFlatAtZero φ₂ b) (hlt : ∀ t ∈ Ioc 0 b, φ₁ t < φ₂ t) (hk : 0 < k) (hR : 0 < R)
    (hOk : sector k ∩ ball 0 R ⊆ O) (h₁ : graphPt φ₁ '' Ioc 0 b ⊆ O)
    (h₂ : graphPt φ₂ '' Ioc 0 b ⊆ O) :
    ¬ IsBSPair O (graphPt φ₁ '' Ioc 0 b) (graphPt φ₂ '' Ioc 0 b) := sorry

/-- **Theorem 6.** Let `S_j` be the graph over `(0, b]` of `φ_j`, where `0 < φ₁ < φ₂` on `(0, b]`,
`φ_j` is of class `C^{1+ε}`, `φ_j(0) = φ_j'(0) = 0` and `liminf_{t → 0} (φ₂(t) - φ₁(t)) / φ₁(t) =
0`. If the open set `O` contains `S₁`, `S₂` and `A_k⁺ ∩ {|ζ| < R}`, but not the origin, then `(S₁,
S₂)` is not a bs-pair in `O`. -/
theorem theorem6 (hO : IsOpen O) (h0 : (0 : ℂ) ∉ O) (hb : 0 < b) (hφ₁ : IsHolderFlatAtZero φ₁ b)
    (hφ₂ : IsHolderFlatAtZero φ₂ b) (hpos : ∀ t ∈ Ioc 0 b, 0 < φ₁ t)
    (hlt : ∀ t ∈ Ioc 0 b, φ₁ t < φ₂ t)
    (hlim : liminf (fun t ↦ (((φ₂ t - φ₁ t) / φ₁ t : ℝ) : EReal)) (𝓝[>] 0) = 0)
    (hk : 0 < k) (hR : 0 < R) (hOk : upperSector k ∩ ball 0 R ⊆ O)
    (h₁ : graphPt φ₁ '' Ioc 0 b ⊆ O) (h₂ : graphPt φ₂ '' Ioc 0 b ⊆ O) :
    ¬ IsBSPair O (graphPt φ₁ '' Ioc 0 b) (graphPt φ₂ '' Ioc 0 b) := sorry

end SepSing
