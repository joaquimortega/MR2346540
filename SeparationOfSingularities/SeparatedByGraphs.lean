/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import SeparationOfSingularities.Reduction
public import SeparationOfSingularities.Corridor
import SeparationOfSingularities.Jones

/-!
# Pairs separated by graphs (Theorems 3 and 4, Section 1.4)

Theorem 4 is proved for relatively closed subsets of an open set `O ⊆ ℂ⁺`; in the paper they are
relatively closed in `ℂ⁺`.
-/

public section

open Complex Set MeasureTheory Metric Filter Topology UpperHalfPlane
open scoped ENNReal Real NNReal

namespace SepSing

variable {O S₁ S₂ U₁ U₂ : Set ℂ}

/-- **Theorem 3.** Let `S₁`, `S₂` be relatively closed subsets of the open set `O ⊆ ℂ⁺`. Suppose
that there is a locally Lipschitz real function `χ` in `ℂ⁺` with `χ = 0` near `S₁` and `χ = 1` near
`S₂`, vanishing for `|z| > R`, such that `|∇χ| dA` is a Carleson measure in `ℂ⁺` and
`|∇χ(ζ)| ≤ C / Im ζ` for almost all `ζ`. Then `(S₁, S₂)` is a bs-pair in `O`. -/
theorem theorem3 (hO : IsOpen O) (hOC : O ⊆ upperHalfPlaneSet) (h₁ : IsRelClosed S₁ O)
    (h₂ : IsRelClosed S₂ O) {χ : ℂ → ℝ} (hχ : LocallyLipschitzOn upperHalfPlaneSet χ)
    (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (hSU₁ : S₁ ⊆ U₁) (hSU₂ : S₂ ⊆ U₂)
    (hχ₁ : ∀ z ∈ O ∩ U₁, χ z = 0) (hχ₂ : ∀ z ∈ O ∩ U₂, χ z = 1)
    {R : ℝ} (hR : ∀ z ∈ upperHalfPlaneSet, R < ‖z‖ → χ z = 0)
    (ha : IsCarlesonHalfPlane
      ((volume.restrict upperHalfPlaneSet).withDensity fun z ↦ ‖fderiv ℝ χ z‖ₑ))
    (hb : ∃ C : ℝ, ∀ᵐ z ∂volume.restrict upperHalfPlaneSet, ‖fderiv ℝ χ z‖ ≤ C / z.im) :
    IsBSPair O S₁ S₂ := sorry

/-- **Theorem 4.** Let `S₁`, `S₂` be bounded relatively closed subsets of the open set `O ⊆ ℂ⁺`, `g`
a non-negative Lipschitz function on the line and `μ > 0`. If `S₁` lies in `{η < g(ξ)}` and `S₂` in
`{η > (1 + μ) g(ξ)}`, then `(S₁, S₂)` is a bs-pair in `O`. -/
theorem theorem4 (hO : IsOpen O) (hOC : O ⊆ upperHalfPlaneSet) (h₁ : IsRelClosed S₁ O)
    (h₂ : IsRelClosed S₂ O) (hb₁ : Bornology.IsBounded S₁) (hb₂ : Bornology.IsBounded S₂)
    {g : ℝ → ℝ} {L : ℝ≥0} (hg : ∀ t, 0 ≤ g t) (hL : LipschitzWith L g) {μ : ℝ} (hμ : 0 < μ)
    (hS₁ : ∀ z ∈ S₁, z.im < g z.re) (hS₂ : ∀ z ∈ S₂, (1 + μ) * g z.re < z.im) :
    IsBSPair O S₁ S₂ := sorry

/-- **Sets separated by two graphs.** Let `φ₁, φ₂` be Lipschitz on `[0, b]`, `φ_j(0) = 0`, `φ₁ > 0`
and `φ₂ - φ₁ ≥ l φ₁` on `(0, b]`, `l > 0`. If `S₁` is below the graph of `φ₁` and `S₂` above the
graph of `φ₂` or in `Re z ≤ 0`, then `(S₁, S₂)` is a bs-pair in `O`. This is Theorem 4 for `g = (φ₁
+ φ₂) / 2`, as in the proof of Theorem 7. -/
theorem isBSPair_of_graphs (hO : IsOpen O) (hOC : O ⊆ upperHalfPlaneSet) (h₁ : IsRelClosed S₁ O)
    (h₂ : IsRelClosed S₂ O) (hb₁ : Bornology.IsBounded S₁) (hb₂ : Bornology.IsBounded S₂)
    {φ₁ φ₂ : ℝ → ℝ} {b l : ℝ} {L : ℝ≥0} (hb : 0 < b) (hL₁ : LipschitzOnWith L φ₁ (Icc 0 b))
    (hL₂ : LipschitzOnWith L φ₂ (Icc 0 b)) (h0₁ : φ₁ 0 = 0) (h0₂ : φ₂ 0 = 0)
    (hpos : ∀ t ∈ Ioc 0 b, 0 < φ₁ t) (hl : 0 < l) (hle : ∀ t ∈ Ioc 0 b, l * φ₁ t ≤ φ₂ t - φ₁ t)
    (hS₁ : ∀ z ∈ S₁, z.re ∈ Ioc 0 b ∧ z.im ≤ φ₁ z.re)
    (hS₂ : ∀ z ∈ S₂, z.re ≤ 0 ∨ z.re ≤ b ∧ φ₂ z.re ≤ z.im) : IsBSPair O S₁ S₂ := sorry

/-- **Example 1**: sets separated by a sector `{ξ + iη : ξ > 0, kξ < η < (1 + μ)kξ}`. -/
theorem example1 (h₁ : IsRelClosed S₁ upperHalfPlaneSet) (h₂ : IsRelClosed S₂ upperHalfPlaneSet)
    (hb₁ : Bornology.IsBounded S₁) (hb₂ : Bornology.IsBounded S₂) {k μ : ℝ} (hk : 0 < k)
    (hμ : 0 < μ) (hS₁ : ∀ z ∈ S₁, z.im < k * z.re)
    (hS₂ : ∀ z ∈ S₂, z.re ≤ 0 ∨ (1 + μ) * k * z.re < z.im) :
    IsBSPair upperHalfPlaneSet S₁ S₂ := sorry

/-- **Example 2**: `g(ξ) = dist(ξ, ℝ \ G)` for a bounded open set `G ⊆ ℝ`. -/
theorem example2 (h₁ : IsRelClosed S₁ upperHalfPlaneSet) (h₂ : IsRelClosed S₂ upperHalfPlaneSet)
    (hb₁ : Bornology.IsBounded S₁) (hb₂ : Bornology.IsBounded S₂) {G : Set ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hS₁ : ∀ z ∈ S₁, z.im < infDist z.re Gᶜ)
    (hS₂ : ∀ z ∈ S₂, (1 + μ) * infDist z.re Gᶜ < z.im) :
    IsBSPair upperHalfPlaneSet S₁ S₂ := sorry

/-- **Example 3**: sets separated by a function `g ≥ 0` of class `C¹`. If `g(0) = g'(0) = 0`, the
sets `S₁` and `S₂` may be tangent at the origin. -/
theorem example3 (h₁ : IsRelClosed S₁ upperHalfPlaneSet) (h₂ : IsRelClosed S₂ upperHalfPlaneSet)
    (hb₁ : Bornology.IsBounded S₁) (hb₂ : Bornology.IsBounded S₂) {g : ℝ → ℝ}
    (hg : ∀ t, 0 ≤ g t) (hgC : ContDiff ℝ 1 g) {μ : ℝ} (hμ : 0 < μ)
    (hS₁ : ∀ z ∈ S₁, z.im < g z.re) (hS₂ : ∀ z ∈ S₂, (1 + μ) * g z.re < z.im) :
    IsBSPair upperHalfPlaneSet S₁ S₂ := sorry

end SepSing
