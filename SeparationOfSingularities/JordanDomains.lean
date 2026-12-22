/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import SeparationOfSingularities.Defs
import SeparationOfSingularities.Arcs
import SeparationOfSingularities.SeparatedByGraphs
import SeparationOfSingularities.TangentGraphs
import SeparationOfSingularities.Localization
import TauCeti.Topology.JordanCurve.Basic

/-!
# Functions analytic in the intersection of Jordan domains (Section 3.2)

* If `G₁ ∪ G₂` agrees with `ℂ⁺` near the origin and the parts of the boundaries of `G₁` and `G₂`
  near the origin contain a pair of arcs that is not a bs-pair in `ℂ⁺`, not all functions of `H^∞(G₁
  ∩ G₂)` split. The proof is the one of the paper: a splitting in `G₁ ∩ G₂` is carried to `ℂ⁺` with
  the preseparation of [HN01]. This gives the situation of Figure 7 and the negative case of Figure
  8, with concrete examples of Jordan domains.
* When the arcs are tangent to the boundary of `G₁ ∪ G₂` (Figure 8) and `liminf (φ₂ - φ₁) / φ₁ > 0`,
  all functions split.
-/

public section

open Complex Set MeasureTheory Metric Filter Topology UpperHalfPlane
open scoped Real

namespace SepSing

variable {G₁ G₂ : Set ℂ}

/-- The domain `{x + iy : 0 < x < 1, α(x) < y < β(x)}` between two graphs is a Jordan domain, if
`α`, `β` are continuous on `[0, 1]`, `α < β` on `(0, 1]` and `α(0) ≤ β(0)`. -/
theorem isJordanDomain_between {α β : ℝ → ℝ} (hα : ContinuousOn α (Icc 0 1))
    (hβ : ContinuousOn β (Icc 0 1)) (h0 : α 0 ≤ β 0) (h : ∀ x ∈ Ioc (0 : ℝ) 1, α x < β x) :
    IsJordanDomain {z : ℂ | z.re ∈ Ioo 0 1 ∧ α z.re < z.im ∧ z.im < β z.re} := sorry

/-- The domain `{x + iy : 0 < y < 1, α(y) < x < β(y)}` is a Jordan domain under the same
hypotheses. -/
theorem isJordanDomain_between' {α β : ℝ → ℝ} (hα : ContinuousOn α (Icc 0 1))
    (hβ : ContinuousOn β (Icc 0 1)) (h0 : α 0 ≤ β 0) (h : ∀ x ∈ Ioc (0 : ℝ) 1, α x < β x) :
    IsJordanDomain {z : ℂ | z.im ∈ Ioo 0 1 ∧ α z.im < z.re ∧ z.re < β z.im} := sorry

/-- **The argument of Section 3.2.** Let `(S₁, S₂)` be a pair of relatively closed subsets
of the open set `Ω`, contained in `{|z| ≤ r}`, that is not a bs-pair in `Ω`. If `G₁, G₂ ⊆ Ω` are
open sets with `S_j ∩ G_j = ∅` whose union contains `Ω ∩ {|z| < R}`, `r < R`, then there is `f ∈
H^∞(G₁ ∩ G₂)` that is not `f₁ + f₂` with `f_j ∈ H^∞(G_j)`. (In the paper `Ω = ℂ⁺`; with Theorem 7
this covers the Figures 7 and 8.) -/
theorem not_splitsBoundedly_of_not_isBSPair {Ω S₁ S₂ : Set ℂ} (hΩ : IsOpen Ω) (hG₁ : IsOpen G₁)
    (hG₂ : IsOpen G₂) (hG₁Ω : G₁ ⊆ Ω) (hG₂Ω : G₂ ⊆ Ω) (h₁ : IsRelClosed S₁ Ω)
    (h₂ : IsRelClosed S₂ Ω) {r R : ℝ} (hrR : r < R)
    (hS₁ : S₁ ⊆ closedBall 0 r) (hS₂ : S₂ ⊆ closedBall 0 r) (hU : Ω ∩ ball 0 R ⊆ G₁ ∪ G₂)
    (hSG₁ : Disjoint S₁ G₁) (hSG₂ : Disjoint S₂ G₂) (hbs : ¬ IsBSPair Ω S₁ S₂) :
    ¬ SplitsBoundedly G₁ G₂ := sorry

/-- **Section 3.2, Figures 7 and 8, as in the paper.** Let `G₁, G₂ ⊆ ℂ⁺` be open sets whose union
contains `ℂ⁺ ∩ {|z| < R}`, and let the arcs `oM_j` be the trajectories of `γ_j`, with `oM_j`
disjoint from `G_j`. If the arcs are not a bs-pair in `ℂ⁺` (see Theorem 7), not all functions of
`H^∞(G₁ ∩ G₂)` split. -/
theorem section3_2_not_splits_of_not_isBSPair (hG₁ : IsOpen G₁) (hG₂ : IsOpen G₂)
    (hG₁C : G₁ ⊆ upperHalfPlaneSet) (hG₂C : G₂ ⊆ upperHalfPlaneSet) {γ₁ γ₂ : ℝ → ℂ}
    (hγ₁ : IsArc γ₁) (hγ₂ : IsArc γ₂) (hd : Disjoint (trajectory γ₁) (trajectory γ₂))
    (hbs : ¬ IsBSPair upperHalfPlaneSet (trajectory γ₁) (trajectory γ₂)) {R : ℝ} (hR : 0 < R)
    (hU : upperHalfPlaneSet ∩ ball 0 R ⊆ G₁ ∪ G₂) (h₁ : Disjoint (trajectory γ₁) G₁)
    (h₂ : Disjoint (trajectory γ₂) G₂) : ¬ SplitsBoundedly G₁ G₂ := sorry

/-- **Section 3.2, the situation of Figure 7.** Let `G₁, G₂ ⊆ ℂ⁺` be open sets whose union contains
`ℂ⁺ ∩ {|z| < R}`, and let the arcs `oM_j` be the trajectories of `γ_j` near the origin, with `oM_j`
disjoint from `G_j`. If the arcs have the same tangent `τ` at the origin and `Im τ > 0`, not all
functions of `H^∞(G₁ ∩ G₂)` split. -/
theorem section3_2_not_splits (hG₁ : IsOpen G₁) (hG₂ : IsOpen G₂)
    (hG₁C : G₁ ⊆ upperHalfPlaneSet) (hG₂C : G₂ ⊆ upperHalfPlaneSet) {γ₁ γ₂ : ℝ → ℂ}
    (hγ₁ : IsArc γ₁) (hγ₂ : IsArc γ₂) (hd : Disjoint (trajectory γ₁) (trajectory γ₂))
    (hτ : unitTangent γ₁ = unitTangent γ₂) (him : 0 < (unitTangent γ₁).im) {R : ℝ} (hR : 0 < R)
    (hU : upperHalfPlaneSet ∩ ball 0 R ⊆ G₁ ∪ G₂) (h₁ : Disjoint (trajectory γ₁) G₁)
    (h₂ : Disjoint (trajectory γ₂) G₂) : ¬ SplitsBoundedly G₁ G₂ := sorry

/-- **An example for Figure 7**: the Jordan domains `G₁ = {0 < y < 1, -1 < x < y²}` and
`G₂ = {0 < y < 1, -y² < x < 1}`. Their intersection is a Jordan domain, and not all functions of
`H^∞(G₁ ∩ G₂)` split. -/
theorem section3_2_example :
    let G₁ : Set ℂ := {z | z.im ∈ Ioo 0 1 ∧ -1 < z.re ∧ z.re < z.im ^ 2}
    let G₂ : Set ℂ := {z | z.im ∈ Ioo 0 1 ∧ -z.im ^ 2 < z.re ∧ z.re < 1}
    IsJordanDomain G₁ ∧ IsJordanDomain G₂ ∧ IsJordanDomain (G₁ ∩ G₂) ∧
      ¬ SplitsBoundedly G₁ G₂ := sorry

/-- **Section 3.2, Figure 8, positive case.** Let `G₁, G₂ ⊆ ℂ⁺` be bounded open sets such that near
the origin the complement of `G₁` in `G₁ ∪ G₂` is below the graph of `φ₁` and the complement of `G₂`
is above the graph of `φ₂` or in `Re z ≤ 0`, where `0 < φ₁ < φ₂` and `φ_j(0) = φ_j'(0) = 0`; let the
origin be the only common point of the closures of these complements. If `liminf_{x → 0} (φ₂ - φ₁) /
φ₁ > 0`, every function of `H^∞(G₁ ∩ G₂)` splits. -/
theorem section3_2_splits_of_tangent (hG₁ : IsOpen G₁) (hG₂ : IsOpen G₂)
    (hG₁C : G₁ ⊆ upperHalfPlaneSet) (hG₂C : G₂ ⊆ upperHalfPlaneSet)
    (hb₁ : Bornology.IsBounded G₁) (hb₂ : Bornology.IsBounded G₂) {φ₁ φ₂ : ℝ → ℝ} {b R : ℝ}
    (hb : 0 < b) (hR : 0 < R) (hφ₁ : IsFlatAtZero φ₁ b) (hφ₂ : IsFlatAtZero φ₂ b)
    (hpos : ∀ t ∈ Ioc 0 b, 0 < φ₁ t) (hlt : ∀ t ∈ Ioc 0 b, φ₁ t < φ₂ t)
    (hcl : closure (G₂ \ G₁) ∩ closure (G₁ \ G₂) ⊆ {0})
    (h₁ : ∀ z ∈ (G₂ \ G₁) ∩ ball 0 R, 0 < z.re ∧ z.im ≤ φ₁ z.re)
    (h₂ : ∀ z ∈ (G₁ \ G₂) ∩ ball 0 R, 0 < z.re → φ₂ z.re ≤ z.im)
    (hlim : 0 < liminf (fun t ↦ (((φ₂ t - φ₁ t) / φ₁ t : ℝ) : EReal)) (𝓝[>] 0)) :
    SplitsBoundedly G₁ G₂ := sorry

/-- **Tangent arcs, negative case, corner form** (`G₁ ∪ G₂` has a corner at `0`, as in the example
printed at the end of Section 3.2). Let `0 < φ₁ < φ₂` on `(0, 1]`, `H > 0`, `φ_j ∈ C^{1+ε}([0, 1])`,
`φ_j(0) = φ_j'(0) = 0` and `lim_{x → 0} (φ₂ - φ₁) / φ₁ = 0`. Then not all functions of `H^∞(G₁ ∩
G₂)` split, for `G₁ = {0 < x < 1, 0 < y < φ₂(x)}` and `G₂ = {0 < x < 1, φ₁(x) < y < H}`. (The paper
assumes `φ_j ∈ C¹` here, but refers to Theorem 7, which needs `C^{1+ε}`.) -/
theorem section3_2_not_splits_tangent {φ₁ φ₂ : ℝ → ℝ} {H : ℝ} (hφ₁ : IsHolderFlatAtZero φ₁ 1)
    (hφ₂ : IsHolderFlatAtZero φ₂ 1) (hpos : ∀ t ∈ Ioc (0 : ℝ) 1, 0 < φ₁ t)
    (hlt : ∀ t ∈ Ioc (0 : ℝ) 1, φ₁ t < φ₂ t) (hH : 0 < H)
    (hlim : Tendsto (fun t ↦ (φ₂ t - φ₁ t) / φ₁ t) (𝓝[>] 0) (𝓝 0)) :
    ¬ SplitsBoundedly {z | z.re ∈ Ioo 0 1 ∧ 0 < z.im ∧ z.im < φ₂ z.re}
      {z | z.re ∈ Ioo 0 1 ∧ φ₁ z.re < z.im ∧ z.im < H} := sorry

/-- **An example of the negative case with tangent arcs**: `φ₁(x) = x²`, `φ₂(x) = x² + x³`,
`G₁ = {0 < x < 1, 0 < y < φ₂(x)}`, `G₂ = {0 < x < 1, φ₁(x) < y < 3}`. -/
theorem section3_2_example_tangent :
    let G₁ : Set ℂ := {z | z.re ∈ Ioo 0 1 ∧ 0 < z.im ∧ z.im < z.re ^ 2 + z.re ^ 3}
    let G₂ : Set ℂ := {z | z.re ∈ Ioo 0 1 ∧ z.re ^ 2 < z.im ∧ z.im < 3}
    IsJordanDomain G₁ ∧ IsJordanDomain G₂ ∧ IsJordanDomain (G₁ ∩ G₂) ∧
      ¬ SplitsBoundedly G₁ G₂ := sorry

/-- **Tangent arcs, positive case, corner form** (as in the example printed at the end of Section
3.2). Let `0 < φ₁ < φ₂` on `(0, 1]`, `φ₂ < H` on `(0, 1)`, `φ_j(0) = φ_j'(0) = 0` and `liminf_{x →
0} (φ₂ - φ₁) / φ₁ > 0`. Then for the domains `G₁ = {0 < x < 1, 0 < y < φ₂(x)}` and `G₂ = {0 < x < 1,
φ₁(x) < y < H}` every function of `H^∞(G₁ ∩ G₂)` splits. -/
theorem section3_2_splits {φ₁ φ₂ : ℝ → ℝ} {H : ℝ} (hφ₁ : IsFlatAtZero φ₁ 1)
    (hφ₂ : IsFlatAtZero φ₂ 1) (hpos : ∀ t ∈ Ioc (0 : ℝ) 1, 0 < φ₁ t)
    (hlt : ∀ t ∈ Ioc (0 : ℝ) 1, φ₁ t < φ₂ t) (hH : ∀ t ∈ Ioo (0 : ℝ) 1, φ₂ t < H)
    (hlim : 0 < liminf (fun t ↦ (((φ₂ t - φ₁ t) / φ₁ t : ℝ) : EReal)) (𝓝[>] 0)) :
    SplitsBoundedly {z | z.re ∈ Ioo 0 1 ∧ 0 < z.im ∧ z.im < φ₂ z.re}
      {z | z.re ∈ Ioo 0 1 ∧ φ₁ z.re < z.im ∧ z.im < H} := sorry

/-- The example printed at the end of Section 3.2: `G₁ = {0 < x < 1, 0 < y < 2x²}` and
`G₂ = {0 < x < 1, x² < y < 2}`. -/
theorem section3_2_example_splits :
    SplitsBoundedly {z | z.re ∈ Ioo 0 1 ∧ 0 < z.im ∧ z.im < 2 * z.re ^ 2}
      {z | z.re ∈ Ioo 0 1 ∧ z.re ^ 2 < z.im ∧ z.im < 2} := sorry

end SepSing
