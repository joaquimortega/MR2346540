/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module


public import SeparationOfSingularities.Defs
import SeparationOfSingularities.Reduction
import SeparationOfSingularities.SectorSolution

/-!
# Transversal pairs

The results on transversal pairs that the paper quotes from [HN01] (Example 4.1 and Section 4.6,
Figure 6) and from Polyakov. The transversality at a common boundary point `p` is expressed with
cones instead of tangents of arcs: the points of `S₁` and `S₂` near `p` are separated by an angle,
and `O` has an exterior cone at `p`. Arcs of class `C¹` that meet at positive angles satisfy this.
The proof is the one of Section 1.6, with the reflected point `|z| e`, where `e` is the axis of the
exterior cone.
-/

@[expose] public section

open Complex Set MeasureTheory Metric Filter Topology UpperHalfPlane
open scoped Real

namespace SepSing

/-- `S₁` and `S₂` meet transversally at the point `p` of the boundary of `O`: near `p`,
* the points of `S₁` and `S₂` are separated by an angle: `|z - w| ≥ c |z - p|` for `z ∈ S₁` and
  `w ∈ S₂`;
* the set `O` does not meet a cone with vertex `p` and axis `e`: `|ζ - (p + te)| ≥ ct` for `ζ ∈ O`
  and `t ≥ 0`. -/
def IsTransversalAt (O S₁ S₂ : Set ℂ) (p : ℂ) : Prop :=
  ∃ (c δ : ℝ) (e : ℂ), 0 < c ∧ 0 < δ ∧ ‖e‖ = 1 ∧
    (∀ z ∈ S₁ ∩ ball p δ, ∀ w ∈ S₂ ∩ ball p δ, c * ‖z - p‖ ≤ ‖z - w‖) ∧
    ∀ ζ ∈ O ∩ ball p δ, ∀ t : ℝ, 0 ≤ t → c * t ≤ ‖ζ - (p + t * e)‖

variable {O S₁ S₂ G₁ G₂ : Set ℂ}

/-- **Transversal pairs ([HN01]).** Let `S₁`, `S₂` be bounded, disjoint and relatively closed in the
open set `O`. If their closures have finitely many common points and `S₁`, `S₂` are transversal at
each of them, then `(S₁, S₂)` is a bs-pair in `O`. -/
theorem isBSPair_of_isTransversalAt (hO : IsOpen O) (h₁ : IsRelClosed S₁ O)
    (h₂ : IsRelClosed S₂ O) (hb₁ : Bornology.IsBounded S₁) (hb₂ : Bornology.IsBounded S₂)
    (hd : Disjoint S₁ S₂) (hfin : (closure S₁ ∩ closure S₂).Finite)
    (ht : ∀ p ∈ closure S₁ ∩ closure S₂, IsTransversalAt O S₁ S₂ p) :
    IsBSPair O S₁ S₂ := sorry

/-- **The situation of Figure 6 ([HN01], Example 4.1 and Section 4.6).** Let `G₁`, `G₂` be bounded
open sets whose boundaries cross transversally at finitely many points, in the sense that `G₂ \ G₁`
and `G₁ \ G₂` are transversal in `G₁ ∪ G₂` at the common points of their closures. Then every
function of `H^∞(G₁ ∩ G₂)` splits. -/
theorem splitsBoundedly_of_isTransversalAt (hG₁ : IsOpen G₁) (hG₂ : IsOpen G₂)
    (hb₁ : Bornology.IsBounded G₁) (hb₂ : Bornology.IsBounded G₂)
    (hfin : (closure (G₂ \ G₁) ∩ closure (G₁ \ G₂)).Finite)
    (ht : ∀ p ∈ closure (G₂ \ G₁) ∩ closure (G₁ \ G₂),
      IsTransversalAt (G₁ ∪ G₂) (G₂ \ G₁) (G₁ \ G₂) p) :
    SplitsBoundedly G₁ G₂ := sorry

/-- **Polyakov's splitting** for the half-discs `G₁ = 𝔻 ∩ {Im z > 0}` and `G₂ = 𝔻 ∩ {Re z > 0}`. The
paper quotes it with `f_j` bounded in `G_j ∩ ½𝔻`; the functions `f_j` can be taken bounded in `G_j`.
-/
theorem polyakov_splitsBoundedly :
    SplitsBoundedly (ball 0 1 ∩ {z : ℂ | 0 < z.im}) (ball 0 1 ∩ {z : ℂ | 0 < z.re}) := sorry

/-- An example for Figure 6 with two Jordan domains: two discs of radius `√2` whose boundaries cross
at right angles at `±i`. -/
theorem splitsBoundedly_discs :
    SplitsBoundedly (ball (-1 : ℂ) (Real.sqrt 2)) (ball (1 : ℂ) (Real.sqrt 2)) := sorry

end SepSing
