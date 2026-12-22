/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import SeparationOfSingularities.Defs

/-!
# The Poincaré pair

The two half-lines `(-∞, 0]` and `[0, ∞)`, for which Poincaré proved the first theorem on the
separation of singularities, are not a bs-pair in `ℂ`. The paper quotes this fact from [HN01]. The
function that does not split is `1` in the upper half-plane and `-1` in the lower one.
-/

public section

open Complex Set MeasureTheory Metric Filter Topology
open scoped Real

namespace SepSing

/-- An entire function, up to an isolated singularity at the origin, with
`|h(z)| ≤ A + B |log |z||` is constant. -/
theorem exists_eq_const_of_norm_le_log {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h {0}ᶜ) {A B : ℝ}
    (hb : ∀ z ≠ 0, ‖h z‖ ≤ A + B * |Real.log ‖z‖|) : ∃ c, ∀ z ≠ 0, h z = c := sorry

/-- **The Poincaré pair** `S₁ = (-∞, 0]`, `S₂ = [0, ∞)` is not a bs-pair in `ℂ`. -/
theorem poincare_not_isBSPair :
    ¬ IsBSPair univ {z : ℂ | z.im = 0 ∧ z.re ≤ 0} {z : ℂ | z.im = 0 ∧ 0 ≤ z.re} := sorry

end SepSing
