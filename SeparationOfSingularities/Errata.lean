/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import SeparationOfSingularities.Defs
import SeparationOfSingularities.Basic
import SeparationOfSingularities.TangentGraphs

/-!
# Statements that are false as printed

* **Theorem 7, I.** The paper assumes `γ₁(t) ≠ γ₂(t)` for `t ∈ (0, 1]`. This does not exclude that
  the trajectories meet for different values of the parameters. If they are tangent at a common
  point, the pair is not a bs-pair, although the tangents at the origin are different.
* **Section 3.3.** The printed condition `r_n < ½ min(ξ_n - ξ_{n-1}, ξ_{n+1} - ξ_n)` contradicts
  `r_n > 0`, since `ξ` decreases; and the inclusion `S₊ ⊆ A₂` does not hold in general.

The formula of Section 1.7 is treated in `SeparationOfSingularities.CorridorSolution`.
-/

public section

open Complex Set Metric UpperHalfPlane
open scoped Real

namespace SepSing

/-- **Theorem 7, I is false with the hypothesis `γ₁(t) ≠ γ₂(t)`.** The arcs `γ₁(t) = i(t + t²)` and
`γ₂(t) = 2t(2t - 1)² + 2it` have different tangents at `0` and `γ₁(t) ≠ γ₂(t)` for `t ∈ (0, 1]`, but
their trajectories are tangent at the point `i`, and they are not a bs-pair in `ℂ⁺`. -/
theorem theorem7_I_printed_false :
    let γ₁ : ℝ → ℂ := fun t ↦ ((t + t ^ 2 : ℝ) : ℂ) * I
    let γ₂ : ℝ → ℂ := fun t ↦ ((2 * t * (2 * t - 1) ^ 2 : ℝ) : ℂ) + ((2 * t : ℝ) : ℂ) * I
    IsArc γ₁ ∧ IsArc γ₂ ∧ (∀ t ∈ Ioc (0 : ℝ) 1, γ₁ t ≠ γ₂ t) ∧ unitTangent γ₁ ≠ unitTangent γ₂ ∧
      ¬ IsBSPair upperHalfPlaneSet (trajectory γ₁) (trajectory γ₂) := sorry

/-- The condition on the radii printed in Section 3.3 is contradictory. -/
theorem section3_3_condition_printed_false {ξ r : ℕ → ℝ} (hξ : StrictAnti ξ) {n : ℕ}
    (hr : 0 < r (n + 1)) :
    ¬ r (n + 1) < 1 / 2 * min (ξ (n + 1) - ξ n) (ξ (n + 2) - ξ (n + 1)) := sorry

/-- The inclusion `S₊ ⊆ A₂` of the proof of Theorem 8 can fail for a disc with centre `ξ + ig(ξ)`
and radius `r < min(g(ξ), ξ/2)`, `g(ξ) ≤ ξ`: take `ξ = g(ξ) = 1` and `r` near `1/2`. -/
theorem section3_3_inclusion_printed_false :
    ¬ closedBall (1 + I : ℂ) (49 / 100) ⊆ sector 2 := sorry

end SepSing
