/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import SeparationOfSingularities.Defs

/-!
# A bs-pair of hyperbolically close sets (Theorem 8)

`S₊` is a union of disjoint closed discs `B_n` with centres `ζ_n = ξ_n + ig(ξ_n)` in the first
quadrant, tending to the origin, and `S₋` is the reflected set. If `∑ r_n / g(ξ_n) < ∞`, the pair
`(S₊, S₋)` is a bs-pair in the right half-plane, although the hyperbolic distance between `B_n` and
its reflection may tend to `0`.

The paper prints the condition `r_n < ½ min(ξ_n - ξ_{n-1}, ξ_{n+1} - ξ_n)`, where the differences
are negative because `ξ` decreases. It is stated here with the signs changed.
-/

@[expose] public noncomputable section

open Complex Set MeasureTheory Metric Filter Topology
open scoped ComplexConjugate Real

namespace SepSing

/-- The hypotheses of Section 3.3: `0 < g(ξ) ≤ ξ` on `(0, b]`, `ξ_n ∈ (0, b]` decreases strictly to
`0`, `∑ r_n / g(ξ_n) < ∞`, `0 < r_n < g(ξ_n)` and
`r_n < ½ min(ξ_{n-1} - ξ_n, ξ_n - ξ_{n+1})`. -/
structure DiscData (g : ℝ → ℝ) (b : ℝ) (ξ r : ℕ → ℝ) : Prop where
  /-- `g > 0` on `(0, b]`. -/
  g_pos : ∀ t ∈ Ioc 0 b, 0 < g t
  /-- `g(t) ≤ t` on `(0, b]`. -/
  g_le : ∀ t ∈ Ioc 0 b, g t ≤ t
  /-- `ξ_n ∈ (0, b]`. -/
  mem_Ioc : ∀ n, ξ n ∈ Ioc 0 b
  /-- `ξ` is strictly decreasing. -/
  strictAnti : StrictAnti ξ
  /-- `ξ_n → 0`. -/
  tendsto_zero : Tendsto ξ atTop (𝓝 0)
  /-- `r_n > 0`. -/
  r_pos : ∀ n, 0 < r n
  /-- `∑ r_n / g(ξ_n) < ∞`. -/
  summable : Summable fun n ↦ r n / g (ξ n)
  /-- `r_n < g(ξ_n)`. -/
  r_lt : ∀ n, r n < g (ξ n)
  /-- `r_n < ½ (ξ_n - ξ_{n+1})`. -/
  r_lt_next : ∀ n, r n < (ξ n - ξ (n + 1)) / 2
  /-- `r_{n+1} < ½ (ξ_n - ξ_{n+1})`. -/
  r_lt_prev : ∀ n, r (n + 1) < (ξ n - ξ (n + 1)) / 2

/-- The set `S₊ = ⋃ B_n`, where `B_n` is the closed disc with centre `ξ_n + ig(ξ_n)` and radius
`r_n`. -/
def discsAbove (g : ℝ → ℝ) (ξ r : ℕ → ℝ) : Set ℂ := ⋃ n, closedBall (graphPt g (ξ n)) (r n)

/-- The set `S₋ = ⋃ B̄_n`, the reflection of `S₊` in the real line. -/
def discsBelow (g : ℝ → ℝ) (ξ r : ℕ → ℝ) : Set ℂ :=
  ⋃ n, closedBall (conj (graphPt g (ξ n))) (r n)

variable {g : ℝ → ℝ} {b : ℝ} {ξ r : ℕ → ℝ}

/-- `S₊` is relatively closed in the right half-plane. -/
theorem DiscData.isRelClosed_discsAbove (h : DiscData g b ξ r) :
    IsRelClosed (discsAbove g ξ r) {z : ℂ | 0 < z.re} := sorry

/-- `S₋` is relatively closed in the right half-plane. -/
theorem DiscData.isRelClosed_discsBelow (h : DiscData g b ξ r) :
    IsRelClosed (discsBelow g ξ r) {z : ℂ | 0 < z.re} := sorry

/-- The hyperbolic distance of `ζ_n` and its reflection in the right half-plane is comparable with
`g(ξ_n) / ξ_n`: the pseudo-hyperbolic distance of `ξ + iη` and `ξ - iη` is `η / √(ξ² + η²)`. -/
theorem pseudoHyperbolic_conj {x y : ℝ} (hy : 0 ≤ y) :
    ‖((x : ℂ) + y * I) - conj ((x : ℂ) + y * I)‖ / ‖((x : ℂ) + y * I) + ((x : ℂ) + y * I)‖ =
      y / Real.sqrt (x ^ 2 + y ^ 2) := sorry

/-- **The note after Theorem 8.** The pseudo-hyperbolic distance `|z - w| / |z + w̄|` in the right
half-plane of the points of `B_n` and of its reflection is comparable with `g(ξ_n) / ξ_n`. -/
theorem DiscData.exists_pseudoHyperbolic_bounds (h : DiscData g b ξ r) :
    ∃ c C : ℝ, 0 < c ∧ ∀ n, ∀ z ∈ closedBall (graphPt g (ξ n)) (r n),
      ∀ w ∈ closedBall (conj (graphPt g (ξ n))) (r n),
      c * (g (ξ n) / ξ n) ≤ ‖z - w‖ / ‖z + conj w‖ ∧
        ‖z - w‖ / ‖z + conj w‖ ≤ C * (g (ξ n) / ξ n) := sorry

/-- **The singular part of a bounded function at a disc.** If `f` is analytic and bounded by `M` in
the annulus `r < |z - c| < R`, then `f = p + q` there, where `q` is analytic in `|z - c| < R` and
`p` is analytic in `|z - c| > r`, vanishes at infinity and satisfies `|p(z)| ≤ M r / (|z - c| - r)`.
-/
theorem exists_singular_part {f : ℂ → ℂ} {c : ℂ} {r R M : ℝ} (hr : 0 < r) (hrR : r < R)
    (hf : DifferentiableOn ℂ f (ball c R \ closedBall c r))
    (hM : ∀ z ∈ ball c R \ closedBall c r, ‖f z‖ ≤ M) :
    ∃ p q : ℂ → ℂ, DifferentiableOn ℂ p (closedBall c r)ᶜ ∧ DifferentiableOn ℂ q (ball c R) ∧
      (∀ z ∈ ball c R \ closedBall c r, f z = p z + q z) ∧
      ∀ z ∈ (closedBall c r)ᶜ, ‖p z‖ ≤ M * r / (‖z - c‖ - r) := sorry

/-- **The Cauchy integral formula (38) in a half-plane `Re z > e`.** If `k` is analytic in `Re z >
e'`, `e' < e`, and `|k(z)| ≤ M / (1 + |z|)` there, then `k(ζ) = -(1/2πi) ∫_{Re z = e} k(z) dz / (z -
ζ)` for `Re ζ > e`, where the line is oriented upwards. -/
theorem eq_integral_verticalLine {k : ℂ → ℂ} {e e' M : ℝ} (he : e' < e)
    (hk : DifferentiableOn ℂ k {z | e' < z.re}) (hM : ∀ z : ℂ, e' < z.re → ‖k z‖ ≤ M / (1 + ‖z‖))
    {ζ : ℂ} (hζ : e < ζ.re) :
    k ζ = -(2 * π * I)⁻¹ * ∫ y : ℝ, k (e + y * I) * I / ((e + y * I) - ζ) := sorry

/-- The Cauchy integral over the line `Re z = e` vanishes for a function that is analytic on the
other side of the line. -/
theorem integral_verticalLine_eq_zero {p : ℂ → ℂ} {e e' M : ℝ} (he : e < e')
    (hp : DifferentiableOn ℂ p {z | z.re < e'}) (hM : ∀ z : ℂ, z.re < e' → ‖p z‖ ≤ M / (1 + ‖z‖))
    {ζ : ℂ} (hζ : e < ζ.re) : ∫ y : ℝ, p (e + y * I) * I / ((e + y * I) - ζ) = 0 := sorry

/-- **The estimate (42)**: the Cauchy integral over the line `Re z = e` of a function bounded by
`M / |1 + z|` is `O(log(1 / (Re ζ - e)))`, uniformly in `0 ≤ e`. -/
theorem exists_norm_integral_verticalLine_le (R : ℝ) :
    ∃ C : ℝ, ∀ (e : ℝ) (k : ℝ → ℂ) (M : ℝ) (ζ : ℂ), 0 ≤ e → 0 ≤ M →
      (∀ y : ℝ, ‖k y‖ ≤ M / ‖(1 + e + y * I : ℂ)‖) → e < ζ.re → ‖ζ‖ ≤ R →
      ‖∫ y : ℝ, k y * I / ((e + y * I) - ζ)‖ ≤ C * M * (1 + |Real.log (ζ.re - e)|) := sorry

/-- **The weak form of the Phragmén–Lindelöf theorem** used in Section 3.3: a function analytic in
the truncated sector `A_k ∩ {|ζ| < R}`, continuous up to the boundary off the origin, bounded by `M`
on the boundary off the origin and `O(log(1/|ζ|))` at the origin is bounded by `M`. -/
theorem norm_le_of_log_growth_sector {k R M A B : ℝ} (hk : 0 < k) (hR : 0 < R) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (sector k ∩ ball 0 R))
    (hFc : ContinuousOn F (closure (sector k ∩ ball 0 R) \ {0}))
    (hM : ∀ z ∈ frontier (sector k ∩ ball 0 R) \ {0}, ‖F z‖ ≤ M)
    (hlog : ∀ z ∈ sector k ∩ ball 0 R, ‖F z‖ ≤ A + B * |Real.log ‖z‖|) :
    ∀ z ∈ sector k ∩ ball 0 R, ‖F z‖ ≤ M := sorry

/-- **Theorem 8.** `(S₊, S₋)` is a bs-pair in the right half-plane `Π`. -/
theorem theorem8 (h : DiscData g b ξ r) :
    IsBSPair {z : ℂ | 0 < z.re} (discsAbove g ξ r) (discsBelow g ξ r) := sorry

end SepSing
