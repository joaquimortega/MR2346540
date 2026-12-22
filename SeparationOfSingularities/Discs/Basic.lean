/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import SeparationOfSingularities.Defs

/-!
# Theorem 8: the data

The hypotheses of Section 3.3, the two unions of discs, and their elementary properties.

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

/-! ### Elementary properties of the data -/

/-- `g(ξ_n) > 0`. -/
lemma DiscData.gξ_pos (h : DiscData g b ξ r) (n : ℕ) : 0 < g (ξ n) :=
  h.g_pos _ (h.mem_Ioc n)

/-- `g(ξ_n) ≤ ξ_n`. -/
lemma DiscData.gξ_le (h : DiscData g b ξ r) (n : ℕ) : g (ξ n) ≤ ξ n :=
  h.g_le _ (h.mem_Ioc n)

/-- `ξ_n > 0`. -/
lemma DiscData.ξ_pos (h : DiscData g b ξ r) (n : ℕ) : 0 < ξ n := (h.mem_Ioc n).1

/-- `r_n < ξ_n / 2`. -/
lemma DiscData.r_lt_half (h : DiscData g b ξ r) (n : ℕ) : r n < ξ n / 2 := by
  linarith [h.r_lt_next n, h.ξ_pos (n + 1)]

/-- `∑ r_n < ∞`. -/
lemma DiscData.summable_r (h : DiscData g b ξ r) : Summable r := by
  refine Summable.of_nonneg_of_le (fun n ↦ (h.r_pos n).le) (fun n ↦ ?_) (h.summable.mul_left b)
  have hg := h.gξ_pos n
  have hgb : g (ξ n) ≤ b := (h.gξ_le n).trans (h.mem_Ioc n).2
  calc r n = g (ξ n) * (r n / g (ξ n)) := by field_simp
    _ ≤ b * (r n / g (ξ n)) := by
      gcongr
      exact div_nonneg (h.r_pos n).le hg.le

/-- The real part of a point of a graph. -/
@[simp] lemma graphPt_re (φ : ℝ → ℝ) (t : ℝ) : (graphPt φ t).re = t := by
  simp [graphPt]

/-- The imaginary part of a point of a graph. -/
@[simp] lemma graphPt_im (φ : ℝ → ℝ) (t : ℝ) : (graphPt φ t).im = φ t := by
  simp [graphPt]

/-- `|Re z - Re c| ≤ t` in the disc `|z - c| ≤ t`. -/
lemma abs_re_sub_le {z c : ℂ} {t : ℝ} (hz : ‖z - c‖ ≤ t) : |z.re - c.re| ≤ t := by
  rw [← sub_re]
  exact (abs_re_le_norm _).trans hz

/-- `|Im z - Im c| ≤ t` in the disc `|z - c| ≤ t`. -/
lemma abs_im_sub_le {z c : ℂ} {t : ℝ} (hz : ‖z - c‖ ≤ t) : |z.im - c.im| ≤ t := by
  rw [← sub_im]
  exact (abs_im_le_norm _).trans hz

/-- A sequence of positive numbers that is eventually bounded below by a positive constant is
bounded below by a positive constant. -/
lemma exists_pos_forall_le {a : ℕ → ℝ} (ha : ∀ n, 0 < a n) {c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ n in atTop, c ≤ a n) : ∃ d : ℝ, 0 < d ∧ ∀ n, d ≤ a n := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  have key : ∀ k, ∃ d : ℝ, 0 < d ∧ d ≤ c ∧ ∀ n < k, d ≤ a n := by
    intro k
    induction k with
    | zero => exact ⟨c, hc, le_rfl, by simp⟩
    | succ k ih =>
      obtain ⟨d, hd, hdc, hdn⟩ := ih
      refine ⟨min d (a k), lt_min hd (ha k), (min_le_left _ _).trans hdc, fun n hn ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hn with hn | rfl
      · exact (min_le_left _ _).trans (hdn n hn)
      · exact min_le_right _ _
  obtain ⟨d, hd, hdc, hdn⟩ := key N
  refine ⟨d, hd, fun n ↦ ?_⟩
  rcases lt_or_ge n N with hn | hn
  · exact hdn n hn
  · exact hdc.trans (hN n hn)

/-- A union of closed discs whose right ends tend to the imaginary axis is relatively closed in the
right half-plane. -/
private lemma isRelClosed_iUnion_closedBall {c : ℕ → ℂ} {r : ℕ → ℝ}
    (hpos : ∀ n, 0 < (c n).re - r n)
    (hlim : Tendsto (fun n ↦ (c n).re + r n) atTop (𝓝 0)) :
    IsRelClosed (⋃ n, closedBall (c n) (r n)) {z : ℂ | 0 < z.re} := by
  refine ⟨closure (⋃ n, closedBall (c n) (r n)), isClosed_closure,
    Subset.antisymm (subset_inter (iUnion_subset fun n z hz ↦ ?_) subset_closure) ?_⟩
  · have := abs_le.1 (abs_re_sub_le (mem_closedBall_iff_norm.1 hz))
    change 0 < z.re
    linarith [this.1, hpos n]
  rintro z ⟨hz : 0 < z.re, hzc⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually_lt_const (half_pos hz))
  have hclosed : IsClosed (⋃ n ∈ Iio N, closedBall (c n) (r n)) :=
    (finite_Iio N).isClosed_biUnion fun n _ ↦ isClosed_closedBall
  have hsub : {w : ℂ | z.re / 2 < w.re} ∩ (⋃ n, closedBall (c n) (r n)) ⊆
      ⋃ n ∈ Iio N, closedBall (c n) (r n) := by
    rintro w ⟨hw : z.re / 2 < w.re, hwS⟩
    obtain ⟨n, hn⟩ := mem_iUnion.1 hwS
    refine mem_biUnion (show n < N from lt_of_not_ge fun hNn ↦ ?_) hn
    have := abs_le.1 (abs_re_sub_le (mem_closedBall_iff_norm.1 hn))
    linarith [this.2, hN n hNn]
  have hmem := (isOpen_lt continuous_const continuous_re).inter_closure
    ⟨show z.re / 2 < z.re by linarith, hzc⟩
  obtain ⟨n, -, hn⟩ := mem_iUnion₂.1 (closure_minimal hsub hclosed hmem)
  exact mem_iUnion.2 ⟨n, hn⟩

/-- `ξ_n + r_n → 0`. -/
lemma DiscData.tendsto_add_r (h : DiscData g b ξ r) :
    Tendsto (fun n ↦ ξ n + r n) atTop (𝓝 0) := by
  simpa using h.tendsto_zero.add h.summable_r.tendsto_atTop_zero

/-- `S₊` is relatively closed in the right half-plane. -/
theorem DiscData.isRelClosed_discsAbove (h : DiscData g b ξ r) :
    IsRelClosed (discsAbove g ξ r) {z : ℂ | 0 < z.re} := by
  refine isRelClosed_iUnion_closedBall (fun n ↦ ?_) ?_
  · rw [graphPt_re]
    linarith [h.r_lt_half n, h.ξ_pos n]
  · simpa only [graphPt_re] using h.tendsto_add_r

/-- `S₋` is relatively closed in the right half-plane. -/
theorem DiscData.isRelClosed_discsBelow (h : DiscData g b ξ r) :
    IsRelClosed (discsBelow g ξ r) {z : ℂ | 0 < z.re} := by
  refine isRelClosed_iUnion_closedBall (fun n ↦ ?_) ?_
  · rw [conj_re, graphPt_re]
    linarith [h.r_lt_half n, h.ξ_pos n]
  · simpa only [conj_re, graphPt_re] using h.tendsto_add_r

/-- The hyperbolic distance of `ζ_n` and its reflection in the right half-plane is comparable with
`g(ξ_n) / ξ_n`: the pseudo-hyperbolic distance of `ξ + iη` and `ξ - iη` is `η / √(ξ² + η²)`. -/
theorem pseudoHyperbolic_conj {x y : ℝ} (hy : 0 ≤ y) :
    ‖((x : ℂ) + y * I) - conj ((x : ℂ) + y * I)‖ / ‖((x : ℂ) + y * I) + ((x : ℂ) + y * I)‖ =
      y / Real.sqrt (x ^ 2 + y ^ 2) := by
  have h1 : ((x : ℂ) + y * I) - conj ((x : ℂ) + y * I) = ((2 * y : ℝ) : ℂ) * I := by
    simp only [map_add, map_mul, conj_ofReal, conj_I, ofReal_mul, ofReal_ofNat]
    ring
  have h2 : ((x : ℂ) + y * I) + ((x : ℂ) + y * I) = ((2 : ℝ) : ℂ) * ((x : ℂ) + y * I) := by
    push_cast; ring
  rw [h1, h2, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real,
    Complex.norm_add_mul_I, mul_one, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by norm_num), mul_div_mul_left _ _ (by norm_num)]

/-- **The note after Theorem 8.** The pseudo-hyperbolic distance `|z - w| / |z + w̄|` in the right
half-plane of the points of `B_n` and of its reflection is comparable with `g(ξ_n) / ξ_n`. -/
theorem DiscData.exists_pseudoHyperbolic_bounds (h : DiscData g b ξ r) :
    ∃ c C : ℝ, 0 < c ∧ ∀ n, ∀ z ∈ closedBall (graphPt g (ξ n)) (r n),
      ∀ w ∈ closedBall (conj (graphPt g (ξ n))) (r n),
      c * (g (ξ n) / ξ n) ≤ ‖z - w‖ / ‖z + conj w‖ ∧
        ‖z - w‖ / ‖z + conj w‖ ≤ C * (g (ξ n) / ξ n) := by
  have hq : Tendsto (fun n ↦ 1 - r n / g (ξ n)) atTop (𝓝 1) := by
    simpa using h.summable.tendsto_atTop_zero.const_sub 1
  obtain ⟨c₀, hc₀, hle⟩ := exists_pos_forall_le (a := fun n ↦ 1 - r n / g (ξ n))
    (fun n ↦ sub_pos.2 ((div_lt_one (h.gξ_pos n)).2 (h.r_lt n))) one_half_pos
    (hq.eventually_const_le (by norm_num))
  refine ⟨c₀ / 3, 4, by positivity, fun n z hz w hw ↦ ?_⟩
  have hg := h.gξ_pos n
  have hgξ := h.gξ_le n
  have hξ := h.ξ_pos n
  have hr := h.r_lt n
  have hr2 := h.r_lt_half n
  have hgr : c₀ * g (ξ n) ≤ g (ξ n) - r n := by
    have := mul_le_mul_of_nonneg_right (hle n) hg.le
    rwa [sub_mul, one_mul, div_mul_cancel₀ _ hg.ne'] at this
  set ζ := graphPt g (ξ n) with hζ
  have hz' : ‖z - ζ‖ ≤ r n := mem_closedBall_iff_norm.1 hz
  have hw' : ‖conj w - ζ‖ ≤ r n := by
    rw [show conj w - ζ = conj (w - conj ζ) by simp, norm_conj]
    exact mem_closedBall_iff_norm.1 hw
  have hzre := abs_le.1 (abs_re_sub_le hz')
  have hwre := abs_le.1 (abs_re_sub_le hw')
  have hzim := abs_le.1 (abs_im_sub_le hz')
  have hwim := abs_le.1 (abs_im_sub_le hw')
  simp only [hζ, graphPt_re, graphPt_im, conj_im] at hzre hwre hzim hwim
  have hnum_le : ‖z - w‖ ≤ 4 * g (ξ n) := by
    have h2 : ‖ζ - conj ζ‖ = 2 * g (ξ n) := by
      rw [sub_conj, norm_mul, norm_I, mul_one, Complex.norm_real, hζ, graphPt_im,
        Real.norm_of_nonneg (by positivity)]
    have : z - w = (z - ζ) + (ζ - conj ζ) - conj (conj w - ζ) := by
      simp only [map_sub, conj_conj]
      ring
    rw [this]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_conj]
    linarith [norm_add_le (z - ζ) (ζ - conj ζ)]
  have hnum_ge : 2 * (c₀ * g (ξ n)) ≤ ‖z - w‖ := by
    refine le_trans ?_ (abs_im_le_norm _)
    rw [sub_im]
    exact le_trans (by linarith) (le_abs_self _)
  have hden_ge : ξ n ≤ ‖z + conj w‖ := by
    refine le_trans ?_ (re_le_norm _)
    rw [add_re]
    linarith
  have hden_le : ‖z + conj w‖ ≤ 5 * ξ n := by
    have hζn : ‖ζ‖ ≤ 2 * ξ n := by
      refine (norm_le_abs_re_add_abs_im ζ).trans ?_
      rw [hζ, graphPt_re, graphPt_im, abs_of_pos hξ, abs_of_pos hg]
      linarith
    have hz2 : ‖z‖ ≤ 2 * ξ n + r n := by
      have := norm_le_norm_add_norm_sub' z ζ
      linarith
    have hw2 : ‖conj w‖ ≤ 2 * ξ n + r n := by
      have := norm_le_norm_add_norm_sub' (conj w) ζ
      linarith
    linarith [norm_add_le z (conj w)]
  have hden : 0 < ‖z + conj w‖ := hξ.trans_le hden_ge
  constructor
  · rw [le_div_iff₀ hden]
    refine le_trans ?_ hnum_ge
    refine (mul_le_mul_of_nonneg_left hden_le (by positivity)).trans ?_
    have : c₀ / 3 * (g (ξ n) / ξ n) * (5 * ξ n) = 5 / 3 * (c₀ * g (ξ n)) := by field_simp
    rw [this]
    linarith [mul_pos hc₀ hg]
  · rw [div_le_iff₀ hden]
    refine hnum_le.trans (le_trans (le_of_eq ?_)
      (mul_le_mul_of_nonneg_left hden_ge (by positivity)))
    field_simp

end SepSing
