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
import TauCeti.Topology.JordanCurve.Basic

/-!
# Tangent graphs that do not form a bs-pair (Theorems 5 and 6)

The graphs over `(0, b]` of two functions `φ₁ < φ₂` of class `C^{1+ε}` with `φ_j(0) = φ_j'(0) = 0`.
The cells are the truncated sectors `A_k ∩ {Re ζ < 3x}` for Theorem 5 and squares with centre `x +
iφ₁(x)` and side `2φ₁(x)` for Theorem 6.

## Main results

* `SepSing.exists_sector_cell`, `SepSing.exists_square_cell`: the two families of cells are
  uniformly rotund.
* `SepSing.isRelClosed_graph`: the graphs are relatively closed in `O` if `0 ∉ O`.
* `SepSing.theorem5`, `SepSing.theorem6`: Theorems 5 and 6.
-/

public section

open Complex Set MeasureTheory Metric Filter Topology
open scoped ENNReal Real

namespace SepSing

variable {O : Set ℂ} {φ₁ φ₂ : ℝ → ℝ} {b k R : ℝ}

/-- A bounded open convex set whose boundary has length at most `ℓ` and stays at a distance `d` of
the point `A` of the set is a cell of rotundity at least `2πd / ℓ`. -/
private theorem exists_cell_of_convex {U : Set ℂ} (hU : IsOpen U) (hc : Convex ℝ U)
    (hb : Bornology.IsBounded U) {A : ℂ} (hA : A ∈ U) {ℓ d : ℝ} (hℓ : 0 ≤ ℓ)
    (hlen : μH[1] (frontier U) ≤ ENNReal.ofReal ℓ) (hdist : ∀ z ∈ frontier U, d ≤ dist A z) :
    ∃ g : Cell, g.domain = U ∧ g.center = A ∧ 2 * π * d / ℓ ≤ g.rotundity := by
  have hJ : TauCeti.IsJordanCurve (frontier U) :=
    TauCeti.isJordanCurve_frontier_of_convex hc (by rw [hU.interior_eq]; exact ⟨A, hA⟩) hb
  rw [TauCeti.isJordanCurve_iff] at hJ
  have hne : (frontier U).Nonempty := by
    obtain ⟨e⟩ := hJ
    exact ⟨_, (e.symm 1).property⟩
  let g : Cell :=
    { domain := U
      center := A
      isJordanDomain := ⟨hU, hc.isConnected ⟨A, hA⟩, hb, hJ⟩
      length_ne_top := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlen
      center_mem := hA }
  refine ⟨g, rfl, rfl, ?_⟩
  have h1 : g.length ≤ ℓ := ENNReal.toReal_le_of_le_ofReal hℓ hlen
  have h2 : d ≤ infDist A (frontier U) := (le_infDist hne).2 hdist
  exact div_le_div₀ (mul_nonneg Real.two_pi_pos.le infDist_nonneg)
    (mul_le_mul_of_nonneg_left h2 Real.two_pi_pos.le) g.length_pos h1

/-- The triangle `A_k ∩ {Re ζ < 3x}` is open. -/
private theorem isOpen_triangle (k x : ℝ) : IsOpen (sector k ∩ {z | z.re < 3 * x}) :=
  ((isOpen_lt continuous_const continuous_re).inter
    (isOpen_lt continuous_im.abs (continuous_const.mul continuous_re))).inter
    (isOpen_lt continuous_re continuous_const)

/-- The frontier of the triangle `A_k ∩ {Re ζ < 3x}` lies on its three sides. -/
private theorem frontier_triangle_subset {x : ℝ} (hk : 0 < k) (hx : 0 < x) :
    frontier (sector k ∩ {z | z.re < 3 * x}) ⊆
      segment ℝ 0 ⟨3 * x, k * (3 * x)⟩ ∪ segment ℝ 0 ⟨3 * x, -(k * (3 * x))⟩ ∪
        segment ℝ ⟨3 * x, -(k * (3 * x))⟩ ⟨3 * x, k * (3 * x)⟩ := by
  intro z hz
  have hcl : closure (sector k ∩ {z | z.re < 3 * x}) ⊆
      {z | |z.im| ≤ k * z.re ∧ z.re ≤ 3 * x} := by
    have h1 : IsClosed {w : ℂ | |w.im| ≤ k * w.re} :=
      isClosed_le continuous_im.abs (continuous_const.mul continuous_re)
    have h2 : IsClosed {w : ℂ | w.re ≤ 3 * x} := isClosed_le continuous_re continuous_const
    exact closure_minimal (fun w hw ↦ ⟨hw.1.2.le, le_of_lt hw.2⟩) (h1.inter h2)
  obtain ⟨⟨h1, h2⟩, h3⟩ := And.intro (hcl hz.1) ((isOpen_triangle k x).interior_eq ▸ hz.2)
  have hre : 0 ≤ z.re := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans h1) hk
  have hside : ∀ s : ℝ, z.im = s * z.re → z ∈ segment ℝ 0 ⟨3 * x, s * (3 * x)⟩ := by
    intro s hs
    refine ⟨1 - z.re / (3 * x), z.re / (3 * x), ?_, by positivity, by ring, ?_⟩
    · rw [sub_nonneg, div_le_one (by positivity)]; exact h2
    · apply Complex.ext
      · simp only [smul_re, smul_zero, zero_add, smul_eq_mul]; field_simp
      · simp only [smul_im, smul_zero, zero_add, smul_eq_mul, hs]; field_simp
  rcases h2.eq_or_lt with h | h
  · refine Or.inr ?_
    have hkx : 0 < k * (3 * x) := by positivity
    rw [h, abs_le] at h1
    set u := (z.im + k * (3 * x)) / (2 * (k * (3 * x))) with hu
    refine ⟨1 - u, u, ?_, ?_, by ring, ?_⟩
    · rw [sub_nonneg, hu, div_le_one (by positivity)]; linarith [h1.2]
    · exact div_nonneg (by linarith [h1.1]) (by positivity)
    · apply Complex.ext
      · simp only [add_re, smul_re, smul_eq_mul, h]; ring
      · simp only [add_im, smul_im, smul_eq_mul, hu]; field_simp; ring
  · have h4 : ¬ |z.im| < k * z.re := by
      intro h4
      have : 0 < z.re := pos_of_mul_pos_right ((abs_nonneg _).trans_lt h4) hk.le
      exact h3 ⟨⟨this, h4⟩, h⟩
    have : |z.im| = k * z.re := le_antisymm h1 (not_lt.1 h4)
    refine Or.inl ?_
    rcases abs_cases z.im with ⟨h6, -⟩ | ⟨h6, -⟩
    · exact Or.inl (hside k (by linarith))
    · have := hside (-k) (by linarith)
      rw [neg_mul] at this
      exact Or.inr this

/-- The length of the boundary of the triangle `A_k ∩ {Re ζ < 3x}`. -/
private theorem hausdorffMeasure_frontier_triangle_le {x : ℝ} (hk : 0 < k) (hx : 0 < x) :
    μH[1] (frontier (sector k ∩ {z | z.re < 3 * x})) ≤
      ENNReal.ofReal (6 * x * (√(1 + k ^ 2) + k)) := by
  have hside : ∀ s : ℝ, s ^ 2 = k ^ 2 →
      edist (0 : ℂ) ⟨3 * x, s * (3 * x)⟩ = ENNReal.ofReal (3 * x * √(1 + k ^ 2)) := by
    intro s hs
    have : normSq ⟨3 * x, s * (3 * x)⟩ = (3 * x) ^ 2 * (1 + k ^ 2) := by
      rw [normSq_mk, ← hs]; ring
    rw [edist_dist, dist_zero_left, norm_def, this, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (by positivity)]
  have hbase : edist (⟨3 * x, -(k * (3 * x))⟩ : ℂ) ⟨3 * x, k * (3 * x)⟩ =
      ENNReal.ofReal (6 * x * k) := by
    rw [edist_dist, Complex.dist_of_re_eq (by rfl), Real.dist_eq]
    have : -(k * (3 * x)) - k * (3 * x) = -(6 * x * k) := by ring
    simp only [this, abs_neg]
    rw [abs_of_pos (by positivity)]
  refine (measure_mono (frontier_triangle_subset hk hx)).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add_left (measure_union_le _ _) _).trans_eq ?_
  have h1 := hside k rfl
  have h2 := hside (-k) (by ring)
  rw [neg_mul] at h2
  rw [hausdorffMeasure_segment, hausdorffMeasure_segment, hausdorffMeasure_segment, h1, h2, hbase,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

/-- The distance of the centre to the boundary of the triangle `A_k ∩ {Re ζ < 3x}`. -/
private theorem le_dist_frontier_triangle {x : ℝ} {A z : ℂ} (hk : 0 < k) (hx : 0 < x)
    (hre : A.re = x) (him : |A.im| ≤ k * x / 2)
    (hz : z ∈ frontier (sector k ∩ {z | z.re < 3 * x})) :
    min 2 (k / (2 * √(1 + k ^ 2))) * x ≤ dist A z := by
  have : 0 < √(1 + k ^ 2) := by positivity
  have hside : ∀ s : ℝ, s ^ 2 = k ^ 2 → ∀ w : ℂ, w.im = s * w.re → k * x / 2 ≤ |s * x - A.im| →
      k / (2 * √(1 + k ^ 2)) * x ≤ dist A w := by
    intro s hs2 w hw h
    have h1 : |s * (A - w).re - (A - w).im| ≤ √(1 + k ^ 2) * ‖A - w‖ := by
      rw [norm_def, ← Real.sqrt_mul (by positivity)]
      refine Real.abs_le_sqrt ?_
      rw [normSq_apply, ← hs2]
      nlinarith [sq_nonneg ((A - w).re + s * (A - w).im)]
    have h2 : s * (A - w).re - (A - w).im = s * x - A.im := by
      rw [sub_re, sub_im, hw, hre]; ring
    rw [h2] at h1
    rw [dist_eq_norm, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  have hA := abs_le.1 him
  rcases frontier_triangle_subset hk hx hz with (hz | hz) | hz
  · refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hx.le).trans (hside k rfl z ?_ ?_)
    · obtain ⟨a, c, -, -, -, rfl⟩ := hz
      simp; ring
    · exact le_trans (by linarith [hA.2]) (le_abs_self _)
  · refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hx.le).trans
      (hside (-k) (by ring) z ?_ ?_)
    · obtain ⟨a, c, -, -, -, rfl⟩ := hz
      simp; ring
    · exact le_trans (by linarith [hA.1]) (neg_le_abs _)
  · refine (mul_le_mul_of_nonneg_right (min_le_left _ _) hx.le).trans ?_
    have h1 : z.re = 3 * x := by
      obtain ⟨a, c, -, -, hac, rfl⟩ := hz
      simp [← add_mul, hac]
    rw [dist_comm, dist_eq_norm]
    refine le_trans (le_of_eq ?_) (re_le_norm _)
    rw [sub_re, h1, hre]; ring

/-- The cells of Theorem 5: the triangles `A_k ∩ {Re ζ < 3x}` with centres `A` such that `Re A = x`
and `|Im A| ≤ kx/2` are uniformly rotund. -/
theorem exists_sector_cell (hk : 0 < k) :
    ∃ c : ℝ, 0 < c ∧ ∀ (x : ℝ) (A : ℂ), 0 < x → A.re = x → |A.im| ≤ k * x / 2 →
      ∃ g : Cell, g.domain = sector k ∩ {z | z.re < 3 * x} ∧ g.center = A ∧ c ≤ g.rotundity := by
  have : 0 < √(1 + k ^ 2) := by positivity
  set m := min 2 (k / (2 * √(1 + k ^ 2)))
  have hm0 : 0 < m := lt_min two_pos (by positivity)
  refine ⟨2 * π * m / (6 * (√(1 + k ^ 2) + k)), by positivity, fun x A hx hre him ↦ ?_⟩
  set U : Set ℂ := sector k ∩ {z | z.re < 3 * x} with hU
  have hopen : IsOpen U := isOpen_triangle k x
  have hconv : Convex ℝ U := by
    have h : U = {z : ℂ | 0 < reLm z} ∩ {z | (imLm - k • reLm) z < 0} ∩
        {z | (-imLm - k • reLm) z < 0} ∩ {z | reLm z < 3 * x} := by
      ext z
      simp [hU, sector, abs_lt, sub_neg, and_assoc, neg_lt]
      tauto
    rw [h]
    exact (((convex_halfSpace_gt reLm.isLinear _).inter
      (convex_halfSpace_lt (LinearMap.isLinear _) _)).inter
      (convex_halfSpace_lt (LinearMap.isLinear _) _)).inter (convex_halfSpace_lt reLm.isLinear _)
  have hbdd : Bornology.IsBounded U := by
    refine (isBounded_closedBall (x := (0 : ℂ)) (r := 3 * x + k * (3 * x))).subset fun z hz ↦ ?_
    rw [mem_closedBall_zero_iff]
    have h1 : |z.re| ≤ 3 * x := by rw [abs_of_pos hz.1.1]; exact le_of_lt hz.2
    have h2 : |z.im| ≤ k * (3 * x) := hz.1.2.le.trans (mul_le_mul_of_nonneg_left (le_of_lt hz.2)
      hk.le)
    exact (norm_le_abs_re_add_abs_im z).trans (add_le_add h1 h2)
  have hA : A ∈ U := by
    have h1 : |A.im| < k * x := him.trans_lt (half_lt_self (by positivity))
    refine ⟨⟨hre ▸ hx, hre ▸ h1⟩, ?_⟩
    change A.re < 3 * x
    linarith
  obtain ⟨g, hg1, hg2, hg3⟩ := exists_cell_of_convex hopen hconv hbdd hA
    (ℓ := 6 * x * (√(1 + k ^ 2) + k)) (d := m * x) (by positivity)
    (hausdorffMeasure_frontier_triangle_le hk hx)
    (fun z hz ↦ le_dist_frontier_triangle hk hx hre him hz)
  refine ⟨g, hg1, hg2, le_of_eq_of_le ?_ hg3⟩
  field_simp

/-- The boundary of the open square with centre `A` and side `2r`. -/
private theorem frontier_square {A : ℂ} {r : ℝ} (hr : 0 < r) :
    frontier (Ioo (A.re - r) (A.re + r) ×ℂ Ioo (A.im - r) (A.im + r)) =
      Icc (A.re - r) (A.re + r) ×ℂ {A.im - r, A.im + r} ∪
        {A.re - r, A.re + r} ×ℂ Icc (A.im - r) (A.im + r) := by
  have h1 : A.re - r < A.re + r := by linarith
  have h2 : A.im - r < A.im + r := by linarith
  rw [Complex.frontier_reProdIm, closure_Ioo h1.ne, closure_Ioo h2.ne, frontier_Ioo h1,
    frontier_Ioo h2]

/-- The length of the boundary of the square. -/
private theorem hausdorffMeasure_frontier_square_le {A : ℂ} {r : ℝ} (hr : 0 < r) :
    μH[1] (frontier (Ioo (A.re - r) (A.re + r) ×ℂ Ioo (A.im - r) (A.im + r))) ≤
      ENNReal.ofReal (8 * r) := by
  have hsub : frontier (Ioo (A.re - r) (A.re + r) ×ℂ Ioo (A.im - r) (A.im + r)) ⊆
      segment ℝ (⟨A.re - r, A.im - r⟩ : ℂ) ⟨A.re + r, A.im - r⟩ ∪
        segment ℝ (⟨A.re - r, A.im + r⟩ : ℂ) ⟨A.re + r, A.im + r⟩ ∪
        segment ℝ (⟨A.re - r, A.im - r⟩ : ℂ) ⟨A.re - r, A.im + r⟩ ∪
        segment ℝ (⟨A.re + r, A.im - r⟩ : ℂ) ⟨A.re + r, A.im + r⟩ := by
    have hhor : ∀ z : ℂ, z.re ∈ Icc (A.re - r) (A.re + r) →
        z ∈ segment ℝ (⟨A.re - r, z.im⟩ : ℂ) ⟨A.re + r, z.im⟩ := by
      intro z hz
      have h : z.re ∈ segment ℝ (A.re - r) (A.re + r) := by
        rwa [segment_eq_Icc (by linarith)]
      obtain ⟨a, c, ha, hc, hac, h⟩ := h
      refine ⟨a, c, ha, hc, hac, Complex.ext ?_ ?_⟩
      · simpa using h
      · simp [← add_mul, hac]
    have hver : ∀ z : ℂ, z.im ∈ Icc (A.im - r) (A.im + r) →
        z ∈ segment ℝ (⟨z.re, A.im - r⟩ : ℂ) ⟨z.re, A.im + r⟩ := by
      intro z hz
      have h : z.im ∈ segment ℝ (A.im - r) (A.im + r) := by
        rwa [segment_eq_Icc (by linarith)]
      obtain ⟨a, c, ha, hc, hac, h⟩ := h
      refine ⟨a, c, ha, hc, hac, Complex.ext ?_ ?_⟩
      · simp [← add_mul, hac]
      · simpa using h
    rw [frontier_square hr]
    rintro z (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · have h := hhor z h1
      rcases h2 with h2 | h2
      · exact Or.inl (Or.inl (Or.inl (h2 ▸ h)))
      · exact Or.inl (Or.inl (Or.inr (mem_singleton_iff.1 h2 ▸ h)))
    · have h := hver z h2
      rcases h1 with h1 | h1
      · exact Or.inl (Or.inr (h1 ▸ h))
      · exact Or.inr (mem_singleton_iff.1 h1 ▸ h)
  have hh : ∀ y : ℝ, edist (⟨A.re - r, y⟩ : ℂ) ⟨A.re + r, y⟩ = ENNReal.ofReal (2 * r) := by
    intro y
    rw [edist_dist, Complex.dist_of_im_eq (by rfl), Real.dist_eq]
    congr 1
    rw [abs_sub_comm, abs_of_nonneg (by simp; linarith)]
    ring
  have hv : ∀ y : ℝ, edist (⟨y, A.im - r⟩ : ℂ) ⟨y, A.im + r⟩ = ENNReal.ofReal (2 * r) := by
    intro y
    rw [edist_dist, Complex.dist_of_re_eq (by rfl), Real.dist_eq]
    congr 1
    rw [abs_sub_comm, abs_of_nonneg (by simp; linarith)]
    ring
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add_left ((measure_union_le _ _).trans
    (add_le_add_left (measure_union_le _ _) _)) _).trans_eq ?_
  rw [hausdorffMeasure_segment, hausdorffMeasure_segment, hausdorffMeasure_segment,
    hausdorffMeasure_segment, hh, hh, hv, hv,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

/-- The distance of the centre to the boundary of the square. -/
private theorem le_dist_frontier_square {A z : ℂ} {r : ℝ} (hr : 0 < r)
    (hz : z ∈ frontier (Ioo (A.re - r) (A.re + r) ×ℂ Ioo (A.im - r) (A.im + r))) :
    r ≤ dist A z := by
  rw [frontier_square hr] at hz
  rw [dist_comm, dist_eq_norm]
  rcases hz with ⟨-, h⟩ | ⟨h, -⟩
  · refine le_trans ?_ (abs_im_le_norm _)
    rcases h with h | h
    · rw [sub_im, h, sub_sub_cancel_left, abs_neg, abs_of_pos hr]
    · rw [sub_im, mem_singleton_iff.1 h, add_sub_cancel_left, abs_of_pos hr]
  · refine le_trans ?_ (abs_re_le_norm _)
    rcases h with h | h
    · rw [sub_re, h, sub_sub_cancel_left, abs_neg, abs_of_pos hr]
    · rw [sub_re, mem_singleton_iff.1 h, add_sub_cancel_left, abs_of_pos hr]

/-- The cells of Theorem 6: the open squares are uniformly rotund. -/
theorem exists_square_cell :
    ∃ c : ℝ, 0 < c ∧ ∀ (A : ℂ) (r : ℝ), 0 < r →
      ∃ g : Cell, g.domain = Ioo (A.re - r) (A.re + r) ×ℂ Ioo (A.im - r) (A.im + r) ∧
        g.center = A ∧ c ≤ g.rotundity := by
  refine ⟨π / 4, by positivity, fun A r hr ↦ ?_⟩
  set U : Set ℂ := Ioo (A.re - r) (A.re + r) ×ℂ Ioo (A.im - r) (A.im + r)
  have hopen : IsOpen U := isOpen_Ioo.reProdIm isOpen_Ioo
  have hconv : Convex ℝ U :=
    ((convex_Ioo _ _).linear_preimage reLm).inter ((convex_Ioo _ _).linear_preimage imLm)
  have hbdd : Bornology.IsBounded U := (isBounded_Ioo _ _).reProdIm (isBounded_Ioo _ _)
  have hA : A ∈ U := ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  obtain ⟨g, hg1, hg2, hg3⟩ := exists_cell_of_convex hopen hconv hbdd hA (by positivity)
    (hausdorffMeasure_frontier_square_le hr) (fun z hz ↦ le_dist_frontier_square hr hz)
  refine ⟨g, hg1, hg2, le_of_eq_of_le ?_ hg3⟩
  field_simp
  ring

/-- The graph over `(0, b]` is relatively closed in every open set that contains it but not the
origin. -/
theorem isRelClosed_graph {φ : ℝ → ℝ} (hφ : IsFlatAtZero φ b) (h0 : (0 : ℂ) ∉ O)
    (h : graphPt φ '' Ioc 0 b ⊆ O) : IsRelClosed (graphPt φ '' Ioc 0 b) O := by
  have hc : ContinuousOn (graphPt φ) (Icc 0 b) :=
    continuous_ofReal.continuousOn.add
      ((continuous_ofReal.comp_continuousOn hφ.contDiffOn.continuousOn).mul continuousOn_const)
  refine ⟨graphPt φ '' Icc 0 b, (isCompact_Icc.image_of_continuousOn hc).isClosed,
    Subset.antisymm (subset_inter h (image_mono Ioc_subset_Icc_self)) ?_⟩
  rintro z ⟨hzO, t, ht, rfl⟩
  refine ⟨t, ⟨ht.1.lt_of_ne fun h ↦ h0 ?_, ht.2⟩, rfl⟩
  subst h
  simpa [graphPt, hφ.map_zero] using hzO

/-- Common extensions of two functions of class `C^{1+ε}` to the line. -/
private theorem exists_common_extension (hb : 0 < b) (hφ₁ : IsHolderFlatAtZero φ₁ b)
    (hφ₂ : IsHolderFlatAtZero φ₂ b) :
    ∃ (ψ₁ ψ₂ : ℝ → ℝ) (b' ε H : ℝ), 0 < b' ∧ b' ≤ b ∧ 0 < ε ∧ IsHolderC1 ψ₁ ε H ∧
      IsHolderC1 ψ₂ ε H ∧ deriv ψ₁ 0 = 0 ∧ deriv ψ₂ 0 = 0 ∧ EqOn ψ₁ φ₁ (Icc 0 b') ∧
      EqOn ψ₂ φ₂ (Icc 0 b') := by
  obtain ⟨ψ₁, b₁, ε₁, H₁, hb₁, hb₁', hε₁, h₁, hd₁, he₁⟩ := exists_isHolderC1_eqOn hb hφ₁
  obtain ⟨ψ₂, b₂, ε₂, H₂, hb₂, -, hε₂, h₂, hd₂, he₂⟩ := exists_isHolderC1_eqOn hb hφ₂
  have hmono : ∀ {ψ : ℝ → ℝ} {ε H H' : ℝ}, IsHolderC1 ψ ε H → H ≤ H' → IsHolderC1 ψ ε H' :=
    fun h hH ↦ ⟨h.contDiff, fun s t ↦ (h.holder s t).trans
      (mul_le_mul_of_nonneg_right hH (Real.rpow_nonneg (abs_nonneg _) _)), h.abs_deriv_le⟩
  have hε : 0 < min ε₁ ε₂ := lt_min hε₁ hε₂
  exact ⟨ψ₁, ψ₂, min b₁ b₂, min ε₁ ε₂, max (max H₁ 1) (max H₂ 1), lt_min hb₁ hb₂,
    (min_le_left _ _).trans hb₁', hε,
    hmono (h₁.mono hε (min_le_left _ _)) (le_max_left _ _),
    hmono (h₂.mono hε (min_le_right _ _)) (le_max_right _ _), hd₁, hd₂,
    he₁.mono (Icc_subset_Icc_right (min_le_left _ _)),
    he₂.mono (Icc_subset_Icc_right (min_le_right _ _))⟩

/-- A function of class `C¹` with `ψ(0) = ψ'(0) = 0` is `o(t)`. -/
private theorem exists_abs_le_mul {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (h0 : ψ 0 = 0)
    (hd : deriv ψ 0 = 0) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ (∀ t ∈ Icc 0 δ, |deriv ψ t| ≤ η) ∧ ∀ t ∈ Icc 0 δ, |ψ t| ≤ η * t := by
  have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), |deriv ψ t| < η := by
    have := ((hψ.continuous_deriv le_rfl).abs.tendsto 0)
    rw [hd, abs_zero] at this
    exact this.eventually_lt_const hη
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 h1
  have h2 : ∀ t ∈ Icc 0 (δ / 2), |deriv ψ t| ≤ η := fun t ht ↦ by
    refine (h ?_).le
    rw [Real.dist_0_eq_abs, abs_of_nonneg ht.1]
    linarith [ht.2]
  refine ⟨δ / 2, half_pos hδ, h2, fun t ht ↦ ?_⟩
  have := (convex_Icc (0 : ℝ) (δ / 2)).norm_image_sub_le_of_norm_deriv_le
    (fun s _ ↦ (hψ.differentiable one_ne_zero).differentiableAt) h2
    (left_mem_Icc.2 (half_pos hδ).le) ht
  simpa [h0, Real.norm_eq_abs, abs_of_nonneg ht.1] using this

/-- The data of one quintuple of the scheme of Section 2.3.2 for two graphs: arcs over `[x, X]`,
the height `h` of the trapezoid and the cell. -/
private structure ArcCell (O S₁ S₂ : Set ℂ) (ψ₁ ψ₂ : ℝ → ℝ) (L c : ℝ) where
  /-- The left end of the arcs. -/
  x : ℝ
  /-- The right end of the arcs. -/
  X : ℝ
  /-- The height of the trapezoid. -/
  h : ℝ
  /-- The cell. -/
  g : Cell
  pos : 0 < h
  two_mul_lt : 2 * h < X - x
  length_le : X - x ≤ L
  close : ∀ t ∈ Icc x X, ψ₁ t ≠ ψ₂ t ∧ |ψ₂ t - ψ₁ t| ≤ h
  subset₁ : graphArc ψ₁ x X ⊆ S₁
  subset₂ : graphArc ψ₂ x X ⊆ S₂
  center_eq : g.center = graphPt ψ₁ x
  domain_subset : g.domain ⊆ O
  arc_subset : graphArc ψ₁ x X ⊆ g.domain
  rotundity_ge : c ≤ g.rotundity

/-- The common end of the proofs of Theorems 5 and 6: the scheme of Section 2.3.2 for the Cauchy
integrals over arcs `[x, X]` of the two graphs, with `h / (X - x)` arbitrarily small. -/
private theorem not_isBSPair_of_arcs {S₁ S₂ : Set ℂ} {ψ₁ ψ₂ : ℝ → ℝ} {ε H L c : ℝ}
    (hO : IsOpen O) (h₁ : IsRelClosed S₁ O) (h₂ : IsRelClosed S₂ O) (hd : Disjoint S₁ S₂)
    (hε : 0 < ε) (hψ₁ : IsHolderC1 ψ₁ ε H) (hψ₂ : IsHolderC1 ψ₂ ε H) (hc : 0 < c)
    (hfam : ∀ η : ℝ, 0 < η → ∃ x X h : ℝ, 0 < h ∧ 2 * h < X - x ∧ X - x ≤ L ∧
      h ≤ η * (X - x) ∧ (∀ t ∈ Icc x X, ψ₁ t ≠ ψ₂ t ∧ |ψ₂ t - ψ₁ t| ≤ h) ∧
      graphArc ψ₁ x X ⊆ S₁ ∧ graphArc ψ₂ x X ⊆ S₂ ∧ ∃ g : Cell, g.center = graphPt ψ₁ x ∧
        g.domain ⊆ O ∧ graphArc ψ₁ x X ⊆ g.domain ∧ c ≤ g.rotundity) :
    ¬ IsBSPair O S₁ S₂ := by
  have hxX : ∀ p : ArcCell O S₁ S₂ ψ₁ ψ₂ L c, p.x < p.X := fun p ↦ by
    linarith [p.pos, p.two_mul_lt]
  have hC1 := hψ₁.contDiff
  have hC2 := hψ₂.contDiff
  obtain ⟨C, hC⟩ := exists_norm_graphCauchy_sub_le (H := H) hε L
  refine scheme_2_3_2 (E := ArcCell O S₁ S₂ ψ₁ ψ₂ L c) (g := fun p ↦ p.g)
    (K₁ := fun p ↦ graphArc ψ₁ p.x p.X) (K₂ := fun p ↦ graphArc ψ₂ p.x p.X)
    (φ₁ := fun p ↦ graphCauchy ψ₁ p.x p.X p.h) (φ₂ := fun p z ↦ -graphCauchy ψ₂ p.x p.X p.h z)
    (fun p ↦ isCompact_graphArc hC1.continuous _ _)
    (fun p ↦ isCompact_graphArc hC2.continuous _ _)
    (fun p ↦ differentiableOn_graphCauchy hC1 (hxX p))
    (fun p ↦ (differentiableOn_graphCauchy hC2 (hxX p)).neg)
    (fun p ↦ tendsto_graphCauchy_cocompact hC1 (hxX p))
    (fun p ↦ by simpa using (tendsto_graphCauchy_cocompact hC2 (hxX p)).neg)
    ⟨C, fun p z hz ↦ ?_⟩ (fun p ↦ ?_) ?_ (fun p ↦ p.arc_subset)
    ⟨c, hc, fun p ↦ p.rotundity_ge⟩ hO h₁ h₂ hd (fun p ↦ p.domain_subset)
    (fun p ↦ p.subset₁) (fun p ↦ p.subset₂)
  · rw [← sub_eq_add_neg]
    exact hC ψ₁ ψ₂ _ _ _ hψ₁ hψ₂ p.pos p.two_mul_lt p.length_le p.close z hz
  · simp only [p.center_eq]
    exact mem_image_of_mem _ (left_mem_Icc.2 (hxX p).le)
  · refine ENNReal.eq_top_of_forall_nnreal_le fun M ↦ ?_
    set N : ℝ := Real.exp (2 * π * (M + 2)) with hN
    have hN0 : 0 < N := Real.exp_pos _
    obtain ⟨x, X, h, hh, h2h, hL, hη, h30, hS1, hS2, g, hg1, hg2, hg3, hg4⟩ :=
      hfam (1 / (2 * (N + 1))) (by positivity)
    let p : ArcCell O S₁ S₂ ψ₁ ψ₂ L c :=
      ⟨x, X, h, g, hh, h2h, hL, h30, hS1, hS2, hg1, hg2, hg3, hg4⟩
    refine le_iSup_of_le p ?_
    change (M : ℝ≥0∞) ≤ limsup (fun z ↦ ‖graphCauchy ψ₁ x X h z‖ₑ)
      (𝓝[(graphArc ψ₁ x X)ᶜ] g.center)
    rw [hg1]
    have hx : x < X := by linarith
    have : (𝓝[(graphArc ψ₁ x X)ᶜ] (graphPt ψ₁ x)).NeBot := by
      have hbelow : Tendsto (fun s : ℝ ↦ graphPt ψ₁ x - s * I) (𝓝[>] 0)
          (𝓝[(graphArc ψ₁ x X)ᶜ] (graphPt ψ₁ x)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have : Continuous fun s : ℝ ↦ graphPt ψ₁ x - s * I :=
            continuous_const.sub (continuous_ofReal.mul continuous_const)
          simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
        · refine eventually_nhdsWithin_of_forall fun s (hs : 0 < s) ↦ ?_
          rintro ⟨t, -, ht⟩
          have h1 : t = x := by simpa [graphPt] using congrArg Complex.re ht
          have h2 := congrArg Complex.im ht
          simp [graphPt, h1] at h2
          linarith
      exact hbelow.neBot
    rw [(tendsto_graphCauchy_left (h := h) hC1 hψ₁.abs_deriv_le hh hx).eNorm.limsup_eq,
      ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_
      (le_norm_graphCauchy_left hC1 hψ₁.abs_deriv_le hh h2h))
    have hlog : N ≤ (X - x - 2 * h) / (2 * h) := by
      rw [le_div_iff₀ (by positivity)]
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)] at hη
      linarith
    have hlog' := Real.log_le_log hN0 hlog
    rw [hN, Real.log_exp] at hlog'
    have := mul_le_mul_of_nonneg_left hlog' (show (0 : ℝ) ≤ 1 / (2 * π) by positivity)
    rw [← mul_assoc, one_div_mul_cancel Real.two_pi_pos.ne', one_mul] at this
    linarith

/-- The graphs of `φ₁ < φ₂` are disjoint. -/
private theorem disjoint_graphPt_image (hlt : ∀ t ∈ Ioc 0 b, φ₁ t < φ₂ t) :
    Disjoint (graphPt φ₁ '' Ioc 0 b) (graphPt φ₂ '' Ioc 0 b) := by
  rw [Set.disjoint_left]
  rintro z ⟨t, ht, rfl⟩ ⟨s, -, hs⟩
  have h1 : s = t := by simpa [graphPt] using congrArg Complex.re hs
  have h2 : φ₂ t = φ₁ t := by simpa [graphPt, h1] using congrArg Complex.im hs
  exact (hlt t ht).ne' h2

/-- An arc of the graph of an extension of `φ` lies in the graph of `φ`. -/
private theorem graphArc_subset_image {φ ψ : ℝ → ℝ} {b' x X : ℝ} (he : EqOn ψ φ (Icc 0 b'))
    (hb : b' ≤ b) (hx : 0 < x) (hX : X ≤ b') : graphArc ψ x X ⊆ graphPt φ '' Ioc 0 b := by
  rintro z ⟨t, ht, rfl⟩
  have ht0 : 0 < t := hx.trans_le ht.1
  refine ⟨t, ⟨ht0, ht.2.trans (hX.trans hb)⟩, ?_⟩
  rw [graphPt, graphPt, he ⟨ht0.le, ht.2.trans hX⟩]

/-- The triangle of Theorem 5 lies in the disc `|ζ| < R` for small `x`. -/
private theorem triangle_subset_ball {x : ℝ} (hxR : 3 * x * √(1 + k ^ 2) < R) :
    sector k ∩ {z | z.re < 3 * x} ⊆ ball 0 R := by
  intro z hz
  have hx : 0 ≤ 3 * x := (hz.1.1.trans hz.2).le
  refine mem_ball_zero_iff.2 (lt_of_le_of_lt ?_ hxR)
  have him : z.im ^ 2 ≤ (k * z.re) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hz.1.2.le 2
  have hre : z.re ^ 2 ≤ (3 * x) ^ 2 := pow_le_pow_left₀ hz.1.1.le (le_of_lt hz.2) 2
  rw [norm_def, ← Real.sqrt_sq hx, ← Real.sqrt_mul (sq_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  rw [normSq_apply]
  nlinarith [mul_le_mul_of_nonneg_left hre (sq_nonneg k)]

/-- The arc `K₁` of Theorem 5 lies in the triangle. -/
private theorem graphArc_subset_triangle {ψ : ℝ → ℝ} {x : ℝ} (hk : 0 < k) (hx : 0 < x)
    (h : ∀ t ∈ Icc x (2 * x), |ψ t| ≤ k / 2 * t) :
    graphArc ψ x (2 * x) ⊆ sector k ∩ {z | z.re < 3 * x} := by
  rintro z ⟨t, ht, rfl⟩
  have ht0 : 0 < t := hx.trans_le ht.1
  have h1 : |ψ t| < k * t := (h t ht).trans_lt (mul_lt_mul_of_pos_right (half_lt_self hk) ht0)
  refine ⟨⟨by simpa [graphPt] using ht0, by simpa [graphPt] using h1⟩, ?_⟩
  change (graphPt ψ t).re < 3 * x
  have : (graphPt ψ t).re = t := by simp [graphPt]
  linarith [ht.2]

/-- **Theorem 5.** Let `S_j` be the graph over `(0, b]` of `φ_j`, where `φ₁ < φ₂` on `(0, b]`, `φ_j`
is of class `C^{1+ε}` and `φ_j(0) = φ_j'(0) = 0`. If the open set `O` contains `S₁`, `S₂` and `A_k ∩
{|ζ| < R}`, but not the origin, then `(S₁, S₂)` is not a bs-pair in `O`. (The hypothesis `0 ∉ O` is
implicit in the paper: it means that `S₁` and `S₂` are relatively closed in `O`.) -/
theorem theorem5 (hO : IsOpen O) (h0 : (0 : ℂ) ∉ O) (hb : 0 < b) (hφ₁ : IsHolderFlatAtZero φ₁ b)
    (hφ₂ : IsHolderFlatAtZero φ₂ b) (hlt : ∀ t ∈ Ioc 0 b, φ₁ t < φ₂ t) (hk : 0 < k) (hR : 0 < R)
    (hOk : sector k ∩ ball 0 R ⊆ O) (h₁ : graphPt φ₁ '' Ioc 0 b ⊆ O)
    (h₂ : graphPt φ₂ '' Ioc 0 b ⊆ O) :
    ¬ IsBSPair O (graphPt φ₁ '' Ioc 0 b) (graphPt φ₂ '' Ioc 0 b) := by
  obtain ⟨ψ₁, ψ₂, b', ε, H, hb', hbb, hε, hψ₁, hψ₂, hd₁, hd₂, he₁, he₂⟩ :=
    exists_common_extension hb hφ₁ hφ₂
  have h01 : ψ₁ 0 = 0 := (he₁ (left_mem_Icc.2 hb'.le)).trans hφ₁.map_zero
  have h02 : ψ₂ 0 = 0 := (he₂ (left_mem_Icc.2 hb'.le)).trans hφ₂.map_zero
  obtain ⟨c, hc, hcell⟩ := exists_sector_cell hk
  refine not_isBSPair_of_arcs (L := b') hO (isRelClosed_graph hφ₁.toIsFlatAtZero h0 h₁)
    (isRelClosed_graph hφ₂.toIsFlatAtZero h0 h₂) (disjoint_graphPt_image hlt) hε hψ₁ hψ₂ hc
    fun η hη ↦ ?_
  set e := min (η / 4) (1 / 16)
  have he0 : 0 < e := lt_min (by positivity) (by norm_num)
  have heη : e ≤ η / 4 := min_le_left _ _
  have he16 : e ≤ 1 / 16 := min_le_right _ _
  obtain ⟨δ₁, hδ₁, -, hf₁⟩ := exists_abs_le_mul hψ₁.contDiff h01 hd₁ (lt_min (half_pos hk) he0)
  obtain ⟨δ₂, hδ₂, -, hf₂⟩ := exists_abs_le_mul hψ₂.contDiff h02 hd₂ he0
  have hs : 0 < √(1 + k ^ 2) := by positivity
  set x := min (min (δ₁ / 2) (δ₂ / 2)) (min (b' / 2) (R / (4 * √(1 + k ^ 2))))
  have hx0 : 0 < x :=
    lt_min (lt_min (half_pos hδ₁) (half_pos hδ₂)) (lt_min (half_pos hb') (by positivity))
  have hx1 : 2 * x ≤ δ₁ := by
    have : x ≤ δ₁ / 2 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hx2 : 2 * x ≤ δ₂ := by
    have : x ≤ δ₂ / 2 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hxb : 2 * x ≤ b' := by
    have : x ≤ b' / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hxR : 3 * x * √(1 + k ^ 2) < R := by
    have : x ≤ R / (4 * √(1 + k ^ 2)) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith [mul_pos hx0 hs]
  have hk1 : ∀ t ∈ Icc x (2 * x), |ψ₁ t| ≤ k / 2 * t := fun t ht ↦
    (hf₁ t ⟨hx0.le.trans ht.1, ht.2.trans hx1⟩).trans
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (hx0.le.trans ht.1))
  have hxX : 2 * x - x = x := by ring
  refine ⟨x, 2 * x, 4 * x * e, by positivity, ?_, ?_, ?_, fun t ht ↦ ⟨?_, ?_⟩,
    graphArc_subset_image he₁ hbb hx0 hxb, graphArc_subset_image he₂ hbb hx0 hxb, ?_⟩
  · rw [hxX]; nlinarith
  · rw [hxX]; linarith
  · rw [hxX]; nlinarith
  · have ht' : t ∈ Ioc 0 b' := ⟨hx0.trans_le ht.1, ht.2.trans hxb⟩
    rw [he₁ (Ioc_subset_Icc_self ht'), he₂ (Ioc_subset_Icc_self ht')]
    exact (hlt t ⟨ht'.1, ht'.2.trans hbb⟩).ne
  · have ht0 : 0 ≤ t := hx0.le.trans ht.1
    have a1 : |ψ₁ t| ≤ e * t := (hf₁ t ⟨ht0, ht.2.trans hx1⟩).trans
      (mul_le_mul_of_nonneg_right (min_le_right _ _) ht0)
    have a2 : |ψ₂ t| ≤ e * t := hf₂ t ⟨ht0, ht.2.trans hx2⟩
    have a3 : e * t ≤ e * (2 * x) := mul_le_mul_of_nonneg_left ht.2 he0.le
    have := abs_sub (ψ₂ t) (ψ₁ t)
    linarith
  · have hA : |(graphPt ψ₁ x).im| ≤ k * x / 2 := by
      have := hk1 x ⟨le_rfl, by linarith⟩
      simpa [graphPt, div_mul_eq_mul_div] using this
    obtain ⟨g, hg1, hg2, hg3⟩ := hcell x (graphPt ψ₁ x) hx0 (by simp [graphPt]) hA
    refine ⟨g, hg2, ?_, ?_, hg3⟩
    · exact hg1 ▸ fun z hz ↦ hOk ⟨hz.1, triangle_subset_ball hxR hz⟩
    · exact hg1 ▸ graphArc_subset_triangle hk hx0 hk1

/-- The square of Theorem 6 lies in `A_k⁺ ∩ {|ζ| < R}` for small `x`. -/
private theorem square_subset_sector_inter_ball {x r : ℝ} (hk : 0 < k)
    (hr4 : r ≤ x / 4) (hrk : r ≤ k * x / 4) (hxR : 3 * x < R) :
    Ioo (x - r) (x + r) ×ℂ Ioo 0 (r + r) ⊆ upperSector k ∩ ball 0 R := by
  rintro z ⟨⟨a1, a2⟩, a3, a4⟩
  have hz0 : 0 < z.re := by linarith
  have hzk : z.im < k * z.re := by
    have := mul_le_mul_of_nonneg_left (show 3 * x / 4 ≤ z.re by linarith) hk.le
    nlinarith
  refine ⟨⟨hz0, a3, hzk⟩, mem_ball_zero_iff.2 ?_⟩
  refine (norm_le_abs_re_add_abs_im z).trans_lt ?_
  rw [abs_of_pos hz0, abs_of_pos a3]
  linarith

/-- The arc `K₁` of Theorem 6 lies in the square. -/
private theorem graphArc_subset_square {ψ : ℝ → ℝ} {ε H x : ℝ} (hψ : IsHolderC1 ψ ε H)
    (hr : 0 < ψ x) :
    graphArc ψ x (x + ψ x / 2) ⊆ Ioo (x - ψ x) (x + ψ x) ×ℂ Ioo 0 (ψ x + ψ x) := by
  rintro z ⟨t, ht, rfl⟩
  have hmvt := (convex_Icc x (x + ψ x / 2)).norm_image_sub_le_of_norm_deriv_le (f := ψ)
    (C := 1 / 2) (fun s _ ↦ (hψ.contDiff.differentiable one_ne_zero).differentiableAt)
    (fun s _ ↦ hψ.abs_deriv_le s) (left_mem_Icc.2 (by linarith)) ht
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (sub_nonneg.2 ht.1), abs_le] at hmvt
  have := ht.1
  have := ht.2
  have hre : (graphPt ψ t).re = t := by simp [graphPt]
  have him : (graphPt ψ t).im = ψ t := by simp [graphPt]
  refine ⟨?_, ?_⟩
  · change (graphPt ψ t).re ∈ Ioo (x - ψ x) (x + ψ x)
    rw [hre]
    constructor <;> linarith
  · change (graphPt ψ t).im ∈ Ioo 0 (ψ x + ψ x)
    rw [him]
    constructor <;> linarith [hmvt.1, hmvt.2]

/-- Condition (30) on the arcs of Theorem 6: `Δ(t) ≤ Δ(x) + e (t - x)`. -/
private theorem abs_sub_le_of_deriv {ψ₁ ψ₂ : ℝ → ℝ} {x X e r : ℝ} (h₁ : Differentiable ℝ ψ₁)
    (h₂ : Differentiable ℝ ψ₂) (he : 0 < e) (hr : 0 < r) (hX : X = x + r / 2)
    (hx : |ψ₂ x - ψ₁ x| ≤ e / 2 * r)
    (hd : ∀ s ∈ Icc x X, |deriv ψ₁ s| ≤ e / 4 ∧ |deriv ψ₂ s| ≤ e / 4) :
    ∀ t ∈ Icc x X, |ψ₂ t - ψ₁ t| ≤ 2 * r * e := by
  intro t ht
  have hder : ∀ s ∈ Icc x X, ‖deriv (fun s ↦ ψ₂ s - ψ₁ s) s‖ ≤ e / 2 := by
    intro s hs
    rw [deriv_fun_sub h₂.differentiableAt h₁.differentiableAt, Real.norm_eq_abs]
    have := abs_sub (deriv ψ₂ s) (deriv ψ₁ s)
    linarith [(hd s hs).1, (hd s hs).2]
  have hmvt := (convex_Icc x X).norm_image_sub_le_of_norm_deriv_le
    (f := fun s ↦ ψ₂ s - ψ₁ s) (fun s _ ↦ (h₂.sub h₁).differentiableAt) hder
    (left_mem_Icc.2 (by linarith)) ht
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (sub_nonneg.2 ht.1)] at hmvt
  have h1 : e / 2 * (t - x) ≤ e / 2 * (r / 2) :=
    mul_le_mul_of_nonneg_left (by linarith [ht.2]) (by positivity)
  have h2 := abs_sub_abs_le_abs_sub (ψ₂ t - ψ₁ t) (ψ₂ x - ψ₁ x)
  nlinarith [mul_pos he hr]

/-- If `liminf_{t → 0+} f t = 0`, then `f` takes values less than any `η > 0` arbitrarily near
`0`. -/
private theorem exists_lt_of_liminf_eq_zero {f : ℝ → ℝ}
    (h : liminf (fun t ↦ (f t : EReal)) (𝓝[>] 0) = 0) {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) :
    ∃ x ∈ Ioo 0 δ, f x < η := by
  have hfreq : ∃ᶠ t in 𝓝[>] (0 : ℝ), (f t : EReal) < (η : EReal) :=
    frequently_lt_of_liminf_lt (by isBoundedDefault) (h.trans_lt (EReal.coe_pos.2 hη))
  obtain ⟨x, hx, hxδ⟩ := (hfreq.and_eventually (Ioo_mem_nhdsGT hδ)).exists
  exact ⟨x, hxδ, EReal.coe_lt_coe_iff.1 hx⟩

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
    ¬ IsBSPair O (graphPt φ₁ '' Ioc 0 b) (graphPt φ₂ '' Ioc 0 b) := by
  obtain ⟨ψ₁, ψ₂, b', ε, H, hb', hbb, hε, hψ₁, hψ₂, hd₁, hd₂, he₁, he₂⟩ :=
    exists_common_extension hb hφ₁ hφ₂
  have h01 : ψ₁ 0 = 0 := (he₁ (left_mem_Icc.2 hb'.le)).trans hφ₁.map_zero
  have h02 : ψ₂ 0 = 0 := (he₂ (left_mem_Icc.2 hb'.le)).trans hφ₂.map_zero
  obtain ⟨c, hc, hcell⟩ := exists_square_cell
  refine not_isBSPair_of_arcs (L := b') hO (isRelClosed_graph hφ₁.toIsFlatAtZero h0 h₁)
    (isRelClosed_graph hφ₂.toIsFlatAtZero h0 h₂) (disjoint_graphPt_image hlt) hε hψ₁ hψ₂ hc
    fun η hη ↦ ?_
  set e := min (η / 4) (1 / 16)
  have he0 : 0 < e := lt_min (by positivity) (by norm_num)
  have heη : e ≤ η / 4 := min_le_left _ _
  have he16 : e ≤ 1 / 16 := min_le_right _ _
  obtain ⟨δ₁, hδ₁, hD₁, hf₁⟩ := exists_abs_le_mul hψ₁.contDiff h01 hd₁
    (show 0 < min (min (1 / 4) (k / 4)) (e / 4) by
      exact lt_min (lt_min (by norm_num) (by positivity)) (by positivity))
  obtain ⟨δ₂, hδ₂, hD₂, -⟩ := exists_abs_le_mul hψ₂.contDiff h02 hd₂
    (show 0 < e / 4 by positivity)
  set δ := min (min δ₁ δ₂) (min b' (R / 3)) / 2 with hδ
  have hδ0 : 0 < δ := half_pos (lt_min (lt_min hδ₁ hδ₂) (lt_min hb' (by positivity)))
  obtain ⟨⟨hδ1, hδ2⟩, hδb, hδR⟩ : (2 * δ ≤ δ₁ ∧ 2 * δ ≤ δ₂) ∧ 2 * δ ≤ b' ∧ 2 * δ ≤ R / 3 := by
    rw [show 2 * δ = min (min δ₁ δ₂) (min b' (R / 3)) by rw [hδ]; ring]
    exact ⟨le_min_iff.1 (min_le_left _ _), le_min_iff.1 (min_le_right _ _)⟩
  obtain ⟨x, ⟨hx0, hxδ⟩, hxr⟩ := exists_lt_of_liminf_eq_zero hlim (half_pos he0) hδ0
  have hxb' : x ∈ Icc 0 b' := ⟨hx0.le, by linarith⟩
  set r := ψ₁ x with hr
  have hr1 : r = φ₁ x := he₁ hxb'
  have hr0 : 0 < r := hr1 ▸ hpos x ⟨hx0, hxb'.2.trans hbb⟩
  have hrx : r ≤ min (1 / 4) (k / 4) * x :=
    (le_abs_self _).trans ((hf₁ x ⟨hx0.le, by linarith⟩).trans
      (mul_le_mul_of_nonneg_right (min_le_left _ _) hx0.le))
  have hr4 : r ≤ x / 4 := by
    have := hrx.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hx0.le)
    linarith
  have hrk : r ≤ k * x / 4 := by
    have := hrx.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hx0.le)
    linarith
  set X := x + r / 2 with hX
  have hXx : X - x = r / 2 := by ring
  have hX2 : X ≤ 2 * δ := by linarith
  have hXb : X ≤ b' := hX2.trans hδb
  have hsub : ∀ t ∈ Icc x X, t ∈ Icc 0 b' := fun t ht ↦ ⟨hx0.le.trans ht.1, ht.2.trans hXb⟩
  refine ⟨x, X, 2 * r * e, by positivity, ?_, ?_, ?_, fun t ht ↦ ⟨?_, ?_⟩,
    graphArc_subset_image he₁ hbb hx0 hXb, graphArc_subset_image he₂ hbb hx0 hXb, ?_⟩
  · rw [hXx]; nlinarith
  · rw [hXx]; linarith
  · rw [hXx]; nlinarith
  · have ht' := hsub t ht
    rw [he₁ ht', he₂ ht']
    exact (hlt t ⟨hx0.trans_le ht.1, ht'.2.trans hbb⟩).ne
  · refine abs_sub_le_of_deriv (hψ₁.contDiff.differentiable one_ne_zero)
      (hψ₂.contDiff.differentiable one_ne_zero) he0 hr0 hX ?_ (fun s hs ↦ ?_) t ht
    · have h1 := hlt x ⟨hx0, hxb'.2.trans hbb⟩
      rw [he₂ hxb', ← hr, hr1, abs_of_pos (sub_pos.2 h1)]
      rw [div_lt_iff₀ (hr1 ▸ hr0)] at hxr
      exact hxr.le
    · have hs0 : 0 ≤ s := hx0.le.trans hs.1
      exact ⟨(hD₁ s ⟨hs0, hs.2.trans (hX2.trans hδ1)⟩).trans (min_le_right _ _),
        hD₂ s ⟨hs0, hs.2.trans (hX2.trans hδ2)⟩⟩
  · obtain ⟨g, hg1, hg2, hg3⟩ := hcell (graphPt ψ₁ x) r hr0
    have hre : (graphPt ψ₁ x).re = x := by simp [graphPt]
    have him : (graphPt ψ₁ x).im = r := by simp [graphPt, hr]
    rw [hre, him, sub_self] at hg1
    refine ⟨g, hg2, ?_, ?_, hg3⟩
    · exact hg1 ▸ square_subset_sector_inter_ball hk hr4 hrk (by linarith) |>.trans hOk
    · exact hg1 ▸ graphArc_subset_square hψ₁ hr0

end SepSing
