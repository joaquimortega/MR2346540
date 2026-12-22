/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import SeparationOfSingularities.Discs.Basic
public import SeparationOfSingularities.Discs.Cauchy
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# A bs-pair of hyperbolically close sets (Theorem 8)

`S₊` is a union of disjoint closed discs `B_n` with centres `ζ_n = ξ_n + ig(ξ_n)` in the first
quadrant, tending to the origin, and `S₋` is the reflected set. If `∑ r_n / g(ξ_n) < ∞`, the pair
`(S₊, S₋)` is a bs-pair in the right half-plane, although the hyperbolic distance between `B_n` and
its reflection may tend to `0`.

The main result is `theorem8`. The definitions and the hypotheses are in `Discs.Basic`, the general
tools in `Discs.Cauchy`.
-/

@[expose] public noncomputable section

open Complex Set MeasureTheory Metric Filter Topology
open scoped ComplexConjugate Real

namespace SepSing

variable {g : ℝ → ℝ} {b : ℝ} {ξ r : ℕ → ℝ}

/-! ### Theorem 8 -/

/-- The centres `ζ_n` (indices `inl n`) and `conj ζ_n` (indices `inr n`) of all the discs. -/
private def discCentre (g : ℝ → ℝ) (ξ : ℕ → ℝ) : ℕ ⊕ ℕ → ℂ :=
  Sum.elim (fun n ↦ graphPt g (ξ n)) fun n ↦ conj (graphPt g (ξ n))

/-- The closed discs `B_n` (indices `inl n`) and `B̄_n` (indices `inr n`). -/
private def disc (g : ℝ → ℝ) (ξ r : ℕ → ℝ) (i : ℕ ⊕ ℕ) : Set ℂ :=
  closedBall (discCentre g ξ i) (r (Sum.elim id id i))

private lemma discCentre_re (i : ℕ ⊕ ℕ) : (discCentre g ξ i).re = ξ (Sum.elim id id i) := by
  cases i <;> simp [discCentre]

private lemma iUnion_disc : ⋃ i, disc g ξ r i = discsAbove g ξ r ∪ discsBelow g ξ r :=
  iUnion_sum

private lemma DiscData.norm_discCentre_add_le (h : DiscData g b ξ r) (i : ℕ ⊕ ℕ) :
    ‖discCentre g ξ i‖ + r (Sum.elim id id i) ≤ 3 * ξ (Sum.elim id id i) := by
  have key : ∀ n, ‖graphPt g (ξ n)‖ + r n ≤ 3 * ξ n := by
    intro n
    have h1 := norm_le_abs_re_add_abs_im (graphPt g (ξ n))
    rw [graphPt_re, graphPt_im, abs_of_pos (h.ξ_pos n), abs_of_pos (h.gξ_pos n)] at h1
    linarith [h.gξ_le n, h.r_lt_half n, h.ξ_pos n]
  cases i with
  | inl n => exact key n
  | inr n => simpa [discCentre] using key n

private lemma DiscData.summable_radius (h : DiscData g b ξ r) :
    Summable fun i : ℕ ⊕ ℕ ↦ r (Sum.elim id id i) :=
  (HasSum.sum (f := fun i : ℕ ⊕ ℕ ↦ r (Sum.elim id id i)) h.summable_r.hasSum
    h.summable_r.hasSum).summable

/-- The discs stay away from a point `z₀ ≠ 0`, except those that contain it. -/
private lemma DiscData.exists_dist_disc (h : DiscData g b ξ r) {z₀ : ℂ} (hz₀ : z₀ ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i, z₀ ∉ disc g ξ r i → ∀ w ∈ ball z₀ δ,
      δ ≤ ‖w - discCentre g ξ i‖ - r (Sum.elim id id i) := by
  have hz : 0 < ‖z₀‖ := norm_pos_iff.2 hz₀
  have hfin : {i : ℕ ⊕ ℕ | ‖z₀‖ / 2 ≤ 3 * ξ (Sum.elim id id i)}.Finite := by
    have hev : ∀ᶠ n in atTop, 3 * ξ n < ‖z₀‖ / 2 := by
      have := h.tendsto_zero.const_mul 3
      rw [mul_zero] at this
      exact this.eventually_lt_const (half_pos hz)
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    refine (((finite_Iio N).image Sum.inl).union ((finite_Iio N).image Sum.inr)).subset ?_
    rintro (n | n) hn
    · exact Or.inl ⟨n, lt_of_not_ge fun hle ↦ (hN n hle).not_ge hn, rfl⟩
    · exact Or.inr ⟨n, lt_of_not_ge fun hle ↦ (hN n hle).not_ge hn, rfl⟩
  have key : ∀ t : Set (ℕ ⊕ ℕ), t.Finite → ∃ δ : ℝ, 0 < δ ∧ ∀ i ∈ t, z₀ ∉ disc g ξ r i →
      2 * δ ≤ ‖z₀ - discCentre g ξ i‖ - r (Sum.elim id id i) := by
    intro t ht
    induction t, ht using Set.Finite.induction_on with
    | empty => exact ⟨1, one_pos, by simp⟩
    | @insert a t _ _ ih =>
      obtain ⟨δ, hδ, hδt⟩ := ih
      by_cases ha : z₀ ∈ disc g ξ r a
      · refine ⟨δ, hδ, fun i hi hni ↦ ?_⟩
        rcases hi with rfl | hi
        · exact absurd ha hni
        · exact hδt i hi hni
      have ha' : 0 < ‖z₀ - discCentre g ξ a‖ - r (Sum.elim id id a) :=
        sub_pos.2 (not_le.1 fun hc ↦ ha (mem_closedBall_iff_norm.2 hc))
      refine ⟨min δ ((‖z₀ - discCentre g ξ a‖ - r (Sum.elim id id a)) / 2),
        lt_min hδ (half_pos ha'), fun i hi hni ↦ ?_⟩
      rcases hi with rfl | hi
      · linarith [min_le_right δ ((‖z₀ - discCentre g ξ i‖ - r (Sum.elim id id i)) / 2)]
      · linarith [hδt i hi hni, min_le_left δ
          ((‖z₀ - discCentre g ξ a‖ - r (Sum.elim id id a)) / 2)]
  obtain ⟨δ, hδ, hδt⟩ := key _ hfin
  refine ⟨min δ (‖z₀‖ / 4), lt_min hδ (by positivity), fun i hi w hw ↦ ?_⟩
  have h1 := min_le_left δ (‖z₀‖ / 4)
  have h2 := min_le_right δ (‖z₀‖ / 4)
  have hw' : ‖w - z₀‖ < min δ (‖z₀‖ / 4) := mem_ball_iff_norm.1 hw
  have htri := norm_sub_le_norm_sub_add_norm_sub z₀ w (discCentre g ξ i)
  rw [norm_sub_rev z₀ w] at htri
  by_cases hbig : ‖z₀‖ / 2 ≤ 3 * ξ (Sum.elim id id i)
  · linarith [hδt i hbig hi]
  · have := h.norm_discCentre_add_le i
    linarith [norm_sub_norm_le z₀ (discCentre g ξ i), not_le.1 hbig]

/-- The right ends `ξ_n + r_n` of the discs decrease. -/
private lemma DiscData.antitone_add_r (h : DiscData g b ξ r) : Antitone fun n ↦ ξ n + r n :=
  antitone_nat_of_succ_le fun n ↦ by
    linarith [h.r_lt_prev n, h.strictAnti (Nat.lt_succ_self n), h.r_pos n]

/-- The left ends `ξ_n - r_n` of the discs decrease. -/
private lemma DiscData.antitone_sub_r (h : DiscData g b ξ r) : Antitone fun n ↦ ξ n - r n :=
  antitone_nat_of_succ_le fun n ↦ by
    linarith [h.r_lt_next n, h.r_pos n, h.r_pos (n + 1)]

/-- Each disc `B_n` has a neighbourhood in the right half-plane that meets no other disc. -/
private lemma DiscData.exists_radius_above (h : DiscData g b ξ r) (n : ℕ) :
    ∃ R, r n < R ∧ ∀ w ∈ ball (graphPt g (ξ n)) R,
      0 < w.re ∧ ∀ j, w ∈ disc g ξ r j → j = Sum.inl n := by
  set A : ℝ := if n = 0 then g (ξ n) else (ξ (n - 1) - ξ n) / 2 with hA
  set R : ℝ := min (g (ξ n)) (min ((ξ n - ξ (n + 1)) / 2) A) with hR
  have hrA : r n < A := by
    rw [hA]
    split_ifs with h0
    · exact h.r_lt n
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
      simpa using h.r_lt_prev m
  have hRg : R ≤ g (ξ n) := min_le_left _ _
  have hRn : R ≤ (ξ n - ξ (n + 1)) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hRA : R ≤ A := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨R, lt_min (h.r_lt n) (lt_min (h.r_lt_next n) hrA), fun w hw ↦ ?_⟩
  have hw' : ‖w - graphPt g (ξ n)‖ < R := mem_ball_iff_norm.1 hw
  have hre := abs_le.1 (abs_re_sub_le hw'.le)
  have him := abs_lt.1 ((abs_im_le_norm _).trans_lt hw')
  rw [sub_im, graphPt_im] at him
  rw [graphPt_re] at hre
  have hwim : 0 < w.im := by linarith [him.1]
  have hwre : 0 < w.re := by
    have := abs_lt.1 ((abs_re_le_norm _).trans_lt (hw'.trans_le hRg))
    rw [sub_re, graphPt_re] at this
    linarith [this.1, h.gξ_le n]
  refine ⟨hwre, fun j hj ↦ ?_⟩
  have hj' := mem_closedBall_iff_norm.1 hj
  cases j with
  | inr m =>
    have := abs_le.1 (abs_im_sub_le hj')
    simp only [discCentre, Sum.elim_inr, id_eq, conj_im, graphPt_im] at this
    linarith [this.2, h.r_lt m]
  | inl m =>
    have hmre := abs_le.1 (abs_re_sub_le hj')
    simp only [discCentre, Sum.elim_inl, id_eq, graphPt_re] at hmre
    congr 1
    rcases lt_trichotomy m n with hmn | hmn | hmn
    · have h0 : n ≠ 0 := by omega
      have h1 := h.antitone_sub_r (show m ≤ n - 1 by omega)
      have h2 := h.r_lt_next (n - 1)
      rw [show n - 1 + 1 = n by omega] at h2
      rw [hA, ite_eq_right h0] at hRA
      linarith [hmre.1, hre.2]
    · exact hmn
    · have h1 := h.antitone_add_r (show n + 1 ≤ m by omega)
      have h2 := h.r_lt_prev n
      linarith [hmre.2, hre.1]

private lemma DiscData.exists_radius (h : DiscData g b ξ r) (i : ℕ ⊕ ℕ) :
    ∃ R, r (Sum.elim id id i) < R ∧ ∀ w ∈ ball (discCentre g ξ i) R,
      0 < w.re ∧ ∀ j, w ∈ disc g ξ r j → j = i := by
  cases i with
  | inl n => exact h.exists_radius_above n
  | inr n =>
    obtain ⟨R, hR, hw⟩ := h.exists_radius_above n
    have hconj : ∀ j w, w ∈ disc g ξ r j → conj w ∈ disc g ξ r j.swap := by
      intro j w hj
      have hj' := mem_closedBall_iff_norm.1 hj
      refine mem_closedBall_iff_norm.2 ?_
      cases j with
      | inl m =>
        change ‖conj w - conj (graphPt g (ξ m))‖ ≤ r m
        rwa [← map_sub, norm_conj]
      | inr m =>
        change ‖w - conj (graphPt g (ξ m))‖ ≤ r m at hj'
        change ‖conj w - graphPt g (ξ m)‖ ≤ r m
        rwa [← norm_conj, map_sub, conj_conj]
    refine ⟨R, hR, fun w hwb ↦ ?_⟩
    have hc : conj w ∈ ball (graphPt g (ξ n)) R := by
      refine mem_ball_iff_norm.2 ?_
      rw [← norm_conj, map_sub, conj_conj]
      exact mem_ball_iff_norm.1 hwb
    obtain ⟨hre, huniq⟩ := hw _ hc
    refine ⟨by simpa using hre, fun j hj ↦ ?_⟩
    have := congrArg Sum.swap (huniq _ (hconj j w hj))
    simpa using this

/-- The singular parts `p i` of a function `k` at the discs, with the estimate (40). -/
private structure SingularParts (g : ℝ → ℝ) (ξ r : ℕ → ℝ) (k : ℂ → ℂ) (M : ℝ)
    (p : ℕ ⊕ ℕ → ℂ → ℂ) : Prop where
  M_nonneg : 0 ≤ M
  diff : ∀ i, DifferentiableOn ℂ (p i) (disc g ξ r i)ᶜ
  bound : ∀ i, ∀ z ∉ disc g ξ r i, ‖p i z‖ ≤
    M * r (Sum.elim id id i) / (‖z - discCentre g ξ i‖ - r (Sum.elim id id i))
  regular : ∀ i, ∃ U q, IsOpen U ∧ disc g ξ r i ⊆ U ∧ (∀ w ∈ U, ∀ j, w ∈ disc g ξ r j → j = i) ∧
    DifferentiableOn ℂ q U ∧ ∀ w ∈ U, w ∉ disc g ξ r i → k w = p i w + q w

private lemma DiscData.exists_singularParts (h : DiscData g b ξ r) {k : ℂ → ℂ} {M : ℝ}
    (hM0 : 0 ≤ M)
    (hk : DifferentiableOn ℂ k ({z : ℂ | 0 < z.re} \ (discsAbove g ξ r ∪ discsBelow g ξ r)))
    (hM : ∀ z ∈ {z : ℂ | 0 < z.re} \ (discsAbove g ξ r ∪ discsBelow g ξ r), ‖k z‖ ≤ M) :
    ∃ p, SingularParts g ξ r k M p := by
  have key : ∀ i : ℕ ⊕ ℕ, ∃ p : ℂ → ℂ, DifferentiableOn ℂ p (disc g ξ r i)ᶜ ∧
      (∀ z ∉ disc g ξ r i, ‖p z‖ ≤
        M * r (Sum.elim id id i) / (‖z - discCentre g ξ i‖ - r (Sum.elim id id i))) ∧
      ∃ U q, IsOpen U ∧ disc g ξ r i ⊆ U ∧ (∀ w ∈ U, ∀ j, w ∈ disc g ξ r j → j = i) ∧
        DifferentiableOn ℂ q U ∧ ∀ w ∈ U, w ∉ disc g ξ r i → k w = p w + q w := by
    intro i
    obtain ⟨R, hR, hw⟩ := h.exists_radius i
    have hsub : ball (discCentre g ξ i) R \ disc g ξ r i ⊆
        {z : ℂ | 0 < z.re} \ (discsAbove g ξ r ∪ discsBelow g ξ r) := by
      rintro w ⟨hwb, hwd⟩
      refine ⟨(hw w hwb).1, fun hS ↦ ?_⟩
      rw [← iUnion_disc] at hS
      obtain ⟨j, hj⟩ := mem_iUnion.1 hS
      exact hwd ((hw w hwb).2 j hj ▸ hj)
    have hr : 0 < r (Sum.elim id id i) := h.r_pos _
    obtain ⟨p, q, hp, hq, heq, hb⟩ := exists_singular_part (c := discCentre g ξ i) hr hR
      (hk.mono hsub) fun z hz ↦ hM z (hsub hz)
    exact ⟨p, hp, hb, _, q, isOpen_ball, closedBall_subset_ball hR, fun w hwb ↦ (hw w hwb).2,
      hq, fun w hwb hwd ↦ heq w ⟨hwb, hwd⟩⟩
  choose p hp hb hreg using key
  exact ⟨p, hM0, hp, hb, hreg⟩

section Parts

variable {k : ℂ → ℂ} {M : ℝ} {p : ℕ ⊕ ℕ → ℂ → ℂ}

private lemma SingularParts.norm_le (hp : SingularParts g ξ r k M p) (h : DiscData g b ξ r)
    {i : ℕ ⊕ ℕ} {w : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hw : δ ≤ ‖w - discCentre g ξ i‖ - r (Sum.elim id id i)) :
    ‖p i w‖ ≤ M * r (Sum.elim id id i) / δ := by
  have hwd : w ∉ disc g ξ r i := fun hc ↦ by
    linarith [show ‖w - discCentre g ξ i‖ ≤ r (Sum.elim id id i) from
      mem_closedBall_iff_norm.1 hc]
  exact (hp.bound i w hwd).trans
    (div_le_div_of_nonneg_left (mul_nonneg hp.M_nonneg (h.r_pos _).le) hδ hw)

private lemma DiscData.summable_bound (h : DiscData g b ξ r) (M δ : ℝ) :
    Summable fun i : ℕ ⊕ ℕ ↦ M * r (Sum.elim id id i) / δ :=
  (h.summable_radius.mul_left M).div_const δ

/-- A subfamily of the singular parts converges to an analytic function at a distance from its
discs. -/
private lemma SingularParts.differentiableOn_tsum (hp : SingularParts g ξ r k M p)
    (h : DiscData g b ξ r) (P : ℕ ⊕ ℕ → Prop) [DecidablePred P] {V : Set ℂ} (hV : IsOpen V)
    {δ : ℝ} (hδ : 0 < δ)
    (hfar : ∀ i, P i → ∀ w ∈ V, δ ≤ ‖w - discCentre g ξ i‖ - r (Sum.elim id id i)) :
    DifferentiableOn ℂ (fun w ↦ ∑' i, if P i then p i w else 0) V := by
  refine Complex.differentiableOn_tsum_of_summable_norm (h.summable_bound M δ) (fun i ↦ ?_) hV
    fun i w hw ↦ ?_
  · by_cases hi : P i
    · simp only [ite_eq_left hi]
      refine (hp.diff i).mono fun w hw hc ↦ ?_
      linarith [hfar i hi w hw, show ‖w - discCentre g ξ i‖ ≤ r (Sum.elim id id i) from
        mem_closedBall_iff_norm.1 hc]
    · simp only [ite_eq_right hi]
      exact differentiableOn_const 0
  · split_ifs with hi
    · exact hp.norm_le h hδ (hfar i hi w hw)
    · rw [norm_zero]
      exact div_nonneg (mul_nonneg hp.M_nonneg (h.r_pos _).le) hδ.le

private lemma SingularParts.summable_at (hp : SingularParts g ξ r k M p) (h : DiscData g b ξ r)
    {z : ℂ} (hz : z ≠ 0) (hzd : ∀ i, z ∉ disc g ξ r i) : Summable fun i ↦ p i z := by
  obtain ⟨δ, hδ, hfar⟩ := h.exists_dist_disc hz
  exact Summable.of_norm_bounded (h.summable_bound M δ) fun i ↦
    hp.norm_le h hδ (hfar i (hzd i) z (mem_ball_self hδ))

/-- The part of the singularities of one of the two families is analytic off its discs and the
origin. -/
private lemma SingularParts.differentiableAt_side (hp : SingularParts g ξ r k M p)
    (h : DiscData g b ξ r) (e : ℕ → ℕ ⊕ ℕ) (he : ∀ n, Sum.elim id id (e n) = n) {z : ℂ}
    (hz : z ≠ 0) (hzd : ∀ n, z ∉ disc g ξ r (e n)) :
    DifferentiableAt ℂ (fun w ↦ ∑' n, p (e n) w) z := by
  obtain ⟨δ, hδ, hfar⟩ := h.exists_dist_disc hz
  have hfar' : ∀ n, ∀ w ∈ ball z δ, δ ≤ ‖w - discCentre g ξ (e n)‖ - r n := fun n w hw ↦ by
    simpa only [he] using hfar (e n) (hzd n) w hw
  refine (Complex.differentiableOn_tsum_of_summable_norm (U := ball z δ)
    ((h.summable_r.mul_left M).div_const δ) (fun n ↦ ?_) isOpen_ball fun n w hw ↦ ?_
    ).differentiableAt (ball_mem_nhds _ hδ)
  · refine (hp.diff (e n)).mono fun w hw hc ↦ ?_
    have : ‖w - discCentre g ξ (e n)‖ ≤ r n := by
      simpa only [he] using mem_closedBall_iff_norm.1 hc
    linarith [hfar' n w hw]
  · have := hp.norm_le h (i := e n) (w := w) hδ (by simpa only [he] using hfar' n w hw)
    simpa only [he] using this

/-- There is a function `h₁`, analytic in the right half-plane, that is `k - ∑ p i` off the discs.
-/
private lemma SingularParts.exists_regular (hp : SingularParts g ξ r k M p)
    (h : DiscData g b ξ r)
    (hk : DifferentiableOn ℂ k ({z : ℂ | 0 < z.re} \ (discsAbove g ξ r ∪ discsBelow g ξ r))) :
    ∃ h₁ : ℂ → ℂ, DifferentiableOn ℂ h₁ {z : ℂ | 0 < z.re} ∧
      ∀ z, (∀ i, z ∉ disc g ξ r i) → h₁ z = k z - ∑' i, p i z := by
  classical
  choose U q hUo hsub huniq hq hkq using hp.regular
  set h₁ : ℂ → ℂ := fun z ↦ if hz : ∃ i, z ∈ disc g ξ r i then
    q hz.choose z - ∑' j, (if j = hz.choose then 0 else p j z) else k z - ∑' i, p i z with hh₁
  have hoff : ∀ z, (∀ i, z ∉ disc g ξ r i) → h₁ z = k z - ∑' i, p i z := fun z hz ↦
    dite_eq_right (not_exists.2 hz)
  refine ⟨h₁, fun z hz ↦ DifferentiableAt.differentiableWithinAt ?_, hoff⟩
  have hz0 : z ≠ 0 := by
    rintro rfl
    exact lt_irrefl (0 : ℝ) hz
  obtain ⟨δ, hδ, hfar⟩ := h.exists_dist_disc hz0
  by_cases hmem : ∃ i, z ∈ disc g ξ r i
  · obtain ⟨i, hi⟩ := hmem
    have huz : ∀ j, z ∈ disc g ξ r j → j = i := huniq i z (hsub i hi)
    have hfar' : ∀ j, j ≠ i → ∀ w ∈ ball z δ,
        δ ≤ ‖w - discCentre g ξ j‖ - r (Sum.elim id id j) := fun j hj ↦
      hfar j fun hc ↦ hj (huz j hc)
    have heq : ∀ w ∈ U i ∩ ball z δ, h₁ w = q i w - ∑' j, if j ≠ i then p j w else 0 := by
      rintro w ⟨hwU, hwb⟩
      simp only [ite_not]
      by_cases hwd : w ∈ disc g ξ r i
      · have hex : ∃ j, w ∈ disc g ξ r j := ⟨i, hwd⟩
        have hc : hex.choose = i := huniq i w hwU _ hex.choose_spec
        simp only [hh₁, dite_eq_left hex, hc]
      · have hwn : ∀ j, w ∉ disc g ξ r j := fun j hj ↦ hwd (huniq i w hwU j hj ▸ hj)
        have hs : Summable fun j ↦ p j w := by
          refine Summable.of_norm_bounded (g := fun j ↦ M * r (Sum.elim id id j) / δ +
            if j = i then ‖p i w‖ else 0) ((h.summable_bound M δ).add
            (hasSum_ite_eq i ‖p i w‖).summable) fun j ↦ ?_
          split_ifs with hj
          · subst hj
            exact le_add_of_nonneg_left
              (div_nonneg (mul_nonneg hp.M_nonneg (h.r_pos _).le) hδ.le)
          · rw [add_zero]
            exact hp.norm_le h hδ (hfar' j hj w hwb)
        rw [hoff w hwn, hkq i w hwU hwd, hs.tsum_eq_add_tsum_ite i]
        ring
    have hd := ((hq i).mono inter_subset_left).sub
      (hp.differentiableOn_tsum h (· ≠ i) ((hUo i).inter isOpen_ball) hδ
        fun j hj w hw ↦ hfar' j hj w hw.2)
    have hnhds : U i ∩ ball z δ ∈ 𝓝 z :=
      inter_mem ((hUo i).mem_nhds (hsub i hi)) (ball_mem_nhds _ hδ)
    exact (hd.differentiableAt hnhds).congr_of_eventuallyEq (eventually_of_mem hnhds heq)
  · have hzd : ∀ i, z ∉ disc g ξ r i := not_exists.1 hmem
    set V : Set ℂ := ball z δ ∩ {w | 0 < w.re}
    have hVo : IsOpen V := isOpen_ball.inter (isOpen_lt continuous_const continuous_re)
    have hVd : ∀ w ∈ V, ∀ i, w ∉ disc g ξ r i := by
      intro w hw i hc
      linarith [hfar i (hzd i) w hw.1, show ‖w - discCentre g ξ i‖ ≤ r (Sum.elim id id i) from
        mem_closedBall_iff_norm.1 hc]
    have hVS : V ⊆ {z : ℂ | 0 < z.re} \ (discsAbove g ξ r ∪ discsBelow g ξ r) := by
      refine fun w hw ↦ ⟨hw.2, fun hS ↦ ?_⟩
      rw [← iUnion_disc] at hS
      obtain ⟨j, hj⟩ := mem_iUnion.1 hS
      exact hVd w hw j hj
    have hd := (hk.mono hVS).sub (hp.differentiableOn_tsum h (fun _ ↦ True) hVo hδ
      fun i _ w hw ↦ hfar i (hzd i) w hw.1)
    have hnhds : V ∈ 𝓝 z := hVo.mem_nhds ⟨mem_ball_self hδ, hz⟩
    refine (hd.differentiableAt hnhds).congr_of_eventuallyEq (eventually_of_mem hnhds fun w hw ↦ ?_)
    simpa using hoff w (hVd w hw)

/-- `ξ_{n+1} + r_{n+1}`, the left end of the gap between the `n`-th and the `(n+1)`-st disc. -/
private def gapLeft (ξ r : ℕ → ℝ) (n : ℕ) : ℝ := ξ (n + 1) + r (n + 1)

private lemma DiscData.gap (h : DiscData g b ξ r) (n : ℕ) : gapLeft ξ r n < ξ n - r n := by
  unfold gapLeft
  linarith [h.r_lt_next n, h.r_lt_prev n]

private lemma DiscData.gapLeft_pos (h : DiscData g b ξ r) (n : ℕ) : 0 < gapLeft ξ r n :=
  add_pos (h.ξ_pos _) (h.r_pos _)

private lemma DiscData.tendsto_gapLeft (h : DiscData g b ξ r) :
    Tendsto (gapLeft ξ r) atTop (𝓝 0) :=
  h.tendsto_add_r.comp (tendsto_add_atTop_nat 1)

/-- The discs with index `≤ n` are on the right of the gap, the others on its left. -/
private lemma DiscData.gap_side (h : DiscData g b ξ r) (n : ℕ) (i : ℕ ⊕ ℕ) :
    (Sum.elim id id i ≤ n → ξ n - r n ≤ (discCentre g ξ i).re - r (Sum.elim id id i)) ∧
    (n < Sum.elim id id i → (discCentre g ξ i).re + r (Sum.elim id id i) ≤ gapLeft ξ r n) := by
  rw [discCentre_re]
  exact ⟨fun hi ↦ h.antitone_sub_r hi, fun hi ↦ h.antitone_add_r (Nat.succ_le_of_lt hi)⟩

/-- The singular parts of the discs on the left of the gap are uniformly small on its right. -/
private lemma DiscData.gap_dist_tail (h : DiscData g b ξ r) {n : ℕ} {i : ℕ ⊕ ℕ}
    (hi : n < Sum.elim id id i) (w : ℂ) :
    w.re - gapLeft ξ r n ≤ ‖w - discCentre g ξ i‖ - r (Sum.elim id id i) := by
  have h1 := (h.gap_side n i).2 hi
  have h2 := re_le_norm (w - discCentre g ξ i)
  rw [sub_re] at h2
  linarith

/-- The singular parts of the discs on the right of the gap are uniformly small on its left. -/
private lemma DiscData.gap_dist_head (h : DiscData g b ξ r) {n : ℕ} {i : ℕ ⊕ ℕ}
    (hi : Sum.elim id id i ≤ n) (w : ℂ) :
    ξ n - r n - w.re ≤ ‖w - discCentre g ξ i‖ - r (Sum.elim id id i) := by
  have h1 := (h.gap_side n i).1 hi
  have h2 := re_le_norm (discCentre g ξ i - w)
  rw [sub_re, norm_sub_rev] at h2
  linarith

/-- Far from the origin, `|p_i(z)| ≤ 2 M r_i / |z|`. -/
private lemma SingularParts.norm_le_far (hp : SingularParts g ξ r k M p) (h : DiscData g b ξ r)
    {z : ℂ} (hz : 6 * b + 1 ≤ ‖z‖) (i : ℕ ⊕ ℕ) :
    z ∉ disc g ξ r i ∧ ‖p i z‖ ≤ 4 * M * r (Sum.elim id id i) / (1 + ‖z‖) := by
  have h1 := h.norm_discCentre_add_le i
  have h2 : ξ (Sum.elim id id i) ≤ b := (h.mem_Ioc _).2
  have hb : 0 < b := (h.ξ_pos 0).trans_le (h.mem_Ioc 0).2
  have h3 : (1 + ‖z‖) / 4 ≤ ‖z - discCentre g ξ i‖ - r (Sum.elim id id i) := by
    linarith [norm_sub_norm_le z (discCentre g ξ i)]
  have h4 : 0 < (1 + ‖z‖) / 4 := by positivity
  refine ⟨fun hc ↦ ?_, (hp.norm_le h h4 h3).trans_eq (by field_simp)⟩
  linarith [show ‖z - discCentre g ξ i‖ ≤ r (Sum.elim id id i) from
    mem_closedBall_iff_norm.1 hc]

/-- The sum of the singular parts of one family is bounded away from the sector that contains its
discs, and at infinity. -/
private lemma SingularParts.exists_bound_side (hp : SingularParts g ξ r k M p)
    (h : DiscData g b ξ r) (e : ℕ → ℕ ⊕ ℕ) (he : ∀ n, Sum.elim id id (e n) = n) (A : Set ℂ)
    {c : ℝ} (hc : 0 < c)
    (hA : ∀ n, ∀ z ∈ A, c * g (ξ n) ≤ ‖z - discCentre g ξ (e n)‖ - r n) :
    ∃ C : ℝ, ∀ z : ℂ, z ∈ A ∨ 6 * b + 1 ≤ ‖z‖ →
      ‖(1 + z) * ∑' n, p (e n) z‖ ≤ C := by
  have hb : 0 < b := (h.ξ_pos 0).trans_le (h.mem_Ioc 0).2
  have hM := hp.M_nonneg
  set C₁ : ℝ := (6 * b + 2) * ∑' n, M / c * (r n / g (ξ n))
  set C₂ : ℝ := ∑' n, 4 * M * r n
  have hC₁0 : 0 ≤ C₁ := mul_nonneg (by linarith) (tsum_nonneg fun n ↦
    mul_nonneg (div_nonneg hM hc.le) (div_nonneg (h.r_pos n).le (h.gξ_pos n).le))
  have hC₂0 : 0 ≤ C₂ := tsum_nonneg fun n ↦ mul_nonneg (by positivity) (h.r_pos n).le
  have hnorm : ∀ z : ℂ, ‖1 + z‖ ≤ 1 + ‖z‖ := fun z ↦ by
    simpa using norm_add_le 1 z
  refine ⟨C₁ + C₂, fun z hz ↦ ?_⟩
  rw [norm_mul]
  by_cases hfar : 6 * b + 1 ≤ ‖z‖
  · have h1 : ‖∑' n, p (e n) z‖ ≤ C₂ / (1 + ‖z‖) := by
      refine tsum_of_norm_bounded
        ((h.summable_r.mul_left (4 * M)).hasSum.div_const (1 + ‖z‖)) fun n ↦ ?_
      simpa only [he] using (hp.norm_le_far h hfar (e n)).2
    refine (mul_le_mul (hnorm z) h1 (norm_nonneg _) (by positivity)).trans ?_
    rw [mul_div_cancel₀ _ (by positivity)]
    linarith
  · have hzA : z ∈ A := hz.resolve_right hfar
    have h1 : ‖∑' n, p (e n) z‖ ≤ ∑' n, M / c * (r n / g (ξ n)) := by
      refine tsum_of_norm_bounded (h.summable.mul_left (M / c)).hasSum fun n ↦ ?_
      have h2 := hp.norm_le h (i := e n) (w := z) (mul_pos hc (h.gξ_pos n))
        (by simpa only [he] using hA n z hzA)
      rw [he] at h2
      refine h2.trans_eq ?_
      have := (h.gξ_pos n).ne'
      field_simp
    have h3 : ‖1 + z‖ ≤ 6 * b + 2 := (hnorm z).trans (by linarith)
    refine (mul_le_mul h3 h1 (norm_nonneg _) (by linarith)).trans ?_
    linarith

end Parts

/-- A function that is `O(1/|z|)` near `0 < y`: integrability of its Cauchy kernel on a line. -/
private lemma integrable_cauchy_line {φ : ℝ → ℂ} {e M : ℝ} {ζ : ℂ} (hζ : e < ζ.re)
    (hφ : Continuous φ) (hM : ∀ y, ‖φ y‖ ≤ M / (1 + |y|)) :
    Integrable fun y : ℝ ↦ φ y * I / ((e + y * I) - ζ) := by
  set s : ℝ := ζ.re - e
  have hs0 : 0 < s := sub_pos.2 hζ
  set A : ℝ := (1 + |ζ.im| + s) / s with hA
  have hA0 : 0 < A := div_pos (by positivity) hs0
  have hM0 : 0 ≤ M := by
    have := (norm_nonneg _).trans (hM 0)
    simpa using this
  have hden : ∀ y : ℝ, (1 + |y|) / A ≤ ‖(e : ℂ) + y * I - ζ‖ := by
    intro y
    have h1 : s ≤ ‖(e : ℂ) + y * I - ζ‖ := by
      refine le_trans ?_ (abs_re_le_norm _)
      simp only [sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero]
      rw [abs_sub_comm]
      exact le_abs_self _
    have h2 : |y - ζ.im| ≤ ‖(e : ℂ) + y * I - ζ‖ := by
      refine le_trans ?_ (abs_im_le_norm _)
      simp
    have h3 : |y| ≤ |y - ζ.im| + |ζ.im| := by simpa using abs_add_le (y - ζ.im) ζ.im
    rw [hA, div_div_eq_mul_div, div_le_iff₀ (by positivity)]
    have h4 : (1 + |ζ.im|) * s ≤ (1 + |ζ.im|) * ‖(e : ℂ) + y * I - ζ‖ :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h5 : |y - ζ.im| * s ≤ ‖(e : ℂ) + y * I - ζ‖ * s :=
      mul_le_mul_of_nonneg_right h2 hs0.le
    have h6 := mul_le_mul_of_nonneg_right h3 hs0.le
    nlinarith
  have hne : ∀ y : ℝ, (e : ℂ) + y * I - ζ ≠ 0 := fun y ↦
    norm_pos_iff.1 ((div_pos (by positivity) hA0).trans_le (hden y))
  refine (integrable_inv_one_add_sq.const_mul (M * A)).mono'
    ((hφ.mul continuous_const).div (by fun_prop) hne).aestronglyMeasurable
    (ae_of_all _ fun y ↦ ?_)
  rw [norm_div, norm_mul, norm_I, mul_one]
  refine (div_le_div₀ (by positivity) (hM y) (div_pos (by positivity) hA0) (hden y)).trans ?_
  have hsq : 1 + y ^ 2 ≤ (1 + |y|) ^ 2 := by nlinarith [sq_abs y, abs_nonneg y]
  calc M / (1 + |y|) / ((1 + |y|) / A) = M * A * ((1 + |y|) ^ 2)⁻¹ := by field_simp
    _ ≤ M * A * (1 + y ^ 2)⁻¹ := by gcongr

private lemma half_one_add_norm_le {z : ℂ} (hz : 0 ≤ z.re) : (1 + ‖z‖) / 2 ≤ ‖1 + z‖ := by
  have h1 : (1 : ℝ) ≤ ‖1 + z‖ := by
    refine le_trans ?_ (re_le_norm _)
    simpa using hz
  have h2 : ‖z‖ ≤ ‖1 + z‖ := by
    rw [norm_def, norm_def]
    refine Real.sqrt_le_sqrt ?_
    simp only [normSq_apply, add_re, one_re, add_im, one_im, zero_add]
    nlinarith
  linarith

private lemma DiscData.gap_notMem (h : DiscData g b ξ r) {n : ℕ} {z : ℂ}
    (h1 : gapLeft ξ r n < z.re) (h2 : z.re < ξ n - r n) (i : ℕ ⊕ ℕ) : z ∉ disc g ξ r i := by
  intro hc
  have hc' : ‖z - discCentre g ξ i‖ ≤ r (Sum.elim id id i) := mem_closedBall_iff_norm.1 hc
  rcases le_or_gt (Sum.elim id id i) n with hi | hi
  · linarith [h.gap_dist_head (g := g) hi z]
  · linarith [h.gap_dist_tail (g := g) hi z]

section Formula

variable {k h₁ : ℂ → ℂ} {M : ℝ} {p : ℕ ⊕ ℕ → ℂ → ℂ}

/-- The indices of the discs `B_m`, `B̄_m` with `m ≤ n`. -/
private def headIdx (n : ℕ) : Finset (ℕ ⊕ ℕ) :=
  (Finset.range (n + 1)).disjSum (Finset.range (n + 1))

private lemma mem_headIdx {n : ℕ} {i : ℕ ⊕ ℕ} : i ∈ headIdx n ↔ Sum.elim id id i ≤ n := by
  cases i <;> simp [headIdx]

private lemma notMem_discs {z : ℂ} (hzd : ∀ i, z ∉ disc g ξ r i) :
    z ∉ discsAbove g ξ r ∪ discsBelow g ξ r := fun hS ↦ by
  rw [← iUnion_disc] at hS
  obtain ⟨j, hj⟩ := mem_iUnion.1 hS
  exact hzd j hj

/-- Off the discs, `h₁` plus the tail is `k` minus the first singular parts. -/
private lemma SingularParts.add_tail_eq_sub_sum (hp : SingularParts g ξ r k M p)
    (h : DiscData g b ξ r) (hoff : ∀ z, (∀ i, z ∉ disc g ξ r i) → h₁ z = k z - ∑' i, p i z)
    (n : ℕ) {z : ℂ} (hz : 0 < z.re) (hzd : ∀ i, z ∉ disc g ξ r i) :
    h₁ z + (∑' i, if n < Sum.elim id id i then p i z else 0) = k z - ∑ i ∈ headIdx n, p i z := by
  have hz0 : z ≠ 0 := by
    rintro rfl
    exact lt_irrefl (0 : ℝ) hz
  have hs := hp.summable_at h hz0 hzd
  have hsF : HasSum (fun i ↦ if i ∈ headIdx n then p i z else 0) (∑ i ∈ headIdx n, p i z) := by
    rw [← Finset.sum_congr rfl fun i (hi : i ∈ headIdx n) ↦ ite_eq_left (e := (0 : ℂ)) hi]
    exact hasSum_sum_of_ne_finset_zero fun i hi ↦ ite_eq_right hi
  have htail : (∑' i, if n < Sum.elim id id i then p i z else 0) =
      (∑' i, p i z) - ∑ i ∈ headIdx n, p i z := by
    rw [← (hs.hasSum.sub hsF).tsum_eq]
    refine tsum_congr fun i ↦ ?_
    by_cases hi : i ∈ headIdx n
    · rw [ite_eq_left hi, sub_self, ite_eq_right (mem_headIdx.1 hi).not_gt]
    · rw [ite_eq_right hi, sub_zero, ite_eq_left (not_le.1 fun hc ↦ hi (mem_headIdx.2 hc))]
  rw [hoff z hzd, htail]
  ring

private lemma norm_le_two_div (hM : 0 ≤ M)
    (hkM : ∀ z ∈ {z : ℂ | 0 < z.re} \ (discsAbove g ξ r ∪ discsBelow g ξ r),
      ‖k z‖ ≤ M / ‖1 + z‖)
    {z : ℂ} (hz : 0 < z.re) (hzd : ∀ i, z ∉ disc g ξ r i) : ‖k z‖ ≤ 2 * M / (1 + ‖z‖) := by
  refine (hkM z ⟨hz, notMem_discs hzd⟩).trans ?_
  refine (div_le_div_of_nonneg_left hM (by positivity) (half_one_add_norm_le hz.le)).trans_eq ?_
  field_simp

/-- `h₁` plus the tail is `O(1/|z|)` to the right of the left end of the gap. -/
private lemma SingularParts.exists_norm_add_tail_le (hp : SingularParts g ξ r k M p)
    (h : DiscData g b ξ r)
    (hkM : ∀ z ∈ {z : ℂ | 0 < z.re} \ (discsAbove g ξ r ∪ discsBelow g ξ r),
      ‖k z‖ ≤ M / ‖1 + z‖)
    (hoff : ∀ z, (∀ i, z ∉ disc g ξ r i) → h₁ z = k z - ∑' i, p i z) (n : ℕ) {e₁ e' : ℝ}
    (h1 : 0 < e₁) (h2 : e₁ < e')
    (hD : DifferentiableOn ℂ
      (fun z ↦ h₁ z + ∑' i, if n < Sum.elim id id i then p i z else 0) {z | e₁ < z.re}) :
    ∃ N, ∀ z : ℂ, e' < z.re →
      ‖h₁ z + ∑' i, if n < Sum.elim id id i then p i z else 0‖ ≤ N / (1 + ‖z‖) := by
  have : 0 < b := (h.ξ_pos 0).trans_le (h.mem_Ioc 0).2
  have hM := hp.M_nonneg
  set K : Set ℂ := closedBall 0 (6 * b + 1) ∩ {z | e' ≤ z.re}
  have hKc : IsCompact K :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_re)
  obtain ⟨B, hB⟩ := hKc.exists_bound_of_continuousOn
    (hD.continuousOn.mono fun z hz ↦ h2.trans_le hz.2)
  set N₁ : ℝ := 2 * M + 4 * M * ∑' i : ℕ ⊕ ℕ, r (Sum.elim id id i) with hN₁
  refine ⟨max N₁ (|B| * (6 * b + 2)), fun z hz ↦ ?_⟩
  have hz0 : 0 < z.re := by linarith
  by_cases hfar : 6 * b + 1 ≤ ‖z‖
  · have hzd : ∀ i, z ∉ disc g ξ r i := fun i ↦ (hp.norm_le_far h hfar i).1
    refine le_trans ?_ (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
    rw [hp.add_tail_eq_sub_sum h hoff n hz0 hzd, hN₁, add_div]
    refine (norm_sub_le _ _).trans (add_le_add (norm_le_two_div hM hkM hz0 hzd) ?_)
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ ↦ (hp.norm_le_far h hfar i).2).trans ?_
    rw [← Finset.sum_div, ← Finset.mul_sum]
    gcongr
    exact h.summable_radius.sum_le_tsum _ fun i _ ↦ (h.r_pos _).le
  · refine le_trans ?_ (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))
    rw [le_div_iff₀ (by positivity)]
    have hzK : z ∈ K := ⟨mem_closedBall_zero_iff.2 (not_le.1 hfar).le, hz.le⟩
    exact mul_le_mul ((hB z hzK).trans (le_abs_self B)) (by linarith [not_le.1 hfar])
      (by positivity) (abs_nonneg B)

/-- The Cauchy integral of `k` over a line in a gap converges. -/
private lemma integrable_line_of_gap (h : DiscData g b ξ r) (hM : 0 ≤ M)
    (hk : DifferentiableOn ℂ k ({z : ℂ | 0 < z.re} \ (discsAbove g ξ r ∪ discsBelow g ξ r)))
    (hkM : ∀ z ∈ {z : ℂ | 0 < z.re} \ (discsAbove g ξ r ∪ discsBelow g ξ r),
      ‖k z‖ ≤ M / ‖1 + z‖)
    {e : ℝ} (he : 0 < e) (hline : ∀ y : ℝ, ∀ i, (e : ℂ) + y * I ∉ disc g ξ r i) {ζ : ℂ}
    (hζ : e < ζ.re) : Integrable fun y : ℝ ↦ k (e + y * I) * I / ((e + y * I) - ζ) := by
  have hlre : ∀ y : ℝ, 0 < ((e : ℂ) + y * I).re := fun y ↦ by simpa using he
  have hcline : Continuous fun y : ℝ ↦ (e : ℂ) + y * I := by fun_prop
  refine integrable_cauchy_line (M := 2 * M) hζ ?_ fun y ↦ ?_
  · refine continuous_iff_continuousAt.2 fun y ↦ ?_
    have hopen : IsOpen ({z : ℂ | 0 < z.re} \ closure (discsAbove g ξ r ∪ discsBelow g ξ r)) :=
      (isOpen_lt continuous_const continuous_re).sdiff isClosed_closure
    have hmem : (e : ℂ) + y * I ∈
        {z : ℂ | 0 < z.re} \ closure (discsAbove g ξ r ∪ discsBelow g ξ r) := by
      refine ⟨hlre y, fun hc ↦ ?_⟩
      obtain ⟨F₁, hF₁, hS₁⟩ := h.isRelClosed_discsAbove
      obtain ⟨F₂, hF₂, hS₂⟩ := h.isRelClosed_discsBelow
      have hsub : discsAbove g ξ r ∪ discsBelow g ξ r ⊆ F₁ ∪ F₂ := by
        rw [hS₁, hS₂]
        exact union_subset_union inter_subset_right inter_subset_right
      refine notMem_discs (hline y) ?_
      rcases closure_minimal hsub (hF₁.union hF₂) hc with h' | h'
      · exact Or.inl (hS₁ ▸ ⟨hlre y, h'⟩)
      · exact Or.inr (hS₂ ▸ ⟨hlre y, h'⟩)
    exact ((hk.mono (sdiff_subset_sdiff_right subset_closure)).differentiableAt
      (hopen.mem_nhds hmem)).continuousAt.comp (f := fun y : ℝ ↦ (e : ℂ) + y * I)
      hcline.continuousAt
  · have hy : |y| ≤ ‖(e : ℂ) + y * I‖ := by simpa using abs_im_le_norm ((e : ℂ) + y * I)
    exact (norm_le_two_div hM hkM (hlre y) (hline y)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith))

/-- The Cauchy integral of `p_i` over a line in the gap on the left of its disc vanishes. -/
private lemma SingularParts.integral_line_eq_zero (hp : SingularParts g ξ r k M p)
    (h : DiscData g b ξ r) {n : ℕ} {i : ℕ ⊕ ℕ} (hi : Sum.elim id id i ≤ n) {e : ℝ}
    (he' : e < ξ n - r n) {ζ : ℂ} (hζ : e < ζ.re) :
    Integrable (fun y : ℝ ↦ p i (e + y * I) * I / ((e + y * I) - ζ)) ∧
      ∫ y : ℝ, p i (e + y * I) * I / ((e + y * I) - ζ) = 0 := by
  have hb : 0 < b := (h.ξ_pos 0).trans_le (h.mem_Ioc 0).2
  have hM := hp.M_nonneg
  set e'' : ℝ := (e + (ξ n - r n)) / 2 with he''_def
  have h4 : e < e'' := by linarith
  have h5 : e'' < ξ n - r n := by linarith
  have hfar' : ∀ z : ℂ, z.re < e'' →
      ξ n - r n - e'' ≤ ‖z - discCentre g ξ i‖ - r (Sum.elim id id i) := fun z hz ↦ by
    linarith [h.gap_dist_head (g := g) hi z]
  have hout : ∀ z : ℂ, z.re < e'' → z ∉ disc g ξ r i := fun z hz hc ↦ by
    linarith [hfar' z hz, show ‖z - discCentre g ξ i‖ ≤ r (Sum.elim id id i) from
      mem_closedBall_iff_norm.1 hc]
  have hri := (h.r_pos (Sum.elim id id i)).le
  set Ni : ℝ := 4 * M * r (Sum.elim id id i) +
    M * r (Sum.elim id id i) / (ξ n - r n - e'') * (6 * b + 2)
  have hNb : ∀ z : ℂ, z.re < e'' → ‖p i z‖ ≤ Ni / (1 + ‖z‖) := by
    intro z hz
    have hd : 0 < ξ n - r n - e'' := sub_pos.2 h5
    have hA : 0 ≤ 4 * M * r (Sum.elim id id i) := mul_nonneg (by positivity) hri
    have hB : 0 ≤ M * r (Sum.elim id id i) / (ξ n - r n - e'') :=
      div_nonneg (mul_nonneg hM hri) hd.le
    by_cases hfar : 6 * b + 1 ≤ ‖z‖
    · refine (hp.norm_le_far h hfar i).2.trans (div_le_div_of_nonneg_right ?_ (by positivity))
      exact le_add_of_nonneg_right (mul_nonneg hB (by positivity))
    · rw [le_div_iff₀ (by positivity)]
      refine (mul_le_mul (hp.norm_le h hd (hfar' z hz))
        (show 1 + ‖z‖ ≤ 6 * b + 2 by linarith [not_le.1 hfar]) (by positivity) hB).trans ?_
      exact le_add_of_nonneg_left hA
  have hpd : DifferentiableOn ℂ (p i) {z | z.re < e''} := (hp.diff i).mono hout
  have hcline : Continuous fun y : ℝ ↦ (e : ℂ) + y * I := by fun_prop
  refine ⟨integrable_cauchy_line (M := Ni) hζ ?_ fun y ↦ ?_,
    integral_verticalLine_eq_zero h4 hpd hNb hζ⟩
  · exact hpd.continuousOn.comp_continuous hcline fun y ↦ by simpa using h4
  · have h6 : ((e : ℂ) + y * I).re < e'' := by simpa using h4
    have h7 := hNb _ h6
    have h8 : 0 ≤ Ni := by
      have := (norm_nonneg _).trans h7
      exact (div_nonneg_iff.1 this).elim (·.1) fun h ↦ absurd h.2 (not_le.2 (by positivity))
    have hy : |y| ≤ ‖(e : ℂ) + y * I‖ := by simpa using abs_im_le_norm ((e : ℂ) + y * I)
    exact h7.trans (div_le_div_of_nonneg_left h8 (by positivity) (by linarith))

/-- The representation of the regular part by the integral of `k` over a line in the `n`-th gap. -/
private lemma SingularParts.regular_add_tail_eq (hp : SingularParts g ξ r k M p)
    (h : DiscData g b ξ r)
    (hk : DifferentiableOn ℂ k ({z : ℂ | 0 < z.re} \ (discsAbove g ξ r ∪ discsBelow g ξ r)))
    (hkM : ∀ z ∈ {z : ℂ | 0 < z.re} \ (discsAbove g ξ r ∪ discsBelow g ξ r),
      ‖k z‖ ≤ M / ‖1 + z‖)
    (hh₁ : DifferentiableOn ℂ h₁ {z : ℂ | 0 < z.re})
    (hoff : ∀ z, (∀ i, z ∉ disc g ξ r i) → h₁ z = k z - ∑' i, p i z) (n : ℕ) {e : ℝ}
    (he : gapLeft ξ r n < e) (he' : e < ξ n - r n) {ζ : ℂ} (hζ : e < ζ.re) :
    h₁ ζ + (∑' i, if n < Sum.elim id id i then p i ζ else 0) =
      -(2 * π * I)⁻¹ * ∫ y : ℝ, k (e + y * I) * I / ((e + y * I) - ζ) := by
  have hlo := h.gapLeft_pos n
  set lo := gapLeft ξ r n
  set gn : ℂ → ℂ := fun z ↦ h₁ z + ∑' i, if n < Sum.elim id id i then p i z else 0 with hgn
  set e' : ℝ := (lo + e) / 2 with he'_def
  set e₁ : ℝ := (lo + e') / 2 with he₁_def
  have h1 : lo < e₁ := by linarith
  have h2 : e₁ < e' := by linarith
  have h3 : e' < e := by linarith
  have hD : DifferentiableOn ℂ gn {z | e₁ < z.re} := by
    have hsub : {z : ℂ | e₁ < z.re} ⊆ {z : ℂ | 0 < z.re} := fun z (hz : e₁ < z.re) ↦
      (by linarith : (0 : ℝ) < z.re)
    refine (hh₁.mono hsub).add
      (hp.differentiableOn_tsum h (fun i ↦ n < Sum.elim id id i)
        (isOpen_lt continuous_const continuous_re) (sub_pos.2 h1) fun i hi w hw ↦ ?_)
    have hw' : e₁ < w.re := hw
    linarith [h.gap_dist_tail (g := g) hi w]
  obtain ⟨N, hN⟩ := hp.exists_norm_add_tail_le h hkM hoff n (hlo.trans h1) h2 hD
  have hform := eq_integral_verticalLine h3 (hD.mono fun z (hz : e' < z.re) ↦ h2.trans hz) hN hζ
  have hline : ∀ y : ℝ, ∀ i, (e : ℂ) + y * I ∉ disc g ξ r i := fun y ↦
    h.gap_notMem (n := n) (by simpa using he) (by simpa using he')
  have hkint := integrable_line_of_gap h hp.M_nonneg hk hkM (hlo.trans he) hline hζ
  have hpart : ∀ i ∈ headIdx n,
      Integrable (fun y : ℝ ↦ p i (e + y * I) * I / ((e + y * I) - ζ)) ∧
        ∫ y : ℝ, p i (e + y * I) * I / ((e + y * I) - ζ) = 0 := fun i hi ↦
    hp.integral_line_eq_zero h (mem_headIdx.1 hi) he' hζ
  have hsum : ∫ y : ℝ, gn (e + y * I) * I / ((e + y * I) - ζ) =
      ∫ y : ℝ, k (e + y * I) * I / ((e + y * I) - ζ) := by
    have : (fun y : ℝ ↦ gn (e + y * I) * I / ((e + y * I) - ζ)) = fun y : ℝ ↦
        k (e + y * I) * I / ((e + y * I) - ζ) -
          ∑ i ∈ headIdx n, p i (e + y * I) * I / ((e + y * I) - ζ) := by
      funext y
      simp only [hgn]
      rw [hp.add_tail_eq_sub_sum h hoff n (by simpa using hlo.trans he) (hline y), sub_mul,
        sub_div, Finset.sum_mul, Finset.sum_div]
    rw [this, integral_sub hkint (integrable_finsetSum _ fun i hi ↦ (hpart i hi).1),
      integral_finsetSum _ fun i hi ↦ (hpart i hi).1,
      Finset.sum_eq_zero fun i hi ↦ (hpart i hi).2, sub_zero]
  rw [← hsum]
  exact hform

/-- **The growth of the regular part**: it is `O(log(1 / Re ζ))` in bounded parts of the right
half-plane. -/
private lemma SingularParts.exists_log_bound (hp : SingularParts g ξ r k M p)
    (h : DiscData g b ξ r)
    (hk : DifferentiableOn ℂ k ({z : ℂ | 0 < z.re} \ (discsAbove g ξ r ∪ discsBelow g ξ r)))
    (hkM : ∀ z ∈ {z : ℂ | 0 < z.re} \ (discsAbove g ξ r ∪ discsBelow g ξ r),
      ‖k z‖ ≤ M / ‖1 + z‖)
    (hh₁ : DifferentiableOn ℂ h₁ {z : ℂ | 0 < z.re})
    (hoff : ∀ z, (∀ i, z ∉ disc g ξ r i) → h₁ z = k z - ∑' i, p i z) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ζ : ℂ, 0 < ζ.re → ‖ζ‖ ≤ R → ‖h₁ ζ‖ ≤ C * (1 + |Real.log ζ.re|) := by
  obtain ⟨C, hC⟩ := exists_norm_integral_verticalLine_le R
  refine ⟨|‖(2 * π * I : ℂ)⁻¹‖ * (C * M)|, abs_nonneg _, fun ζ hζ hζR ↦ ?_⟩
  set e : ℕ → ℝ := fun n ↦ (gapLeft ξ r n + (ξ n - r n)) / 2 with he
  have he1 : ∀ n, gapLeft ξ r n < e n := fun n ↦ by
    simp only [he]
    linarith [h.gap n]
  have he2 : ∀ n, e n < ξ n - r n := fun n ↦ by
    simp only [he]
    linarith [h.gap n]
  have he0 : Tendsto e atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ ξ n - r n) atTop (𝓝 0) := by
      simpa using h.tendsto_zero.sub h.summable_r.tendsto_atTop_zero
    have := (h.tendsto_gapLeft.add h1).div_const 2
    rwa [add_zero, zero_div] at this
  set tail : ℕ → ℂ := fun n ↦ ∑' i, if n < Sum.elim id id i then p i ζ else 0
  have htail0 : Tendsto tail atTop (𝓝 0) := by
    have hbound : ∀ᶠ n in atTop, ∀ i : ℕ ⊕ ℕ,
        ‖if n < Sum.elim id id i then p i ζ else 0‖ ≤
          M * r (Sum.elim id id i) / (ζ.re / 2) := by
      filter_upwards [h.tendsto_gapLeft.eventually_le_const (half_pos hζ)] with n hn i
      split_ifs with hi
      · refine hp.norm_le h (half_pos hζ) ?_
        linarith [h.gap_dist_tail (g := g) hi ζ]
      · rw [norm_zero]
        exact div_nonneg (mul_nonneg hp.M_nonneg (h.r_pos _).le) (half_pos hζ).le
    have := tendsto_tsum_of_dominated_convergence (g := fun _ : ℕ ⊕ ℕ ↦ (0 : ℂ))
      (h.summable_bound M (ζ.re / 2)) (fun i ↦ ?_) hbound
    · rwa [tsum_zero] at this
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (Sum.elim id id i)] with n hn
      rw [ite_eq_right hn.not_gt]
  have hlhs : Tendsto (fun n ↦ ‖h₁ ζ + tail n‖) atTop (𝓝 ‖h₁ ζ‖) := by
    simpa using (tendsto_const_nhds.add htail0).norm
  have hrhs : Tendsto (fun n ↦ |‖(2 * π * I : ℂ)⁻¹‖ * (C * M)| *
      (1 + |Real.log (ζ.re - e n)|)) atTop
      (𝓝 (|‖(2 * π * I : ℂ)⁻¹‖ * (C * M)| * (1 + |Real.log ζ.re|))) := by
    have h1 : Tendsto (fun n ↦ ζ.re - e n) atTop (𝓝 ζ.re) := by
      simpa using he0.const_sub ζ.re
    exact (((h1.log hζ.ne').abs).const_add 1).const_mul _
  refine le_of_tendsto_of_tendsto hlhs hrhs ?_
  filter_upwards [he0.eventually_lt_const hζ] with n hn
  have hline : ∀ y : ℝ, ‖k (e n + y * I)‖ ≤ M / ‖(1 + e n + y * I : ℂ)‖ := by
    intro y
    rw [add_assoc]
    refine hkM _ ⟨?_, fun hS ↦ ?_⟩
    · simpa using (h.gapLeft_pos n).trans (he1 n)
    · rw [← iUnion_disc] at hS
      obtain ⟨j, hj⟩ := mem_iUnion.1 hS
      exact h.gap_notMem (n := n) (by simpa using he1 n) (by simpa using he2 n) j hj
  rw [hp.regular_add_tail_eq h hk hkM hh₁ hoff n (he1 n) (he2 n) hn, norm_mul, norm_neg]
  refine (mul_le_mul_of_nonneg_left (hC (e n) (fun y ↦ k (e n + y * I)) M ζ
    ((h.gapLeft_pos n).trans (he1 n)).le hp.M_nonneg hline hn hζR) (norm_nonneg _)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)

end Formula

/-- The disc `B_n` lies in the upper sector `A_3⁺`, with a margin. -/
private lemma DiscData.mem_upperSector (h : DiscData g b ξ r) {n : ℕ} {w : ℂ}
    (hw : ‖w - graphPt g (ξ n)‖ < min (g (ξ n)) (ξ n / 2)) : w ∈ upperSector 3 := by
  have hg := h.gξ_pos n
  have hgξ := h.gξ_le n
  have h1 : ‖w - graphPt g (ξ n)‖ < g (ξ n) := hw.trans_le (min_le_left _ _)
  have h2 : ‖w - graphPt g (ξ n)‖ < ξ n / 2 := hw.trans_le (min_le_right _ _)
  have hre := abs_lt.1 ((abs_re_le_norm _).trans_lt h2)
  have him := abs_lt.1 ((abs_im_le_norm _).trans_lt h1)
  rw [sub_re, graphPt_re] at hre
  rw [sub_im, graphPt_im] at him
  refine ⟨by linarith [hre.1], by linarith [him.1], ?_⟩
  have hsq : (w.re - ξ n) ^ 2 + (w.im - g (ξ n)) ^ 2 ≤ (ξ n / 2) ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) h2.le 2
    rw [Complex.sq_norm, normSq_apply] at this
    simp only [sub_re, sub_im, graphPt_re, graphPt_im] at this
    nlinarith
  have h3 : (w.im - g (ξ n)) - 3 * (w.re - ξ n) < 2 * ξ n := by
    refine lt_of_pow_lt_pow_left₀ 2 (by linarith [h.ξ_pos n]) ?_
    nlinarith [sq_nonneg (3 * (w.im - g (ξ n)) + (w.re - ξ n)), pow_pos (h.ξ_pos n) 2]
  linarith

private lemma DiscData.closedBall_subset_upperSector (h : DiscData g b ξ r) (n : ℕ) :
    closedBall (graphPt g (ξ n)) (r n) ⊆ upperSector 3 := fun _ hw ↦
  h.mem_upperSector ((mem_closedBall_iff_norm.1 hw).trans_lt
    (lt_min (h.r_lt n) (h.r_lt_half n)))

/-- **The estimate (41)**: `dist(ζ, B_n) ≥ c g(ξ_n)` for `ζ` outside `A_3⁺`. -/
private lemma DiscData.exists_le_dist (h : DiscData g b ξ r) :
    ∃ c : ℝ, 0 < c ∧ ∀ n, ∀ z ∉ upperSector 3,
      c * g (ξ n) ≤ ‖z - graphPt g (ξ n)‖ - r n := by
  set a : ℕ → ℝ := fun n ↦ (min (g (ξ n)) (ξ n / 2) - r n) / g (ξ n) with ha
  have ha0 : ∀ n, 0 < a n := fun n ↦
    div_pos (sub_pos.2 (lt_min (h.r_lt n) (h.r_lt_half n))) (h.gξ_pos n)
  have hev : ∀ᶠ n in atTop, (1 / 4 : ℝ) ≤ a n := by
    filter_upwards [h.summable.tendsto_atTop_zero.eventually_le_const
      (show (0 : ℝ) < 1 / 4 by norm_num)] with n hn
    have hg := h.gξ_pos n
    rw [div_le_iff₀ hg] at hn
    simp only [ha]
    rw [le_div_iff₀ hg]
    have : g (ξ n) / 2 ≤ min (g (ξ n)) (ξ n / 2) := le_min (by linarith) (by linarith [h.gξ_le n])
    linarith
  obtain ⟨c, hc, hca⟩ := exists_pos_forall_le ha0 (by norm_num) hev
  refine ⟨c, hc, fun n z hz ↦ ?_⟩
  have h1 := mul_le_mul_of_nonneg_right (hca n) (h.gξ_pos n).le
  simp only [ha, div_mul_cancel₀ _ (h.gξ_pos n).ne'] at h1
  have h2 : min (g (ξ n)) (ξ n / 2) ≤ ‖z - graphPt g (ξ n)‖ :=
    not_lt.1 fun hlt ↦ hz (h.mem_upperSector hlt)
  linarith

/-- The distance from `z` to the reflection of `w` is that from the reflection of `z` to `w`. -/
private lemma norm_sub_conj (z w : ℂ) : ‖z - conj w‖ = ‖conj z - w‖ := by
  rw [← norm_conj, map_sub, conj_conj]

private lemma DiscData.discsAbove_subset_upperSector (h : DiscData g b ξ r) :
    discsAbove g ξ r ⊆ upperSector 3 :=
  iUnion_subset fun n ↦ h.closedBall_subset_upperSector n

private lemma DiscData.conj_mem_upperSector (h : DiscData g b ξ r) :
    ∀ z ∈ discsBelow g ξ r, conj z ∈ upperSector 3 := by
  intro z hz
  obtain ⟨n, hn⟩ := mem_iUnion.1 hz
  refine h.closedBall_subset_upperSector n (mem_closedBall_iff_norm.2 ?_)
  rw [← norm_sub_conj]
  exact mem_closedBall_iff_norm.1 hn

private lemma mem_sector_three {z : ℂ} (hz : z ∈ upperSector 3 ∨ conj z ∈ upperSector 3) :
    z ∈ sector 3 := by
  rcases hz with ⟨h2, h3, h4⟩ | ⟨h2, h3, h4⟩
  · exact ⟨h2, by rwa [abs_of_pos h3]⟩
  · rw [conj_re] at h2 h4
    rw [conj_im] at h3 h4
    exact ⟨h2, by rwa [abs_of_neg (by linarith : z.im < 0)]⟩

/-- The Phragmén–Lindelöf step of Section 3.3: the regular part, which is bounded off `A_3` and
far from the origin and has logarithmic growth at the origin, is bounded. -/
private lemma norm_le_of_outside_sector {h₁ : ℂ → ℂ} {R₀ C M₁ : ℝ} (hR : 0 < R₀) (hC : 0 ≤ C)
    (hh₁ : DifferentiableOn ℂ h₁ {z : ℂ | 0 < z.re})
    (hlog : ∀ ζ : ℂ, 0 < ζ.re → ‖ζ‖ ≤ R₀ → ‖h₁ ζ‖ ≤ C * (1 + |Real.log ζ.re|))
    (hout : ∀ z : ℂ, 0 < z.re → z ∉ sector 3 ∨ R₀ ≤ ‖z‖ → ‖(1 + z) * h₁ z‖ ≤ M₁) :
    ∀ z : ℂ, 0 < z.re → ‖(1 + z) * h₁ z‖ ≤ M₁ := by
  intro z hz
  by_cases hcase : z ∉ sector 3 ∨ R₀ ≤ ‖z‖
  · exact hout z hz hcase
  rw [not_or, not_not, not_le] at hcase
  set F : ℂ → ℂ := fun z ↦ (1 + z) * h₁ z
  have hFd : DifferentiableOn ℂ F {z : ℂ | 0 < z.re} := (differentiableOn_id.const_add 1).mul hh₁
  have hsub : sector 3 ∩ ball 0 R₀ ⊆ {z : ℂ | 0 < z.re} := fun w hw ↦ hw.1.1
  have hcl : closure (sector 3 ∩ ball 0 R₀) \ {0} ⊆ {z : ℂ | 0 < z.re} := by
    rintro w ⟨hw, hw0 : w ≠ 0⟩
    have h2 : |w.im| ≤ 3 * w.re := closure_minimal
      (s := sector 3 ∩ ball 0 R₀) (t := {w : ℂ | |w.im| ≤ 3 * w.re}) (fun v hv ↦ hv.1.2.le)
      (isClosed_le continuous_im.abs (continuous_const.mul continuous_re)) hw
    refine lt_of_not_ge fun hre : w.re ≤ 0 ↦ hw0 (Complex.ext ?_ ?_)
    · have : 0 ≤ w.re := by linarith [abs_nonneg w.im]
      exact le_antisymm hre this
    · exact abs_nonpos_iff.1 (h2.trans (by linarith))
  refine norm_le_of_log_growth_sector (k := 3) (R := R₀) (M := M₁)
    (A := (1 + R₀) * C * (1 + Real.log 4)) (B := (1 + R₀) * C) (by norm_num) hR
    (hFd.mono hsub) (hFd.continuousOn.mono hcl) (fun w hw ↦ ?_) (fun w hw ↦ ?_) z
    ⟨hcase.1, mem_ball_zero_iff.2 hcase.2⟩
  · have hw0 : 0 < w.re := hcl ⟨frontier_subset_closure hw.1, hw.2⟩
    refine hout w hw0 (or_iff_not_imp_left.2 fun hs ↦ not_lt.1 fun hlt ↦ ?_)
    rw [((isOpen_sector 3).inter isOpen_ball).frontier_eq] at hw
    exact hw.1.2 ⟨not_not.1 hs, mem_ball_zero_iff.2 hlt⟩
  · have hwre : 0 < w.re := hw.1.1
    have hwR : ‖w‖ < R₀ := mem_ball_zero_iff.1 hw.2
    have hw4 : ‖w‖ / 4 ≤ w.re := by
      have := norm_le_abs_re_add_abs_im w
      rw [abs_of_pos hwre] at this
      linarith [hw.1.2]
    have hwn : 0 < ‖w‖ := hwre.trans_le (re_le_norm w)
    have hl : |Real.log w.re| ≤ |Real.log ‖w‖| + Real.log 4 := by
      have h2 := Real.log_le_log hwre (re_le_norm w)
      have h3 := Real.log_le_log (by positivity) hw4
      rw [Real.log_div hwn.ne' (by norm_num)] at h3
      have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      exact abs_le.2 ⟨by linarith [neg_abs_le (Real.log ‖w‖)],
        by linarith [le_abs_self (Real.log ‖w‖)]⟩
    have h5 : ‖1 + w‖ ≤ 1 + R₀ := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
    calc ‖F w‖ = ‖1 + w‖ * ‖h₁ w‖ := norm_mul _ _
      _ ≤ (1 + R₀) * (C * (1 + (|Real.log ‖w‖| + Real.log 4))) :=
        mul_le_mul h5 ((hlog w hwre hwR.le).trans (by gcongr)) (norm_nonneg _) (by positivity)
      _ = _ := by ring

/-- The end of the proof of Theorem 8: the two sums are bounded off their discs. -/
private lemma isBSPair_parts {f F fa fb : ℂ → ℂ} {M M₁ Ca Cb : ℝ}
    (hfM : ∀ z ∈ {z : ℂ | 0 < z.re} \ (discsAbove g ξ r ∪ discsBelow g ξ r), ‖f z‖ ≤ M)
    (hrep : ∀ z ∈ {z : ℂ | 0 < z.re} \ (discsAbove g ξ r ∪ discsBelow g ξ r),
      f z = F z + fa z + fb z)
    (hFd : DifferentiableOn ℂ F {z : ℂ | 0 < z.re}) (hFM : ∀ z : ℂ, 0 < z.re → ‖F z‖ ≤ M₁)
    (hCa : ∀ z ∉ upperSector 3, ‖fa z‖ ≤ Ca) (hCb : ∀ z, conj z ∉ upperSector 3 → ‖fb z‖ ≤ Cb)
    (hfad : DifferentiableOn ℂ fa ({z : ℂ | 0 < z.re} \ discsAbove g ξ r))
    (hfbd : DifferentiableOn ℂ fb ({z : ℂ | 0 < z.re} \ discsBelow g ξ r))
    (haA : discsAbove g ξ r ⊆ upperSector 3)
    (hbB : ∀ z ∈ discsBelow g ξ r, conj z ∈ upperSector 3) :
    ∃ f₁ f₂ : ℂ → ℂ, IsHInf f₁ ({z : ℂ | 0 < z.re} \ discsAbove g ξ r) ∧
      IsHInf f₂ ({z : ℂ | 0 < z.re} \ discsBelow g ξ r) ∧
      ∀ z ∈ {z : ℂ | 0 < z.re} \ (discsAbove g ξ r ∪ discsBelow g ξ r), f z = f₁ z + f₂ z := by
  set Ω : Set ℂ := {z : ℂ | 0 < z.re} \ (discsAbove g ξ r ∪ discsBelow g ξ r)
  have hfaM : ∀ z ∈ {z : ℂ | 0 < z.re} \ discsAbove g ξ r, ‖fa z‖ ≤ max Ca (M + M₁ + Cb) := by
    rintro z ⟨hz, hza⟩
    by_cases h2 : z ∈ upperSector 3
    swap
    · exact (hCa z h2).trans (le_max_left _ _)
    have h3 : conj z ∉ upperSector 3 := fun h3 ↦ by
      have := h3.2.1
      rw [conj_im] at this
      linarith [h2.2.1]
    have hzΩ : z ∈ Ω := ⟨hz, fun hS ↦ hS.elim hza fun h4 ↦ h3 (hbB z h4)⟩
    have h4 : fa z = f z - F z - fb z := by rw [hrep z hzΩ]; ring
    rw [h4]
    exact ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
      (add_le_add (hfM z hzΩ) (hFM z hz))) (hCb z h3))).trans (le_max_right _ _)
  have hfbM : ∀ z ∈ {z : ℂ | 0 < z.re} \ discsBelow g ξ r,
      ‖fb z‖ ≤ max Cb (M + M₁ + max Ca (M + M₁ + Cb)) := by
    rintro z ⟨hz, hzb⟩
    by_cases h2 : z ∈ discsAbove g ξ r
    · have h3 : conj z ∉ upperSector 3 := fun h3 ↦ by
        have := h3.2.1
        rw [conj_im] at this
        linarith [(haA h2).2.1]
      exact (hCb z h3).trans (le_max_left _ _)
    have hzΩ : z ∈ Ω := ⟨hz, fun hS ↦ hS.elim h2 hzb⟩
    have h4 : fb z = f z - F z - fa z := by rw [hrep z hzΩ]; ring
    rw [h4]
    exact ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
      (add_le_add (hfM z hzΩ) (hFM z hz))) (hfaM z ⟨hz, h2⟩))).trans (le_max_right _ _)
  refine ⟨fun z ↦ F z + fa z, fb,
    ⟨(hFd.mono sdiff_subset).add hfad, M₁ + max Ca (M + M₁ + Cb), fun z hz ↦ ?_⟩,
    ⟨hfbd, _, hfbM⟩, hrep⟩
  exact (norm_add_le _ _).trans (add_le_add (hFM z hz.1) (hfaM z hz))

/-- A sum of singular parts, multiplied by `1 + z`, is analytic off its discs. -/
private lemma SingularParts.differentiableOn_side {k : ℂ → ℂ} {M : ℝ} {p : ℕ ⊕ ℕ → ℂ → ℂ}
    (hp : SingularParts g ξ r k M p) (h : DiscData g b ξ r) (e : ℕ → ℕ ⊕ ℕ)
    (he : ∀ n, Sum.elim id id (e n) = n) :
    DifferentiableOn ℂ (fun w ↦ (1 + w) * ∑' n, p (e n) w)
      ({z : ℂ | 0 < z.re} \ ⋃ n, disc g ξ r (e n)) := fun z hz ↦ by
  have hz0 : z ≠ 0 := by
    rintro rfl
    exact lt_irrefl (0 : ℝ) hz.1
  exact ((differentiableAt_id.const_add 1).mul (hp.differentiableAt_side h e he hz0
    fun n hn ↦ hz.2 (mem_iUnion.2 ⟨n, hn⟩))).differentiableWithinAt

/-- **Theorem 8.** `(S₊, S₋)` is a bs-pair in the right half-plane `Π`. -/
theorem theorem8 (h : DiscData g b ξ r) :
    IsBSPair {z : ℂ | 0 < z.re} (discsAbove g ξ r) (discsBelow g ξ r) := by
  intro f hf
  obtain ⟨M₀, hM₀⟩ := hf.exists_bound
  set M : ℝ := max M₀ 0
  have hM : 0 ≤ M := le_max_right _ _
  set Ω : Set ℂ := {z : ℂ | 0 < z.re} \ (discsAbove g ξ r ∪ discsBelow g ξ r)
  have hfM : ∀ z ∈ Ω, ‖f z‖ ≤ M := fun z hz ↦ (hM₀ z hz).trans (le_max_left _ _)
  have h1z : ∀ z : ℂ, 0 < z.re → 1 + z ≠ 0 := fun z hz h0 ↦ by
    have : 1 + z.re = 0 := by simpa using congrArg re h0
    linarith
  set k : ℂ → ℂ := fun z ↦ f z / (1 + z) with hkdef
  have hk : DifferentiableOn ℂ k Ω :=
    hf.differentiableOn.div (differentiableOn_id.const_add 1) fun z hz ↦ h1z z hz.1
  have hkM : ∀ z ∈ Ω, ‖k z‖ ≤ M / ‖1 + z‖ := fun z hz ↦ by
    rw [hkdef]
    dsimp only
    rw [norm_div]
    exact div_le_div_of_nonneg_right (hfM z hz) (norm_nonneg _)
  have hkM' : ∀ z ∈ Ω, ‖k z‖ ≤ M := fun z hz ↦ by
    have h2 : (1 : ℝ) ≤ ‖1 + z‖ := by
      refine le_trans ?_ (re_le_norm _)
      simpa using (show (0 : ℝ) < z.re from hz.1).le
    exact (hkM z hz).trans (div_le_self hM h2)
  obtain ⟨p, hp⟩ := h.exists_singularParts hM hk hkM'
  obtain ⟨h₁, hh₁, hoff⟩ := hp.exists_regular h hk
  set R₀ : ℝ := 6 * b + 1
  have hb : 0 < b := (h.ξ_pos 0).trans_le (h.mem_Ioc 0).2
  have hR : 0 < R₀ := by positivity
  set fa : ℂ → ℂ := fun z ↦ (1 + z) * ∑' n, p (Sum.inl n) z with hfa
  set fb : ℂ → ℂ := fun z ↦ (1 + z) * ∑' n, p (Sum.inr n) z with hfb
  set F : ℂ → ℂ := fun z ↦ (1 + z) * h₁ z with hFdef
  obtain ⟨c, hc, hdist⟩ := h.exists_le_dist
  obtain ⟨Ca, hCa⟩ := hp.exists_bound_side h Sum.inl (fun _ ↦ rfl) (upperSector 3)ᶜ hc
    fun n z hz ↦ hdist n z hz
  obtain ⟨Cb, hCb⟩ := hp.exists_bound_side h Sum.inr (fun _ ↦ rfl)
    {z | conj z ∉ upperSector 3} hc fun n z hz ↦ by
      change _ ≤ ‖z - conj (graphPt g (ξ n))‖ - r n
      rw [norm_sub_conj]
      exact hdist n _ hz
  have hnotS : ∀ z ∈ Ω, ∀ i, z ∉ disc g ξ r i := fun z hz i hi ↦
    hz.2 (iUnion_disc (g := g) (ξ := ξ) (r := r) ▸ mem_iUnion.2 ⟨i, hi⟩)
  -- the representation of `f` off the discs
  have hrep : ∀ z ∈ Ω, f z = F z + fa z + fb z := by
    intro z hz
    have hzre : 0 < z.re := hz.1
    have hz0 : z ≠ 0 := by
      rintro rfl
      exact lt_irrefl (0 : ℝ) hzre
    have hs := hp.summable_at h hz0 (hnotS z hz)
    have hsplit := Summable.tsum_sum (f := fun i ↦ p i z)
      (hs.comp_injective Sum.inl_injective) (hs.comp_injective Sum.inr_injective)
    have := h1z z hzre
    simp only [hFdef, hfa, hfb, hoff z (hnotS z hz), hsplit, hkdef]
    field_simp
    ring
  have haA := h.discsAbove_subset_upperSector
  have hbB := h.conj_mem_upperSector
  -- (a): `F` is bounded outside `A_3` and far from the origin
  set M₁ : ℝ := M + Ca + Cb
  have hout : ∀ z : ℂ, 0 < z.re → z ∉ sector 3 ∨ R₀ ≤ ‖z‖ → ‖F z‖ ≤ M₁ := by
    intro z hz hcase
    have ha : z ∉ upperSector 3 ∨ R₀ ≤ ‖z‖ := hcase.imp_left
      fun h2 h3 ↦ h2 (mem_sector_three (.inl h3))
    have hb' : conj z ∉ upperSector 3 ∨ R₀ ≤ ‖z‖ :=
      hcase.imp_left fun h2 h3 ↦ h2 (mem_sector_three (.inr h3))
    have hzΩ : z ∈ Ω := by
      refine ⟨hz, fun hS ↦ ?_⟩
      rcases hcase with h2 | h2
      · exact hS.elim (fun h3 ↦ h2 (mem_sector_three (.inl (haA h3))))
          fun h3 ↦ h2 (mem_sector_three (.inr (hbB z h3)))
      · rw [← iUnion_disc] at hS
        obtain ⟨j, hj⟩ := mem_iUnion.1 hS
        exact (hp.norm_le_far h h2 j).1 hj
    have h2 : F z = f z - fa z - fb z := by rw [hrep z hzΩ]; ring
    rw [h2]
    exact (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
      (add_le_add (hfM z hzΩ) (hCa z ha))) (hCb z hb'))
  have hFd : DifferentiableOn ℂ F {z : ℂ | 0 < z.re} := (differentiableOn_id.const_add 1).mul hh₁
  -- the Phragmén–Lindelöf argument in `A_3`
  obtain ⟨C, hC, hlog⟩ := hp.exists_log_bound h hk hkM hh₁ hoff R₀
  have hFM : ∀ z : ℂ, 0 < z.re → ‖F z‖ ≤ M₁ := norm_le_of_outside_sector hR hC hh₁ hlog hout
  -- the two sums are analytic off their discs
  have hfad : DifferentiableOn ℂ fa ({z : ℂ | 0 < z.re} \ discsAbove g ξ r) :=
    hp.differentiableOn_side h Sum.inl fun _ ↦ rfl
  have hfbd : DifferentiableOn ℂ fb ({z : ℂ | 0 < z.re} \ discsBelow g ξ r) :=
    hp.differentiableOn_side h Sum.inr fun _ ↦ rfl
  exact isBSPair_parts hfM hrep hFd hFM (fun z hz ↦ hCa z (.inl hz))
    (fun z hz ↦ hCb z (.inl hz)) hfad hfbd haA hbB

end SepSing
