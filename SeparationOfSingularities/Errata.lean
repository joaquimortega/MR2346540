/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import SeparationOfSingularities.Discs
import SeparationOfSingularities.Basic
import SeparationOfSingularities.TangentGraphs
import SeparationOfSingularities.Localization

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

/-- A function with a given derivative on the line, such that the derivative is Lipschitz on
`[0, 1]` and does not vanish, is a simple arc if it is injective, starts at `0` and lies in `ℂ⁺`. -/
private theorem isArc_of_hasDerivAt {γ γ' : ℝ → ℂ} {H : ℝ} (hd : ∀ t, HasDerivAt γ (γ' t) t)
    (hc : Continuous γ') (hL : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖γ' s - γ' t‖ ≤ H * |s - t|) (hi : InjOn γ (Icc 0 1)) (h0 : ∀ t ∈ Icc (0 : ℝ) 1, γ' t ≠ 0)
    (hz : γ 0 = 0) (him : ∀ t ∈ Ioc (0 : ℝ) 1, 0 < (γ t).im) : IsArc γ := by
  have hdw : ∀ t ∈ Icc (0 : ℝ) 1, derivWithin γ (Icc 0 1) t = γ' t := fun t ht ↦
    (hd t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc one_pos t ht)
  refine ⟨?_, ⟨1, H, one_pos, fun s hs t ht ↦ ?_⟩, hi, fun t ht ↦ ?_, hz, him⟩
  · refine (contDiff_one_iff_deriv.2 ⟨fun t ↦ (hd t).differentiableAt, ?_⟩).contDiffOn
    rwa [show deriv γ = γ' from funext fun t ↦ (hd t).deriv]
  · rw [hdw s hs, hdw t ht, Real.rpow_one]
    exact hL s hs t ht
  · rw [hdw t ht]
    exact h0 t ht

/-- The first arc of the counterexample to Theorem 7, I. -/
private theorem isArc_arc₁ : IsArc (fun t : ℝ ↦ ((t + t ^ 2 : ℝ) : ℂ) * I) ∧
    derivWithin (fun t : ℝ ↦ ((t + t ^ 2 : ℝ) : ℂ) * I) (Icc 0 1) 0 = I := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ ↦ ((t + t ^ 2 : ℝ) : ℂ) * I)
      (((1 + 2 * t : ℝ) : ℂ) * I) t := fun t ↦ by
    have h : HasDerivAt (fun t : ℝ ↦ t + t ^ 2) (1 + (2 : ℕ) * t ^ (2 - 1)) t :=
      (hasDerivAt_id' t).add (hasDerivAt_pow 2 t)
    have : HasDerivAt (fun t : ℝ ↦ t + t ^ 2) (1 + 2 * t) t := h.congr_deriv (by simp)
    exact this.ofReal_comp.mul_const I
  refine ⟨isArc_of_hasDerivAt (H := 2) hd (by fun_prop) (fun s _ t _ ↦ ?_) ?_ (fun t ht ↦ ?_)
    (by simp) (fun t ht ↦ ?_), ?_⟩
  · rw [← sub_mul, ← ofReal_sub, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs,
      show 1 + 2 * s - (1 + 2 * t) = 2 * (s - t) by ring, abs_mul, abs_two]
  · intro s hs t ht h
    have h' : s + s ^ 2 = t + t ^ 2 := by simpa [-ofReal_pow] using congrArg Complex.im h
    have : (s - t) * (1 + s + t) = 0 := by linear_combination h'
    rcases mul_eq_zero.1 this with h1 | h1
    · linarith
    · linarith [hs.1, ht.1]
  · have : (0 : ℝ) < 1 + 2 * t := by linarith [ht.1]
    exact mul_ne_zero (ofReal_ne_zero.2 this.ne') I_ne_zero
  · have := ht.1
    simpa [-ofReal_pow] using (by positivity : 0 < t + t ^ 2)
  · rw [(hd 0).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc one_pos 0 (by simp))]
    simp

/-- The second arc of the counterexample to Theorem 7, I. -/
private theorem isArc_arc₂ :
    IsArc (fun t : ℝ ↦ ((2 * t * (2 * t - 1) ^ 2 : ℝ) : ℂ) + ((2 * t : ℝ) : ℂ) * I) ∧
    derivWithin (fun t : ℝ ↦ ((2 * t * (2 * t - 1) ^ 2 : ℝ) : ℂ) + ((2 * t : ℝ) : ℂ) * I)
      (Icc 0 1) 0 = 2 + 2 * I := by
  have hd : ∀ t : ℝ, HasDerivAt
      (fun t : ℝ ↦ ((2 * t * (2 * t - 1) ^ 2 : ℝ) : ℂ) + ((2 * t : ℝ) : ℂ) * I)
      (((24 * t ^ 2 - 16 * t + 2 : ℝ) : ℂ) + 2 * I) t := fun t ↦ by
    have h2 : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 t := by
      simpa using (hasDerivAt_id' t).const_mul (2 : ℝ)
    have h1 : HasDerivAt (fun t : ℝ ↦ 2 * t * (2 * t - 1) ^ 2) (24 * t ^ 2 - 16 * t + 2) t := by
      refine (h2.mul ((h2.sub_const 1).pow 2)).congr_deriv ?_
      simp only [Pi.pow_apply]
      ring
    exact h1.ofReal_comp.add (h2.ofReal_comp.mul_const I)
  refine ⟨isArc_of_hasDerivAt (H := 32) hd (by fun_prop) (fun s hs t ht ↦ ?_) ?_ (fun t _ h ↦ ?_)
    (by simp) (fun t ht ↦ ?_), ?_⟩
  · rw [add_sub_add_right_eq_sub, ← ofReal_sub, norm_real, Real.norm_eq_abs,
      show 24 * s ^ 2 - 16 * s + 2 - (24 * t ^ 2 - 16 * t + 2) =
        (24 * (s + t) - 16) * (s - t) by ring, abs_mul]
    gcongr
    rw [abs_le]
    constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
  · intro s _ t _ h
    have h' : 2 * s = 2 * t := by simpa [-ofReal_pow] using congrArg Complex.im h
    linarith
  · simpa [-ofReal_pow] using congrArg Complex.im h
  · have := ht.1
    simpa [-ofReal_pow] using this
  · rw [(hd 0).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc one_pos 0 (by simp))]
    simp

/-- The functions `0` and `-(1 + t) t²` of the counterexample satisfy condition (17). -/
private theorem isHolderFlatAtZero_of_hasDerivAt {φ φ' : ℝ → ℝ} {H : ℝ}
    (hd : ∀ t, HasDerivAt φ (φ' t) t) (hc : Continuous φ') (h0 : φ 0 = 0) (h0' : φ' 0 = 0)
    (hL : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |φ' s - φ' t| ≤ H * |s - t|) :
    IsHolderFlatAtZero φ 1 := by
  have hdw : ∀ t ∈ Icc (0 : ℝ) 1, derivWithin φ (Icc 0 1) t = φ' t := fun t ht ↦
    (hd t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc one_pos t ht)
  refine ⟨⟨?_, h0, ?_⟩, ⟨1, H, one_pos, fun s hs t ht ↦ ?_⟩⟩
  · refine (contDiff_one_iff_deriv.2 ⟨fun t ↦ (hd t).differentiableAt, ?_⟩).contDiffOn
    rwa [show deriv φ = φ' from funext fun t ↦ (hd t).deriv]
  · rw [hdw 0 (by simp), h0']
  · rw [hdw s hs, hdw t ht, Real.rpow_one]
    exact hL s hs t ht

/-- The parts above `i` of the two trajectories are not a bs-pair: in the coordinate
`w = -i (z - i)` they are the graphs of `0` and `-(1 + t) t²`, and Theorem 5 applies. -/
private theorem not_isBSPair_above :
    ¬ IsBSPair (upperHalfPlaneSet \ {I})
      ((fun w ↦ I + I * w) '' (graphPt (fun _ ↦ 0) '' Ioc 0 1))
      ((fun w ↦ I + I * w) '' (graphPt (fun t ↦ -(t ^ 2 + t ^ 3)) '' Ioc 0 1)) := by
  set W : Set ℂ := {w | -1 < w.re ∧ w ≠ 0} with hW
  have hWo : IsOpen W := (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ne
  have hφ₁ : IsHolderFlatAtZero (fun t ↦ -(t ^ 2 + t ^ 3)) 1 := by
    refine isHolderFlatAtZero_of_hasDerivAt (φ' := fun t ↦ -(2 * t + 3 * t ^ 2)) (H := 8)
      (fun t ↦ ?_) (by fun_prop) (by simp) (by simp) (fun s hs t ht ↦ ?_)
    · have h : HasDerivAt (fun t : ℝ ↦ -(t ^ 2 + t ^ 3))
          (-((2 : ℕ) * t ^ (2 - 1) + (3 : ℕ) * t ^ (3 - 1))) t :=
        ((hasDerivAt_pow 2 t).add (hasDerivAt_pow 3 t)).neg
      exact h.congr_deriv (by simp)
    · rw [show -(2 * s + 3 * s ^ 2) - -(2 * t + 3 * t ^ 2) =
        -(2 + 3 * (s + t)) * (s - t) by ring, abs_mul, abs_neg]
      gcongr
      rw [abs_le]
      constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
  have hφ₂ : IsHolderFlatAtZero (fun _ ↦ (0 : ℝ)) 1 :=
    isHolderFlatAtZero_of_hasDerivAt (φ' := fun _ ↦ 0) (H := 0) (fun t ↦ hasDerivAt_const t 0)
      continuous_const rfl rfl (by simp)
  have hsub : ∀ φ : ℝ → ℝ, graphPt φ '' Ioc 0 1 ⊆ W := by
    rintro φ _ ⟨t, ht, rfl⟩
    have hre : (graphPt φ t).re = t := by simp [graphPt]
    refine ⟨by linarith [ht.1], fun h ↦ ?_⟩
    rw [h, zero_re] at hre
    exact ht.1.ne hre
  have h5 := theorem5 (O := W) (k := 1) (R := 1) hWo (by simp [hW]) one_pos hφ₁ hφ₂
    (fun t ht ↦ by have := ht.1; exact neg_neg_of_pos (by positivity)) one_pos one_pos
    (fun z hz ↦ ⟨by linarith [hz.1.1], fun h ↦ by simp [h, sector] at hz⟩) (hsub _) (hsub _)
  intro h
  refine h5 (IsBSPair.symm ?_)
  refine (isBSPair_image_iff (φ := fun w ↦ I + I * w) (ψ := fun z ↦ -I * (z - I))
    (O := W) (O' := upperHalfPlaneSet \ {I}) (by fun_prop) (by fun_prop) (fun w hw ↦ ?_)
    (fun z hz ↦ ?_) (fun w _ ↦ ?_) (fun z _ ↦ ?_) (hsub _) (hsub _)).1 h
  · refine ⟨?_, fun h ↦ hw.2 ?_⟩
    · change 0 < (I + I * w).im
      simp only [add_im, Complex.I_im, I_mul_im]
      linarith [hw.1]
    · exact (mul_eq_zero.1 (add_eq_left.1 h)).resolve_left I_ne_zero
  · have h0 : 0 < z.im := hz.1
    refine ⟨?_, mul_ne_zero (neg_ne_zero.2 I_ne_zero) (sub_ne_zero.2 hz.2)⟩
    simpa using h0
  · linear_combination (-w) * I_mul_I
  · linear_combination (-(z - I)) * I_mul_I

/-- The trajectory of the first arc is a segment of the imaginary axis. -/
private theorem trajectory_arc₁ :
    trajectory (fun t : ℝ ↦ ((t + t ^ 2 : ℝ) : ℂ) * I) =
      {z | z.re = 0 ∧ 0 < z.im ∧ z.im ≤ 2} := by
  ext z
  constructor
  · rintro ⟨t, ht, rfl⟩
    have h1 := ht.1
    have h2 : t ^ 2 ≤ 1 := pow_le_one₀ h1.le ht.2
    refine ⟨by simp [-ofReal_pow], ?_, ?_⟩
    · simpa [-ofReal_pow] using (by positivity : 0 < t + t ^ 2)
    · simpa [-ofReal_pow] using (by linarith [ht.2] : t + t ^ 2 ≤ 2)
  · rintro ⟨hre, him, him2⟩
    have hc : ContinuousOn (fun t : ℝ ↦ t + t ^ 2) (Icc 0 1) := by fun_prop
    obtain ⟨t, ht, htz⟩ := intermediate_value_Ioc zero_le_one hc
      (show z.im ∈ Ioc (0 + 0 ^ 2 : ℝ) (1 + 1 ^ 2) by norm_num [him, him2])
    refine ⟨t, ht, Complex.ext ?_ ?_⟩
    · simp [hre, -ofReal_pow]
    · simpa [-ofReal_pow] using htz

/-- The trajectory of the second arc. -/
private theorem trajectory_arc₂ :
    trajectory (fun t : ℝ ↦ ((2 * t * (2 * t - 1) ^ 2 : ℝ) : ℂ) + ((2 * t : ℝ) : ℂ) * I) =
      {z | z.re = z.im * (z.im - 1) ^ 2 ∧ 0 < z.im ∧ z.im ≤ 2} := by
  ext z
  constructor
  · rintro ⟨t, ht, rfl⟩
    set w : ℂ := ((2 * t * (2 * t - 1) ^ 2 : ℝ) : ℂ) + ((2 * t : ℝ) : ℂ) * I with hw
    have him : w.im = 2 * t := by simp [hw, -ofReal_pow]
    have hre : w.re = 2 * t * (2 * t - 1) ^ 2 := by simp [hw, -ofReal_pow]
    refine ⟨by rw [hre, him], ?_, ?_⟩ <;> rw [him] <;> linarith [ht.1, ht.2]
  · rintro ⟨hre, him, him2⟩
    refine ⟨z.im / 2, ⟨by positivity, by linarith⟩, Complex.ext ?_ ?_⟩
    · simp [hre, -ofReal_pow, mul_div_cancel₀]
    · simp [-ofReal_pow, mul_div_cancel₀]

/-- Real part in the coordinate `w = -i (z - i)`. -/
private theorem re_coord (t φ : ℝ) : (I + I * ((t : ℂ) + (φ : ℂ) * I)).re = -φ := by simp

/-- Imaginary part in the coordinate `w = -i (z - i)`. -/
private theorem im_coord (t φ : ℝ) : (I + I * ((t : ℂ) + (φ : ℂ) * I)).im = 1 + t := by simp

/-- The part above `i` of the first trajectory without `i`. -/
private theorem above_arc₁ :
    ({z : ℂ | z.re = 0 ∧ 0 < z.im ∧ z.im ≤ 2} \ {I}) ∩ {z | 1 ≤ z.im} =
      (fun w ↦ I + I * w) '' (graphPt (fun _ ↦ 0) '' Ioc 0 1) := by
  have hmem : ∀ z : ℂ, z ≠ I → z.re = 0 → 1 ≤ z.im → 1 < z.im := fun z hz h0 h1 ↦
    h1.lt_of_ne fun h ↦ hz (Complex.ext (by simpa using h0) (by simpa using h.symm))
  rw [image_image]
  ext z
  constructor
  · rintro ⟨⟨⟨h0, -, h2⟩, hz⟩, h1⟩
    have := hmem z hz h0 h1
    refine ⟨z.im - 1, ⟨by linarith, by linarith⟩, Complex.ext ?_ ?_⟩
    · simp only [graphPt, re_coord, h0, neg_zero]
    · simp only [graphPt, im_coord, add_sub_cancel]
  · rintro ⟨t, ht, rfl⟩
    simp only [graphPt, mem_inter_iff, Set.mem_sdiff, mem_ofPred_eq, mem_singleton_iff, re_coord,
      im_coord, neg_zero]
    refine ⟨⟨⟨trivial, by linarith [ht.1], by linarith [ht.2]⟩, fun h ↦ ?_⟩,
      by linarith [ht.1]⟩
    have := congrArg Complex.im h
    rw [im_coord, Complex.I_im] at this
    linarith [ht.1]

/-- The part above `i` of the second trajectory without `i`. -/
private theorem above_arc₂ :
    ({z : ℂ | z.re = z.im * (z.im - 1) ^ 2 ∧ 0 < z.im ∧ z.im ≤ 2} \ {I}) ∩ {z | 1 ≤ z.im} =
      (fun w ↦ I + I * w) '' (graphPt (fun t ↦ -(t ^ 2 + t ^ 3)) '' Ioc 0 1) := by
  rw [image_image]
  ext z
  constructor
  · rintro ⟨⟨⟨h0, -, h2⟩, hz⟩, h1⟩
    have : 1 < z.im := h1.lt_of_ne fun h ↦ hz <| Complex.ext
      (by rw [h0, ← h]; simp) (by simpa using h.symm)
    refine ⟨z.im - 1, ⟨by linarith, by linarith⟩, Complex.ext ?_ ?_⟩
    · simp only [graphPt, re_coord, h0]
      ring
    · simp only [graphPt, im_coord, add_sub_cancel]
  · rintro ⟨t, ht, rfl⟩
    simp only [graphPt, mem_inter_iff, Set.mem_sdiff, mem_ofPred_eq, mem_singleton_iff, re_coord,
      im_coord, neg_neg]
    refine ⟨⟨⟨by ring, by linarith [ht.1], by linarith [ht.2]⟩, fun h ↦ ?_⟩,
      by linarith [ht.1]⟩
    have := congrArg Complex.im h
    rw [im_coord, Complex.I_im] at this
    linarith [ht.1]

/-- **Theorem 7, I is false with the hypothesis `γ₁(t) ≠ γ₂(t)`.** The arcs `γ₁(t) = i(t + t²)` and
`γ₂(t) = 2t(2t - 1)² + 2it` have different tangents at `0` and `γ₁(t) ≠ γ₂(t)` for `t ∈ (0, 1]`, but
their trajectories are tangent at the point `i`, and they are not a bs-pair in `ℂ⁺`. -/
theorem theorem7_I_printed_false :
    let γ₁ : ℝ → ℂ := fun t ↦ ((t + t ^ 2 : ℝ) : ℂ) * I
    let γ₂ : ℝ → ℂ := fun t ↦ ((2 * t * (2 * t - 1) ^ 2 : ℝ) : ℂ) + ((2 * t : ℝ) : ℂ) * I
    IsArc γ₁ ∧ IsArc γ₂ ∧ (∀ t ∈ Ioc (0 : ℝ) 1, γ₁ t ≠ γ₂ t) ∧ unitTangent γ₁ ≠ unitTangent γ₂ ∧
      ¬ IsBSPair upperHalfPlaneSet (trajectory γ₁) (trajectory γ₂) := by
  intro γ₁ γ₂
  obtain ⟨h₁, hd₁⟩ := isArc_arc₁
  obtain ⟨h₂, hd₂⟩ := isArc_arc₂
  refine ⟨h₁, h₂, fun t _ h ↦ ?_, fun h ↦ ?_, fun hbs ↦ ?_⟩
  · have him : t + t ^ 2 = 2 * t := by simpa [γ₁, γ₂, -ofReal_pow] using congrArg Complex.im h
    have hre : 0 = 2 * t * (2 * t - 1) ^ 2 := by
      simpa [γ₁, γ₂, -ofReal_pow] using congrArg Complex.re h
    have : t * (t - 1) = 0 := by linear_combination him
    rcases mul_eq_zero.1 this with h0 | h1
    · linarith [‹t ∈ Ioc (0 : ℝ) 1›.1]
    · rw [sub_eq_zero.1 h1] at hre
      norm_num at hre
  · have := congrArg Complex.re h
    simp only [unitTangent, γ₁, γ₂, hd₁, hd₂, div_ofReal_re, Complex.I_re, zero_div] at this
    have h0 : (2 + 2 * I : ℂ) ≠ 0 := fun h ↦ by simpa using congrArg Complex.re h
    have h2 : (2 + 2 * I : ℂ).re = 2 := by simp
    rw [h2] at this
    exact (div_pos two_pos (norm_pos_iff.2 h0)).ne this
  · apply not_isBSPair_above
    have htr₁ : trajectory γ₁ = {z | z.re = 0 ∧ 0 < z.im ∧ z.im ≤ 2} := trajectory_arc₁
    have htr₂ : trajectory γ₂ = {z | z.re = z.im * (z.im - 1) ^ 2 ∧ 0 < z.im ∧ z.im ≤ 2} :=
      trajectory_arc₂
    have hint : trajectory γ₁ ∩ trajectory γ₂ = {I} := by
      rw [htr₁, htr₂]
      ext z
      constructor
      · rintro ⟨⟨hre, him, -⟩, hre', -⟩
        rw [hre] at hre'
        have h1 : z.im = 1 := by
          have := pow_eq_zero_iff (two_ne_zero) |>.1
            ((mul_eq_zero.1 hre'.symm).resolve_left him.ne')
          linarith
        exact Complex.ext (by simpa using hre) (by simpa using h1)
      · rintro rfl
        norm_num
    rw [← isBSPair_diff_inter_iff, hint] at hbs
    have hO : IsOpen (upperHalfPlaneSet \ {I}) := isOpen_upperHalfPlaneSet.sdiff isClosed_singleton
    have hr₁ : IsRelClosed (trajectory γ₁ \ {I}) (upperHalfPlaneSet \ {I}) := by
      refine ⟨{z | z.re = 0 ∧ z.im ≤ 2}, (isClosed_eq Complex.continuous_re continuous_const).inter
        (isClosed_le Complex.continuous_im continuous_const), ?_⟩
      rw [htr₁]
      ext z
      exact ⟨fun h ↦ ⟨⟨h.1.2.1, h.2⟩, h.1.1, h.1.2.2⟩, fun h ↦ ⟨⟨h.2.1, h.1.1, h.2.2⟩, h.1.2⟩⟩
    have hr₂ : IsRelClosed (trajectory γ₂ \ {I}) (upperHalfPlaneSet \ {I}) := by
      refine ⟨{z | z.re = z.im * (z.im - 1) ^ 2 ∧ z.im ≤ 2},
        (isClosed_eq Complex.continuous_re (by fun_prop)).inter
          (isClosed_le Complex.continuous_im continuous_const), ?_⟩
      rw [htr₂]
      ext z
      exact ⟨fun h ↦ ⟨⟨h.1.2.1, h.2⟩, h.1.1, h.1.2.2⟩, fun h ↦ ⟨⟨h.2.1, h.1.1, h.2.2⟩, h.1.2⟩⟩
    have hdisj : Disjoint (trajectory γ₁ \ {I}) (trajectory γ₂ \ {I}) :=
      disjoint_left.2 fun z h1 h2 ↦ h1.2 (hint ▸ ⟨h1.1, h2.1⟩)
    have hv := IsBSPair.inter (v := {z | 1 ≤ z.im}) hO hr₁ hr₂ hdisj
      (isClosed_le continuous_const Complex.continuous_im) hbs
    rw [htr₁, htr₂, above_arc₁, above_arc₂] at hv
    exact hv

/-- The condition on the radii printed in Section 3.3 is contradictory. -/
theorem section3_3_condition_printed_false {ξ r : ℕ → ℝ} (hξ : StrictAnti ξ) {n : ℕ}
    (hr : 0 < r (n + 1)) :
    ¬ r (n + 1) < 1 / 2 * min (ξ (n + 1) - ξ n) (ξ (n + 2) - ξ (n + 1)) := by
  refine fun h ↦ absurd (h.trans_le
    (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))) (not_lt.2 (le_of_lt ?_))
  have := hξ (Nat.lt_succ_self n)
  linarith

/-- The inclusion `S₊ ⊆ A₂` of the proof of Theorem 8 can fail, for example for `g(ξ) = ξ`,
`ξ_n = 100⁻ⁿ`, `r_n = 0.49 · 200⁻ⁿ`. -/
theorem section3_3_inclusion_printed_false :
    ∃ (g : ℝ → ℝ) (b : ℝ) (ξ r : ℕ → ℝ), DiscData g b ξ r ∧ ¬ discsAbove g ξ r ⊆ sector 2 := by
  set ξ : ℕ → ℝ := fun n ↦ (1 / 100) ^ n with hξ
  set r : ℕ → ℝ := fun n ↦ 49 / 100 * (1 / 200) ^ n with hr
  have hξ0 : ∀ n, 0 < ξ n := fun n ↦ by positivity
  have hrξ : ∀ n, r n ≤ 49 / 100 * ξ n := fun n ↦
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) n) (by norm_num)
  have hnext : ∀ n, ξ (n + 1) = ξ n / 100 := fun n ↦ by simp only [hξ, pow_succ]; ring
  have hrnext : ∀ n, r (n + 1) ≤ r n := fun n ↦ by
    have : (0 : ℝ) < r n := by positivity
    have e : r (n + 1) = r n / 200 := by simp only [hr, pow_succ]; ring
    linarith
  have hlt : ∀ n, r n < (ξ n - ξ (n + 1)) / 2 := fun n ↦ by
    linarith [hrξ n, hξ0 n, hnext n]
  have h : DiscData id 1 ξ r := by
    refine ⟨fun t ht ↦ ht.1, fun t _ ↦ le_rfl, fun n ↦ ⟨hξ0 n, ?_⟩, ?_, ?_, fun n ↦ by positivity,
      ?_, fun n ↦ ?_, hlt, fun n ↦ (hrnext n).trans_lt (hlt n)⟩
    · exact pow_le_one₀ (by norm_num) (by norm_num)
    · exact fun m n hmn ↦ pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) hmn
    · exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    · have : (fun n ↦ r n / id (ξ n)) = fun n ↦ 49 / 100 * (1 / 2 : ℝ) ^ n := by
        funext n
        simp only [hr, hξ, id_eq, mul_div_assoc, ← div_pow]
        norm_num
      rw [this]
      exact summable_geometric_two.mul_left _
    · change r n < ξ n
      linarith [hrξ n, hξ0 n]
  refine ⟨id, 1, ξ, r, h, fun hsub ↦ ?_⟩
  set w : ℂ := ((-(196 / 500) : ℝ) : ℂ) + ((147 / 500 : ℝ) : ℂ) * I with hw
  have hwn : ‖w‖ = 49 / 100 := by
    rw [hw, norm_add_mul_I, show (-(196 / 500) : ℝ) ^ 2 + (147 / 500) ^ 2 = (49 / 100) ^ 2 by
      norm_num, Real.sqrt_sq (by norm_num)]
  have hmem : graphPt id (ξ 0) + w ∈ discsAbove id ξ r :=
    mem_iUnion.2 ⟨0, by rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, hwn]; simp [hr]⟩
  have := (hsub hmem).2
  norm_num [graphPt, hξ, hw, abs_of_pos] at this

end SepSing
