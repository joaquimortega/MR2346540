/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module


public import Mathlib.MeasureTheory.Measure.Hausdorff
public import SeparationOfSingularities.Defs
import Mathlib.Analysis.BoundedVariation
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.EMetricSpace.VariationOnFromTo
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import TauCeti.Analysis.Complex.Conformal.Jordan.Approach
import TauCeti.Analysis.Complex.Conformal.LocalDegree
import TauCeti.Analysis.Complex.Pompeiu.Basic

/-!
# Cells and their rotundity (Sections 2.1 and 2.2)

A cell is a Jordan domain `g` with a rectifiable boundary and a centre `A ∈ g`; its rotundity is `2π
dist(A, ∂g) / l(∂g)`. The length `l(∂g)` is the one-dimensional Hausdorff measure of `∂g`, which for
a simple curve is the length of the curve.

The paper proves Lemma 1 with the angular boundary values of `h ∈ H^∞(g)`. Here the Cauchy integral
is taken over the images `Φ(|z| = r)` of circles under a Riemann map `Φ : 𝔻 → g` instead. By the
theorem of Carathéodory `Φ` is a homeomorphism of the closed disc and the closure of `g`, and the
length of `Φ(|z| = r)` is at most `l(∂g)`.
-/

@[expose] public noncomputable section

open Complex Set MeasureTheory Metric Filter Topology
open scoped ENNReal Real NNReal

namespace SepSing

/-- A cell `(g, A)`: a Jordan domain `g` with rectifiable boundary and a point `A` of `g`, its
centre. -/
structure Cell where
  /-- The domain `g`. -/
  domain : Set ℂ
  /-- The centre `A`. -/
  center : ℂ
  /-- `g` is a Jordan domain. -/
  isJordanDomain : IsJordanDomain domain
  /-- The boundary is rectifiable. -/
  length_ne_top : μH[1] (frontier domain) ≠ ∞
  /-- `A ∈ g`. -/
  center_mem : center ∈ domain

/-- A preconnected set containing `p` and `q` has length at least `|p - q|`. -/
private theorem ofReal_dist_le_hausdorffMeasure {s : Set ℂ} (hs : IsPreconnected s) {p q : ℂ}
    (hp : p ∈ s) (hq : q ∈ s) : ENNReal.ofReal (dist p q) ≤ μH[1] s := by
  have hf : LipschitzWith 1 fun w : ℂ ↦ dist w p := LipschitzWith.dist_left p
  have hsub : Icc 0 (dist q p) ⊆ (fun w : ℂ ↦ dist w p) '' s :=
    (hs.image _ hf.continuous.continuousOn).Icc_subset ⟨p, hp, dist_self p⟩ ⟨q, hq, rfl⟩
  calc ENNReal.ofReal (dist p q) = μH[1] (Icc 0 (dist q p)) := by
        rw [hausdorffMeasure_real, Real.volume_Icc, sub_zero, dist_comm]
    _ ≤ μH[1] ((fun w : ℂ ↦ dist w p) '' s) := measure_mono hsub
    _ ≤ μH[1] s := by simpa using hf.hausdorffMeasure_image_le zero_le_one s

private theorem eVariationOn_le_hausdorffMeasure_image {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : ContinuousOn γ (Icc a b)) (hinj : InjOn γ (Ico a b)) :
    eVariationOn γ (Icc a b) ≤ μH[1] (γ '' Icc a b) := by
  refine iSup_le fun ⟨n, u, hu, hus⟩ ↦ ?_
  change ∑ i ∈ Finset.range n, edist (γ (u (i + 1))) (γ (u i)) ≤ _
  set A : ℕ → Set ℂ := fun i ↦ γ '' Icc (u i) (u (i + 1))
  have hsub : ∀ i, Icc (u i) (u (i + 1)) ⊆ Icc a b := fun i ↦
    Icc_subset_Icc (hus i).1 (hus (i + 1)).2
  have hterm : ∀ i, edist (γ (u (i + 1))) (γ (u i)) ≤ μH[1] (A i) := fun i ↦ by
    have hle : u i ≤ u (i + 1) := hu i.le_succ
    rw [edist_dist]
    exact ofReal_dist_le_hausdorffMeasure (isPreconnected_Icc.image _ (hγ.mono (hsub i)))
      (mem_image_of_mem _ (right_mem_Icc.2 hle)) (mem_image_of_mem _ (left_mem_Icc.2 hle))
  have hmeas : ∀ i, NullMeasurableSet (A i) μH[1] := fun i ↦
    (isCompact_Icc.image_of_continuousOn (hγ.mono (hsub i))).isClosed.measurableSet
      |>.nullMeasurableSet
  have hdisj : ∀ i j, i < j → AEDisjoint μH[1] (A i) (A j) := by
    intro i j hij
    have : NullSingletonClass (μH[1] : Measure ℂ) := Measure.nullSingletonClass_hausdorff ℂ one_pos
    refine measure_mono_null (t := {γ (u (i + 1)), γ b}) ?_
      (Set.Finite.measure_zero (toFinite _) _)
    rintro w ⟨⟨x, hx, rfl⟩, y, hy, hxy⟩
    have h1 : u (i + 1) ≤ u j := hu hij
    have hxy' : x ≤ y := hx.2.trans (h1.trans hy.1)
    have hxI := hsub i hx
    have hyI := hsub j hy
    rcases hyI.2.lt_or_eq with hyb | hyb
    · have : y = x := hinj ⟨hyI.1, hyb⟩ ⟨hxI.1, hxy'.trans_lt hyb⟩ hxy
      left
      rw [le_antisymm hx.2 (h1.trans (hy.1.trans this.le))]
    · right
      rw [← hxy, hyb, mem_singleton_iff]
  calc ∑ i ∈ Finset.range n, edist (γ (u (i + 1))) (γ (u i))
      ≤ ∑ i ∈ Finset.range n, μH[1] (A i) := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = μH[1] (⋃ i ∈ Finset.range n, A i) := by
        refine (measure_biUnion_finset₀ (fun i _ j _ hij ↦ ?_) fun i _ ↦ hmeas i).symm
        rcases hij.lt_or_gt with h | h
        · exact hdisj i j h
        · exact (hdisj j i h).symm
    _ ≤ μH[1] (γ '' Icc a b) :=
        measure_mono (iUnion₂_subset fun i _ ↦ image_mono (hsub i))

private theorem hausdorffMeasure_image_le_eVariationOn {γ : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) :
    μH[1] (γ '' Icc a b) ≤ eVariationOn γ (Icc a b) := by
  rcases eq_or_ne (eVariationOn γ (Icc a b)) ∞ with htop | htop
  · rw [htop]; exact le_top
  have hbv : BoundedVariationOn γ (Icc a b) := htop
  have hloc := hbv.locallyBoundedVariationOn
  have haI : a ∈ Icc a b := left_mem_Icc.2 hab
  set v : ℝ → ℝ := variationOnFromTo γ (Icc a b) a with hv
  have hdist : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → dist (γ s) (γ t) ≤ v t - v s := by
    intro s hs t ht hst
    have hadd := variationOnFromTo.add hloc haI hs ht
    have h1 : v t - v s = variationOnFromTo γ (Icc a b) s t := by
      simp only [hv]; linarith
    rw [h1, variationOnFromTo.eq_of_le _ _ hst, dist_edist]
    exact ENNReal.toReal_mono (hbv.mono inter_subset_left)
      (eVariationOn.edist_le γ ⟨hs, left_mem_Icc.2 hst⟩ ⟨ht, right_mem_Icc.2 hst⟩)
  have hdist' : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, dist (γ s) (γ t) ≤ dist (v s) (v t) := by
    intro s hs t ht
    rw [Real.dist_eq]
    rcases le_total s t with h | h
    · rw [abs_sub_comm]; exact (hdist s hs t ht h).trans (le_abs_self _)
    · rw [dist_comm]; exact (hdist t ht s hs h).trans (le_abs_self _)
  set Γ : ℝ → ℂ := fun x ↦ γ (Function.invFunOn v (Icc a b) x)
  have hΓv : ∀ t ∈ Icc a b, Γ (v t) = γ t := by
    intro t ht
    have hex : ∃ s ∈ Icc a b, v s = v t := ⟨t, ht, rfl⟩
    have h := hdist' _ (Function.invFunOn_mem hex) t ht
    rw [Function.invFunOn_eq hex, dist_self] at h
    exact dist_le_zero.1 h
  have hlip : LipschitzOnWith 1 Γ (v '' Icc a b) := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    rw [hΓv s hs, hΓv t ht, NNReal.coe_one, one_mul]
    exact hdist' s hs t ht
  have himg : γ '' Icc a b = Γ '' (v '' Icc a b) := by
    rw [image_image]
    exact image_congr fun t ht ↦ (hΓv t ht).symm
  have hsub : v '' Icc a b ⊆ Icc 0 (eVariationOn γ (Icc a b)).toReal := by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨variationOnFromTo.nonneg_of_le _ _ ht.1, ?_⟩
    simp only [hv, variationOnFromTo.eq_of_le _ _ ht.1]
    exact ENNReal.toReal_mono htop (eVariationOn.mono γ inter_subset_left)
  calc μH[1] (γ '' Icc a b) ≤ μH[1] (v '' Icc a b) := by
        rw [himg]; simpa using hlip.hausdorffMeasure_image_le zero_le_one
    _ ≤ μH[1] (Icc 0 (eVariationOn γ (Icc a b)).toReal) := measure_mono hsub
    _ = eVariationOn γ (Icc a b) := by
        rw [hausdorffMeasure_real, Real.volume_Icc, sub_zero, ENNReal.ofReal_toReal htop]

/-- **The length of a simple curve is its one-dimensional Hausdorff measure.** -/
theorem hausdorffMeasure_image_eq_eVariationOn {γ : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hγ : ContinuousOn γ (Icc a b)) (hinj : InjOn γ (Ico a b)) :
    μH[1] (γ '' Icc a b) = eVariationOn γ (Icc a b) :=
  le_antisymm (hausdorffMeasure_image_le_eVariationOn hab)
    (eVariationOn_le_hausdorffMeasure_image hγ hinj)

/-! ### The length of the curves `Φ(|z| = r)` -/

/-- The derivative of `θ ↦ Φ(re^{iθ})`. -/
private theorem hasDerivAt_comp_circleMap {Φ : ℂ → ℂ} (hd : DifferentiableOn ℂ Φ (ball 0 1))
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) (θ : ℝ) :
    HasDerivAt (fun θ ↦ Φ (circleMap 0 r θ))
      (deriv Φ (circleMap 0 r θ) * (circleMap 0 r θ * I)) θ := by
  have hmem : circleMap 0 r θ ∈ ball (0 : ℂ) 1 :=
    closedBall_subset_ball hr (sphere_subset_closedBall (circleMap_mem_sphere 0 hr0 θ))
  exact (hd.differentiableAt (isOpen_ball.mem_nhds hmem)).hasDerivAt.comp θ
    (hasDerivAt_circleMap 0 r θ)

private theorem norm_deriv_comp_circleMap {Φ : ℂ → ℂ} {r : ℝ} (hr0 : 0 ≤ r) (θ : ℝ) :
    ‖deriv Φ (circleMap 0 r θ) * (circleMap 0 r θ * I)‖ = r * ‖deriv Φ (circleMap 0 r θ)‖ := by
  rw [norm_mul, norm_mul, norm_circleMap_zero, norm_I, mul_one, abs_of_nonneg hr0, mul_comm]

private theorem continuous_deriv_circleMap {Φ : ℂ → ℂ} (hd : DifferentiableOn ℂ Φ (ball 0 1))
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) : Continuous fun θ ↦ deriv Φ (circleMap 0 r θ) :=
  (hd.deriv isOpen_ball).continuousOn.comp_continuous (continuous_circleMap 0 r) fun θ ↦
    closedBall_subset_ball hr (sphere_subset_closedBall (circleMap_mem_sphere 0 hr0 θ))

/-- A polygon inscribed in the image of the unit circle is not longer than the image. -/
private theorem sum_norm_sub_le_of_sphere {Φ : ℂ → ℂ} {s : Set ℂ}
    (hc : ContinuousOn Φ (closedBall 0 1)) (hinj : InjOn Φ (sphere 0 1))
    (hs : MapsTo Φ (sphere 0 1) s) (hfin : μH[1] s ≠ ∞) {n : ℕ} (hn : 0 < n) {z : ℂ}
    (hz : z ∈ sphere (0 : ℂ) 1) :
    ∑ j ∈ Finset.range n, ‖Φ (z * circleMap 0 1 ((j + 1 : ℕ) * (2 * π / n))) -
      Φ (z * circleMap 0 1 (j * (2 * π / n)))‖ ≤ (μH[1] s).toReal := by
  set h : ℝ := 2 * π / n with hh
  have hh0 : 0 < h := div_pos Real.two_pi_pos (Nat.cast_pos.2 hn)
  have hnh : n * h = 2 * π := by
    rw [hh]; field_simp
  set γ : ℝ → ℂ := fun θ ↦ Φ (z * circleMap 0 1 θ) with hγ
  have hmem : ∀ θ, z * circleMap 0 1 θ ∈ sphere (0 : ℂ) 1 := fun θ ↦ by
    rw [mem_sphere_zero_iff_norm] at hz ⊢
    rw [norm_mul, hz, norm_circleMap_zero, abs_one, one_mul]
  have hγc : Continuous γ :=
    hc.comp_continuous (by fun_prop) fun θ ↦ sphere_subset_closedBall (hmem θ)
  have hγi : InjOn γ (Ico 0 (2 * π)) := by
    intro a ha b hb hab
    have hz0 : z ≠ 0 := by
      rintro rfl; simp at hz
    have h1 := mul_left_cancel₀ hz0 (hinj (hmem a) (hmem b) hab)
    exact injOn_circleMap_of_abs_sub_le' (c := 0) one_ne_zero (by rw [sub_zero]) ha hb h1
  set u : ℕ → ℝ := fun j ↦ (min j n : ℕ) * h with hu
  have humono : Monotone u := fun a b hab ↦
    mul_le_mul_of_nonneg_right (Nat.cast_le.2 (min_le_min_right n hab)) hh0.le
  have hus : ∀ j, u j ∈ Icc 0 (2 * π) := fun j ↦
    ⟨mul_nonneg (Nat.cast_nonneg _) hh0.le,
      hnh ▸ mul_le_mul_of_nonneg_right (Nat.cast_le.2 (min_le_right j n)) hh0.le⟩
  have h1 := eVariationOn.sum_le (f := γ) (n := n) humono hus
  rw [← hausdorffMeasure_image_eq_eVariationOn Real.two_pi_pos.le hγc.continuousOn hγi] at h1
  have h2 := h1.trans (measure_mono (t := s) (image_subset_iff.2 fun θ _ ↦ hs (hmem θ)))
  have h3 := ENNReal.toReal_mono hfin h2
  rw [ENNReal.toReal_sum fun _ _ ↦ edist_ne_top _ _] at h3
  refine (Finset.sum_le_sum fun j hj ↦ ?_).trans h3
  have hj' := Finset.mem_range.1 hj
  rw [← dist_edist, dist_eq_norm]
  simp only [hu, hγ, min_eq_left hj'.le, min_eq_left (Nat.succ_le_of_lt hj'),
    Nat.succ_eq_add_one, le_refl]

/-- The same inside the disc, by the maximum principle. -/
private theorem sum_norm_sub_le_of_ball {Φ : ℂ → ℂ} (hd : DifferentiableOn ℂ Φ (ball 0 1))
    (hc : ContinuousOn Φ (closedBall 0 1)) {ℓ : ℝ} {n : ℕ} (a : ℕ → ℂ) (ha : ∀ j, ‖a j‖ = 1)
    (hb : ∀ z ∈ sphere (0 : ℂ) 1,
      ∑ j ∈ Finset.range n, ‖Φ (z * a (j + 1)) - Φ (z * a j)‖ ≤ ℓ)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ∑ j ∈ Finset.range n, ‖Φ (z * a (j + 1)) - Φ (z * a j)‖ ≤ ℓ := by
  set Δ : ℕ → ℂ → ℂ := fun j w ↦ Φ (w * a (j + 1)) - Φ (w * a j)
  set e : ℕ → ℂ := fun j ↦ (‖Δ j z‖ : ℂ) / Δ j z with he
  set G : ℂ → ℂ := fun w ↦ ∑ j ∈ Finset.range n, e j * Δ j w with hG
  have hmaps : ∀ j, MapsTo (fun w ↦ w * a j) (ball (0 : ℂ) 1) (ball 0 1) ∧
      MapsTo (fun w ↦ w * a j) (closedBall (0 : ℂ) 1) (closedBall 0 1) := fun j ↦
    ⟨fun w hw ↦ by simpa [ha] using hw, fun w hw ↦ by simpa [ha] using hw⟩
  have hGd : DiffContOnCl ℂ G (ball 0 1) := by
    refine ⟨?_, ?_⟩
    · refine DifferentiableOn.fun_sum fun j _ ↦ DifferentiableOn.const_mul ?_ _
      exact (hd.comp (by fun_prop) (hmaps _).1).sub (hd.comp (by fun_prop) (hmaps _).1)
    · rw [closure_ball _ one_ne_zero]
      refine continuousOn_finsetSum _ fun j _ ↦ continuousOn_const.mul ?_
      exact (hc.comp (by fun_prop) (hmaps _).2).sub (hc.comp (by fun_prop) (hmaps _).2)
  have he1 : ∀ j, ‖e j‖ ≤ 1 := fun j ↦ by
    rw [he, norm_div, Complex.norm_real, norm_norm]
    exact div_self_le_one _
  have hGb : ∀ w ∈ frontier (ball (0 : ℂ) 1), ‖G w‖ ≤ ℓ := by
    intro w hw
    rw [frontier_ball _ one_ne_zero] at hw
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦ ?_).trans (hb w hw))
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (he1 j)
  have hGz : G z = ((∑ j ∈ Finset.range n, ‖Δ j z‖ : ℝ) : ℂ) := by
    rw [hG, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases eq_or_ne (Δ j z) 0 with h | h
    · simp [h]
    · exact div_mul_cancel₀ _ h
  have h := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hGd hGb
    (subset_closure hz)
  rw [hGz, Complex.norm_real, Real.norm_of_nonneg
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)] at h
  exact h

/-- The difference quotients of `β` over a period have integral at most `ℓ`, if the polygons with
`n` equidistant vertices have length at most `ℓ`. -/
private theorem integral_norm_sub_div_le {β : ℝ → ℂ} (hβ : Continuous β) {ℓ h : ℝ} (hh : 0 < h)
    {n : ℕ} (hsum : ∀ θ, ∑ j ∈ Finset.range n, ‖β (θ + (j + 1 : ℕ) * h) - β (θ + j * h)‖ ≤ ℓ) :
    ∫ θ in (0 : ℝ)..(n * h), ‖β (θ + h) - β θ‖ / h ≤ ℓ := by
  set f : ℝ → ℝ := fun θ ↦ ‖β (θ + h) - β θ‖ with hf
  have hfc : Continuous f := by fun_prop
  have hsplit : ∫ θ in (0 : ℝ)..(n * h), f θ =
      ∫ θ in (0 : ℝ)..h, ∑ j ∈ Finset.range n, f (θ + j * h) := by
    have h1 := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := f)
      (a := fun j : ℕ ↦ (j : ℝ) * h) (n := n) fun _ _ ↦ hfc.intervalIntegrable _ _
    rw [Nat.cast_zero, zero_mul] at h1
    rw [← h1, intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [intervalIntegral.integral_comp_add_right, zero_add]
      congr 1
      push_cast; ring
    · exact fun j _ ↦ (hfc.comp (continuous_add_const _)).intervalIntegrable _ _
  have hbound : ∫ θ in (0 : ℝ)..h, ∑ j ∈ Finset.range n, f (θ + j * h) ≤
      ∫ _ in (0 : ℝ)..h, ℓ := by
    refine intervalIntegral.integral_mono_on hh.le (Continuous.intervalIntegrable
      (by fun_prop) _ _) intervalIntegrable_const fun θ _ ↦ ?_
    refine le_of_eq_of_le (Finset.sum_congr rfl fun j _ ↦ ?_) (hsum θ)
    simp only [hf]
    congr 3
    push_cast; ring
  rw [intervalIntegral.integral_div, div_le_iff₀ hh, hsplit]
  refine hbound.trans_eq ?_
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]

/-- The curves `Φ(|z| = r)` are not longer than the image of the unit circle. -/
private theorem integral_norm_deriv_circleMap_le {Φ : ℂ → ℂ} {s : Set ℂ}
    (hd : DifferentiableOn ℂ Φ (ball 0 1)) (hc : ContinuousOn Φ (closedBall 0 1))
    (hinj : InjOn Φ (sphere 0 1)) (hs : MapsTo Φ (sphere 0 1) s) (hfin : μH[1] s ≠ ∞)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) :
    ∫ θ in (0 : ℝ)..(2 * π), r * ‖deriv Φ (circleMap 0 r θ)‖ ≤ (μH[1] s).toReal := by
  set β : ℝ → ℂ := fun θ ↦ Φ (circleMap 0 r θ) with hβ
  have hβd := hasDerivAt_comp_circleMap hd hr0 hr
  have hβc : Continuous β := continuous_iff_continuousAt.2 fun θ ↦ (hβd θ).continuousAt
  set h : ℕ → ℝ := fun n ↦ 2 * π / (n + 1 : ℕ) with hh
  have hh0 : ∀ n, 0 < h n := fun n ↦ div_pos Real.two_pi_pos (by positivity)
  have hle : ∀ n, ∫ θ in (0 : ℝ)..(2 * π), ‖β (θ + h n) - β θ‖ / h n ≤ (μH[1] s).toReal := by
    intro n
    have hnh : (n + 1 : ℕ) * h n = 2 * π := by
      simp only [hh]; field_simp
    rw [← hnh]
    refine integral_norm_sub_div_le hβc (hh0 n) fun θ ↦ ?_
    have hrot : ∀ t, β (θ + t) = Φ (circleMap 0 r θ * circleMap 0 1 t) := fun t ↦ by
      simp only [hβ, circleMap_zero_mul, mul_one]
    simp only [hrot]
    have hz : circleMap 0 r θ ∈ ball (0 : ℂ) 1 :=
      closedBall_subset_ball hr (sphere_subset_closedBall (circleMap_mem_sphere 0 hr0 θ))
    exact sum_norm_sub_le_of_ball hd hc (fun j : ℕ ↦ circleMap 0 1 (j * h n))
      (fun _ ↦ by rw [norm_circleMap_zero, abs_one])
      (fun w hw ↦ sum_norm_sub_le_of_sphere hc hinj hs hfin n.succ_pos hw) hz
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : ℂ) r).exists_bound_of_continuousOn
    (f := deriv Φ) ((hd.deriv isOpen_ball).continuousOn.mono
      (sphere_subset_closedBall.trans (closedBall_subset_ball hr)))
  have hlip : ∀ x y, ‖β y - β x‖ ≤ r * C * ‖y - x‖ := fun x y ↦ by
    refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (fun θ _ ↦ (hβd θ).hasDerivWithinAt)
      (fun θ _ ↦ ?_) convex_univ (mem_univ x) (mem_univ y)
    rw [norm_deriv_comp_circleMap hr0]
    exact mul_le_mul_of_nonneg_left (hC _ (circleMap_mem_sphere 0 hr0 θ)) hr0
  have hlim : Tendsto (fun n ↦ ∫ θ in (0 : ℝ)..(2 * π), ‖β (θ + h n) - β θ‖ / h n) atTop
      (𝓝 (∫ θ in (0 : ℝ)..(2 * π), r * ‖deriv Φ (circleMap 0 r θ)‖)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ r * C)
      (Eventually.of_forall fun n ↦ (Continuous.aestronglyMeasurable (by fun_prop)))
      (Eventually.of_forall fun n ↦ Eventually.of_forall fun θ _ ↦ ?_)
      intervalIntegrable_const (Eventually.of_forall fun θ _ ↦ ?_)
    · rw [norm_div, norm_norm, Real.norm_of_nonneg (hh0 n).le, div_le_iff₀ (hh0 n)]
      refine (hlip θ (θ + h n)).trans_eq ?_
      rw [add_sub_cancel_left, Real.norm_of_nonneg (hh0 n).le]
    · have h0 : Tendsto h atTop (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n ↦ (hh0 n).ne'⟩
        exact (tendsto_const_div_atTop_nhds_zero_nat (2 * π)).comp (tendsto_add_atTop_nat 1)
      have h1 := ((hβd θ).tendsto_slope_zero.comp h0).norm
      rw [norm_deriv_comp_circleMap hr0] at h1
      refine h1.congr fun n ↦ ?_
      rw [Function.comp_apply, norm_smul, norm_inv, Real.norm_of_nonneg (hh0 n).le,
        inv_mul_eq_div]
  exact le_of_tendsto' hlim hle

/-! ### Cauchy integrals over the images of circles -/

/-- The image of a circle of radius `r < 1` avoids the image of the disc of radius `r`. -/
private theorem ne_of_mem_image_ball {Φ : ℂ → ℂ} (hinj : InjOn Φ (ball 0 1)) {r : ℝ} (hr : r < 1)
    {z w : ℂ} (hz : z ∈ sphere (0 : ℂ) r) (hw : w ∈ Φ '' ball 0 r) : Φ z ≠ w := by
  obtain ⟨y, hy, rfl⟩ := hw
  intro h
  have hz1 : z ∈ ball (0 : ℂ) 1 := sphere_subset_closedBall.trans (closedBall_subset_ball hr) hz
  have := hinj hz1 (ball_subset_ball hr.le hy) h
  rw [this, mem_sphere] at hz
  exact hz.not_lt (mem_ball.1 hy)

/-- **Cauchy's formula over the curve `Φ(|z| = r)`.** -/
private theorem circleIntegral_comp_mul_div {Φ h : ℂ → ℂ}
    (hd : DifferentiableOn ℂ Φ (ball 0 1)) (hinj : InjOn Φ (ball 0 1))
    (hh : DifferentiableOn ℂ h (Φ '' ball 0 1)) {r : ℝ} (hr : r < 1) {y : ℂ}
    (hy : y ∈ ball (0 : ℂ) r) :
    (∮ z in C(0, r), h (Φ z) * (deriv Φ z / (Φ z - Φ y))) = 2 * π * I * h (Φ y) := by
  have hr0 : 0 < r := (dist_nonneg).trans_lt hy
  have hsub : closedBall (0 : ℂ) r ⊆ ball 0 1 := closedBall_subset_ball hr
  have hy1 : y ∈ ball (0 : ℂ) 1 := ball_subset_ball hr.le hy
  have hnhds : ball (0 : ℂ) 1 ∈ 𝓝 y := isOpen_ball.mem_nhds hy1
  have hq : DifferentiableOn ℂ (dslope Φ y) (ball 0 1) :=
    (differentiableOn_dslope hnhds).2 hd
  have hq0 : ∀ z ∈ ball (0 : ℂ) 1, dslope Φ y z ≠ 0 := by
    intro z hz
    rcases eq_or_ne z y with rfl | hzy
    · rw [dslope_same]
      exact TauCeti.deriv_ne_zero_of_injOn hd isOpen_ball hinj hz
    · rw [dslope_of_ne _ hzy, slope_def_field]
      exact div_ne_zero (sub_ne_zero.2 fun h ↦ hzy (hinj hz hy1 h)) (sub_ne_zero.2 hzy)
  set F : ℂ → ℂ := fun z ↦ h (Φ z) * deriv Φ z / dslope Φ y z with hF
  have hFd : DifferentiableOn ℂ F (ball 0 1) :=
    ((hh.comp hd (mapsTo_image Φ _)).mul (hd.deriv isOpen_ball)).div hq hq0
  have hFy : F y = h (Φ y) := by
    simp only [hF, dslope_same]
    rw [mul_div_assoc, div_self (TauCeti.deriv_ne_zero_of_injOn hd isOpen_ball hinj hy1), mul_one]
  have hcauchy := (hFd.mono hsub).circleIntegral_sub_inv_smul hy
  rw [hFy, smul_eq_mul] at hcauchy
  rw [← hcauchy]
  refine circleIntegral.integral_congr hr0.le fun z hz ↦ ?_
  have hzy : z ≠ y := by
    rintro rfl
    exact (mem_sphere.1 hz).not_lt (mem_ball.1 hy)
  have h1 : Φ z - Φ y = (z - y) * dslope Φ y z := (sub_smul_dslope Φ y z).symm
  simp only [hF, smul_eq_mul, h1]
  field_simp

/-- A bound for an integral over `Φ(|z| = r)` of `F(z) dΦ(z) / (Φ(z) - p)`. -/
private theorem norm_circleIntegral_mul_div_le {Φ F : ℂ → ℂ}
    (hd : DifferentiableOn ℂ Φ (ball 0 1)) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) {p : ℂ}
    {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ) (hF : ∀ z ∈ sphere (0 : ℂ) r, ‖F z‖ ≤ M)
    (hp : ∀ z ∈ sphere (0 : ℂ) r, δ ≤ ‖Φ z - p‖) :
    ‖∮ z in C(0, r), F z * (deriv Φ z / (Φ z - p))‖ ≤
      M / δ * ∫ θ in (0 : ℝ)..(2 * π), r * ‖deriv Φ (circleMap 0 r θ)‖ := by
  have hmem : ∀ θ, circleMap 0 r θ ∈ sphere (0 : ℂ) r := circleMap_mem_sphere 0 hr0
  have hcont : Continuous fun θ ↦ deriv Φ (circleMap 0 r θ) :=
    (hd.deriv isOpen_ball).continuousOn.comp_continuous (continuous_circleMap 0 r) fun θ ↦
      closedBall_subset_ball hr (sphere_subset_closedBall (hmem θ))
  rw [← intervalIntegral.integral_const_mul, circleIntegral]
  refine intervalIntegral.norm_integral_le_of_norm_le (by positivity)
    (Eventually.of_forall fun θ _ ↦ ?_) (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [norm_smul, deriv_circleMap, norm_mul, norm_circleMap_zero, norm_I, mul_one,
    abs_of_nonneg hr0, norm_mul, norm_div]
  calc r * (‖F (circleMap 0 r θ)‖ *
        (‖deriv Φ (circleMap 0 r θ)‖ / ‖Φ (circleMap 0 r θ) - p‖))
      ≤ r * (M * (‖deriv Φ (circleMap 0 r θ)‖ / δ)) := by
        gcongr
        · exact hF _ (hmem θ)
        · exact hp _ (hmem θ)
    _ = M / δ * (r * ‖deriv Φ (circleMap 0 r θ)‖) := by ring

/-- Uniform continuity of `Φ` on the closed disc, in the radial direction. -/
private theorem exists_radius_norm_sub_radial_lt {Φ : ℂ → ℂ} (hc : ContinuousOn Φ (closedBall 0 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r₁ : ℝ, 0 ≤ r₁ ∧ r₁ < 1 ∧ ∀ r ∈ Ioo r₁ 1, ∀ z ∈ sphere (0 : ℂ) 1,
      ‖Φ (r * z) - Φ z‖ < ε := by
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_closedBall 0 1).uniformContinuousOn_of_continuous hc) ε hε
  refine ⟨max 0 (1 - δ), le_max_left _ _, max_lt one_pos (by linarith), fun r hr z hz ↦ ?_⟩
  have hr0 : 0 ≤ r := (le_max_left _ _).trans hr.1.le
  have hz1 : ‖z‖ = 1 := by simpa using hz
  rw [← dist_eq_norm]
  refine h _ ?_ _ (sphere_subset_closedBall hz) ?_
  · rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, hz1,
      mul_one]
    exact hr.2.le
  · rw [dist_eq_norm, show (r : ℂ) * z - z = ((r - 1 : ℝ) : ℂ) * z by push_cast; ring, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, hz1, mul_one, abs_sub_comm,
      abs_of_nonneg (by linarith [hr.2])]
    linarith [(le_max_right 0 (1 - δ)).trans_lt hr.1]

/-- The curves `Φ(|z| = r)` are asymptotically not closer to a point than the boundary. -/
private theorem exists_radius_infDist_sub_le {Φ : ℂ → ℂ} {s : Set ℂ}
    (hc : ContinuousOn Φ (closedBall 0 1)) (hs : MapsTo Φ (sphere 0 1) s) (p : ℂ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r₁ : ℝ, r₁ < 1 ∧ ∀ r ∈ Ioo r₁ 1, ∀ z ∈ sphere (0 : ℂ) r, infDist p s - ε ≤ ‖Φ z - p‖ := by
  obtain ⟨r₁, hr₁0, hr₁, h⟩ := exists_radius_norm_sub_radial_lt hc hε
  refine ⟨r₁, hr₁, fun r hr z hz ↦ ?_⟩
  have hr0 : 0 < r := hr₁0.trans_lt hr.1
  have hz1 : ‖z‖ = r := by simpa using hz
  have hu : z / r ∈ sphere (0 : ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, Real.norm_of_nonneg hr0.le, hz1,
      div_self hr0.ne']
  have h1 := h r hr _ hu
  rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hr0.ne')] at h1
  have h2 : infDist p s ≤ ‖Φ (z / r) - p‖ := by
    rw [← dist_eq_norm, dist_comm]; exact infDist_le_dist_of_mem (hs hu)
  have h3 := norm_sub_le_norm_sub_add_norm_sub (Φ (z / r)) (Φ z) p
  rw [norm_sub_rev (Φ (z / r)) (Φ z)] at h3
  linarith

/-! ### Estimates for the equality case of `ρ(g) ≤ 1` -/

/-- `|∮ dΦ / (Φ - p)| ≤ ∫ |dΦ| / |Φ - p|`. -/
private theorem norm_circleIntegral_comp_le (Φ : ℂ → ℂ) {r : ℝ} (hr0 : 0 ≤ r) (p : ℂ) :
    ‖∮ z in C(0, r), deriv Φ z / (Φ z - p)‖ ≤ ∫ θ in (0 : ℝ)..(2 * π),
      r * ‖deriv Φ (circleMap 0 r θ)‖ / ‖Φ (circleMap 0 r θ) - p‖ := by
  rw [circleIntegral]
  refine (intervalIntegral.norm_integral_le_integral_norm Real.two_pi_pos.le).trans_eq
    (intervalIntegral.integral_congr fun θ _ ↦ ?_)
  rw [norm_smul, deriv_circleMap, norm_mul, norm_circleMap_zero, norm_I, mul_one,
    abs_of_nonneg hr0, norm_div, mul_div_assoc]

/-- The distance between two points of `Φ(|z| = r)` is at most the length of an arc. -/
private theorem norm_sub_le_integral_circleMap {Φ : ℂ → ℂ}
    (hd : DifferentiableOn ℂ Φ (ball 0 1)) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) {a b : ℝ}
    (hab : a ≤ b) : ‖Φ (circleMap 0 r b) - Φ (circleMap 0 r a)‖ ≤
      ∫ θ in a..b, r * ‖deriv Φ (circleMap 0 r θ)‖ := by
  have hcont : Continuous fun θ ↦ deriv Φ (circleMap 0 r θ) * (circleMap 0 r θ * I) :=
    (continuous_deriv_circleMap hd hr0 hr).mul (by fun_prop)
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun θ _ ↦ hasDerivAt_comp_circleMap hd hr0 hr θ) (hcont.intervalIntegrable _ _)]
  refine (intervalIntegral.norm_integral_le_integral_norm hab).trans_eq
    (intervalIntegral.integral_congr fun θ _ ↦ ?_)
  exact norm_deriv_comp_circleMap hr0 θ

/-- If `Φ(|z| = r)` is at distance at least `d₁` of `p`, and at least `d₂ ≥ d₁` on an arc, the
integral of `|dΦ| / |Φ - p|` is bounded accordingly. -/
private theorem integral_div_le_of_arc {Φ : ℂ → ℂ} (hd : DifferentiableOn ℂ Φ (ball 0 1))
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) {p : ℂ} {α η d₁ d₂ : ℝ} (hd₁ : 0 < d₁) (h12 : d₁ ≤ d₂)
    (hη : 0 ≤ η) (hη2 : η ≤ 2 * π) (h₁ : ∀ θ, d₁ ≤ ‖Φ (circleMap 0 r θ) - p‖)
    (h₂ : ∀ θ ∈ Icc α (α + η), d₂ ≤ ‖Φ (circleMap 0 r θ) - p‖) :
    (∫ θ in (0 : ℝ)..(2 * π),
        r * ‖deriv Φ (circleMap 0 r θ)‖ / ‖Φ (circleMap 0 r θ) - p‖) ≤
      (∫ θ in (0 : ℝ)..(2 * π), r * ‖deriv Φ (circleMap 0 r θ)‖) / d₁ -
        (1 / d₁ - 1 / d₂) * ∫ θ in α..(α + η), r * ‖deriv Φ (circleMap 0 r θ)‖ := by
  set L : ℝ → ℝ := fun θ ↦ r * ‖deriv Φ (circleMap 0 r θ)‖ with hL
  set f : ℝ → ℝ := fun θ ↦ L θ / ‖Φ (circleMap 0 r θ) - p‖ with hf
  have hLc : Continuous L := (continuous_deriv_circleMap hd hr0 hr).norm.const_mul r
  have hL0 : ∀ θ, 0 ≤ L θ := fun θ ↦ mul_nonneg hr0 (norm_nonneg _)
  have hΦc : Continuous fun θ ↦ Φ (circleMap 0 r θ) := continuous_iff_continuousAt.2 fun θ ↦
    (hasDerivAt_comp_circleMap hd hr0 hr θ).continuousAt
  have hfc : Continuous f := hLc.div₀ (hΦc.sub continuous_const).norm
    fun θ ↦ (hd₁.trans_le (h₁ θ)).ne'
  have hper : ∀ g : ℝ → ℝ, Function.Periodic g (2 * π) →
      ∫ θ in (0 : ℝ)..(2 * π), g θ = ∫ θ in α..(α + 2 * π), g θ := fun g hg ↦ by
    simpa using hg.intervalIntegral_add_eq 0 α
  have hcm : Function.Periodic (circleMap 0 r) (2 * π) := periodic_circleMap 0 r
  rw [hper f fun θ ↦ by simp only [hf, hL, hcm θ], hper L fun θ ↦ by simp only [hL, hcm θ]]
  have hi : ∀ (g : ℝ → ℝ), Continuous g → ∀ a b, IntervalIntegrable g volume a b :=
    fun g hg a b ↦ hg.intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi f hfc α (α + η)) (hi f hfc _ _),
    ← intervalIntegral.integral_add_adjacent_intervals (hi L hLc α (α + η))
      (hi L hLc _ (α + 2 * π))]
  have hI : ∫ θ in α..(α + η), f θ ≤ (∫ θ in α..(α + η), L θ) / d₂ := by
    rw [← intervalIntegral.integral_div]
    refine intervalIntegral.integral_mono_on (by linarith) (hi f hfc _ _)
      ((hi L hLc _ _).div_const _) fun θ hθ ↦ ?_
    exact div_le_div_of_nonneg_left (hL0 θ) (hd₁.trans_le h12) (h₂ θ hθ)
  have hJ : ∫ θ in (α + η)..(α + 2 * π), f θ ≤ (∫ θ in (α + η)..(α + 2 * π), L θ) / d₁ := by
    rw [← intervalIntegral.integral_div]
    refine intervalIntegral.integral_mono_on (by linarith) (hi f hfc _ _)
      ((hi L hLc _ _).div_const _) fun θ _ ↦ ?_
    exact div_le_div_of_nonneg_left (hL0 θ) hd₁ (h₁ θ)
  refine (add_le_add hI hJ).trans_eq ?_
  ring

/-- If `|Φ - p| > d` at one point of the unit circle, then the same holds on the curves
`Φ(|z| = r)` along a fixed arc, whose length is bounded below. -/
private theorem exists_arc_far {Φ : ℂ → ℂ} (hc : ContinuousOn Φ (closedBall 0 1))
    (hinj : InjOn Φ (sphere 0 1)) {p ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1) {d : ℝ}
    (hd : d < ‖Φ ζ - p‖) :
    ∃ α η lam r₂ : ℝ, 0 < η ∧ η < 2 * π ∧ 0 < lam ∧ r₂ < 1 ∧ ∀ r ∈ Ioo r₂ 1,
      (∀ θ ∈ Icc α (α + η), d ≤ ‖Φ (circleMap 0 r θ) - p‖) ∧
        lam ≤ ‖Φ (circleMap 0 r (α + η)) - Φ (circleMap 0 r α)‖ := by
  have hmem : ∀ θ, circleMap 0 1 θ ∈ sphere (0 : ℂ) 1 := circleMap_mem_sphere 0 zero_le_one
  obtain ⟨α, hα⟩ : ∃ α, circleMap 0 1 α = ζ := by
    have : ζ ∈ range (circleMap 0 1) := by rwa [range_circleMap, abs_one]
    exact this
  obtain ⟨d', hd', hd'D⟩ := exists_between hd
  have hcont : Continuous fun θ ↦ ‖Φ (circleMap 0 1 θ) - p‖ :=
    ((hc.comp_continuous (continuous_circleMap 0 1) fun θ ↦
      sphere_subset_closedBall (hmem θ)).sub continuous_const).norm
  have hev : ∀ᶠ θ in 𝓝 α, d' < ‖Φ (circleMap 0 1 θ) - p‖ :=
    (hcont.tendsto α).eventually_const_lt (by rwa [hα])
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  set η : ℝ := min (δ / 2) π
  have hη : 0 < η := lt_min (by linarith) Real.pi_pos
  have hη2 : η < 2 * π := (min_le_right _ _).trans_lt (by linarith [Real.pi_pos])
  set lam : ℝ := ‖Φ (circleMap 0 1 (α + η)) - Φ (circleMap 0 1 α)‖ with hlam_def
  have hlam : 0 < lam := by
    refine norm_pos_iff.2 (sub_ne_zero.2 fun h ↦ ?_)
    have h1 := eq_of_circleMap_eq (c := 0) one_ne_zero
      (by rw [add_sub_cancel_left, abs_of_pos hη]; exact hη2) (hinj (hmem _) (hmem _) h)
    linarith
  obtain ⟨r₂, -, hr₂, h⟩ := exists_radius_norm_sub_radial_lt hc
    (ε := min (d' - d) (lam / 4)) (lt_min (by linarith) (by linarith))
  refine ⟨α, η, lam / 2, r₂, hη, hη2, by linarith, hr₂, fun r hr ↦ ?_⟩
  have hclose : ∀ θ, ‖Φ (circleMap 0 r θ) - Φ (circleMap 0 1 θ)‖ < min (d' - d) (lam / 4) := by
    intro θ
    have h1 := h r hr _ (hmem θ)
    rwa [show (r : ℂ) * circleMap 0 1 θ = circleMap 0 r θ by
      simp [circleMap_zero]] at h1
  refine ⟨fun θ hθ ↦ ?_, ?_⟩
  · have h1 : d' < ‖Φ (circleMap 0 1 θ) - p‖ := by
      refine hball ?_
      rw [Real.dist_eq, abs_of_nonneg (by linarith [hθ.1])]
      linarith [hθ.2, min_le_left (δ / 2) π]
    have h2 := (hclose θ).trans_le (min_le_left _ _)
    have h3 := norm_sub_le_norm_sub_add_norm_sub (Φ (circleMap 0 1 θ)) (Φ (circleMap 0 r θ)) p
    rw [norm_sub_rev (Φ (circleMap 0 1 θ)) (Φ (circleMap 0 r θ))] at h3
    linarith
  · have h1 := (hclose α).trans_le (min_le_right _ _)
    have h2 := (hclose (α + η)).trans_le (min_le_right _ _)
    have h3 := norm_sub_le_norm_sub_add_norm_sub (Φ (circleMap 0 1 (α + η)))
      (Φ (circleMap 0 r (α + η))) (Φ (circleMap 0 1 α))
    have h4 := norm_sub_le_norm_sub_add_norm_sub (Φ (circleMap 0 r (α + η)))
      (Φ (circleMap 0 r α)) (Φ (circleMap 0 1 α))
    rw [norm_sub_rev (Φ (circleMap 0 1 (α + η))) (Φ (circleMap 0 r (α + η)))] at h3
    rw [← hlam_def] at h3
    linarith

namespace Cell

/-- The length `l(∂g)` of the boundary. -/
def length (g : Cell) : ℝ := (μH[1] (frontier g.domain)).toReal

/-- The rotundity `ρ(g) = 2π dist(A, ∂g) / l(∂g)`. -/
def rotundity (g : Cell) : ℝ := 2 * π * infDist g.center (frontier g.domain) / g.length

/-- **Curves near the boundary.** There is a conformal map `Φ` of the unit disc onto `g` that
extends to a homeomorphism of the closures, and the curves `Φ(re^{iθ})`, `0 < r < 1`, have length at
most `l(∂g)`. -/
theorem exists_conformal_map (g : Cell) :
    ∃ Φ : ℂ → ℂ, DifferentiableOn ℂ Φ (ball 0 1) ∧ ContinuousOn Φ (closedBall 0 1) ∧
      BijOn Φ (ball 0 1) g.domain ∧ BijOn Φ (sphere 0 1) (frontier g.domain) ∧
      ∀ r ∈ Ioo (0 : ℝ) 1, ∫ θ in (0 : ℝ)..(2 * π), r * ‖deriv Φ (circleMap 0 r θ)‖ ≤ g.length := by
  have hg := g.isJordanDomain
  obtain ⟨Φ, hc, hd, hbij, e, he⟩ :=
    TauCeti.exists_homeomorph_closedBall_closure_of_isJordanCurve_frontier hg.isOpen
      hg.isConnected hg.isBounded (TauCeti.isJordanCurve_iff.2 hg.frontier)
  have hinj : InjOn Φ (closedBall 0 1) := fun x hx y hy hxy ↦ by
    have h : e ⟨x, hx⟩ = e ⟨y, hy⟩ := Subtype.ext (by rw [he, he]; exact hxy)
    exact congrArg Subtype.val (e.injective h)
  have hmaps : MapsTo Φ (sphere 0 1) (frontier g.domain) := by
    intro z hz
    have hz' : z ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hz
    rw [hg.isOpen.frontier_eq]
    refine ⟨he ⟨z, hz'⟩ ▸ (e ⟨z, hz'⟩).property, fun h ↦ ?_⟩
    obtain ⟨w, hw, hwz⟩ := hbij.surjOn h
    have := hinj (ball_subset_closedBall hw) hz' hwz
    exact (mem_sphere.1 hz).not_lt (mem_ball.1 (this ▸ hw))
  have hsurj : SurjOn Φ (sphere 0 1) (frontier g.domain) := by
    intro q hq
    rw [hg.isOpen.frontier_eq] at hq
    set z := e.symm ⟨q, hq.1⟩ with hz
    have hzq : Φ z = q := by rw [← he, hz, e.apply_symm_apply]
    refine ⟨z, ?_, hzq⟩
    rcases (mem_closedBall.1 z.property).lt_or_eq with h | h
    · exact absurd (hzq ▸ hbij.mapsTo (mem_ball.2 h)) hq.2
    · exact h
  have hinj' := hinj.mono sphere_subset_closedBall
  exact ⟨Φ, hd, hc, hbij, ⟨hmaps, hinj', hsurj⟩, fun r hr ↦
    integral_norm_deriv_circleMap_le hd hc hinj' hmaps g.length_ne_top hr.1.le hr.2⟩

/-- `l(∂g) > 0`. -/
theorem length_pos (g : Cell) : 0 < g.length := by
  obtain ⟨e⟩ := g.isJordanDomain.frontier
  have hpre : IsPreconnected (frontier g.domain) := by
    have : PreconnectedSpace (frontier g.domain) :=
      ⟨by
        rw [← e.symm.surjective.range_eq]
        exact isPreconnected_range e.symm.continuous⟩
    exact isPreconnected_iff_preconnectedSpace.2 this
  have hne : ((e.symm 1 : frontier g.domain) : ℂ) ≠ (e.symm (-1) : frontier g.domain) := by
    intro h
    exact Circle.neg_ne_self 1 (e.symm.injective (Subtype.ext h)).symm
  have h := ofReal_dist_le_hausdorffMeasure hpre (e.symm 1).property (e.symm (-1)).property
  have h0 : μH[1] (frontier g.domain) ≠ 0 := fun h0 ↦ by
    rw [h0, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h
    exact h.not_gt (dist_pos.2 hne)
  exact ENNReal.toReal_pos h0 g.length_ne_top

/-- The boundary of a cell is not empty. -/
private theorem frontier_nonempty (g : Cell) : (frontier g.domain).Nonempty := by
  obtain ⟨e⟩ := g.isJordanDomain.frontier
  exact ⟨_, (e.symm 1).property⟩

/-- `dist(A, ∂g) > 0`. -/
private theorem infDist_center_pos (g : Cell) : 0 < infDist g.center (frontier g.domain) := by
  refine (isClosed_frontier.notMem_iff_infDist_pos g.frontier_nonempty).1 fun h ↦ ?_
  rw [g.isJordanDomain.isOpen.frontier_eq] at h
  exact h.2 g.center_mem

/-- `ρ(g) > 0`. -/
theorem rotundity_pos (g : Cell) : 0 < g.rotundity :=
  div_pos (mul_pos Real.two_pi_pos g.infDist_center_pos) g.length_pos

/-- `ρ(g) ≤ 1`. -/
theorem rotundity_le_one (g : Cell) : g.rotundity ≤ 1 := by
  obtain ⟨Φ, hd, hc, hbij, hbd, hlen⟩ := g.exists_conformal_map
  set d := infDist g.center (frontier g.domain)
  have hd0 : 0 < d := g.infDist_center_pos
  obtain ⟨y, hy, hyA⟩ := hbij.surjOn g.center_mem
  have hkey : ∀ ε ∈ Ioo 0 d, 2 * π * (d - ε) ≤ g.length := by
    intro ε hε
    obtain ⟨r₁, hr₁, h₁⟩ := exists_radius_infDist_sub_le hc hbd.mapsTo g.center hε.1
    obtain ⟨r, hr, hr1⟩ := exists_between (max_lt hr₁ (mem_ball_zero_iff.1 hy))
    have hyr : y ∈ ball (0 : ℂ) r := mem_ball_zero_iff.2 ((le_max_right _ _).trans_lt hr)
    have hr0 : 0 < r := (norm_nonneg y).trans_lt (mem_ball_zero_iff.1 hyr)
    have h1 := circleIntegral_comp_mul_div (h := fun _ ↦ 1) hd hbij.injOn
      (differentiableOn_const 1) hr1 hyr
    have h2 := norm_circleIntegral_mul_div_le (F := fun _ ↦ 1) hd hr0.le hr1
      (p := g.center) zero_le_one (sub_pos.2 hε.2) (fun _ _ ↦ by simp)
      (h₁ r ⟨(le_max_left _ _).trans_lt hr, hr1⟩)
    rw [← hyA] at h2
    rw [h1, mul_one, norm_mul, norm_mul, norm_I, mul_one, Complex.norm_two,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le] at h2
    have h3 := h2.trans (mul_le_mul_of_nonneg_left (hlen r ⟨hr0, hr1⟩)
      (div_nonneg zero_le_one (sub_pos.2 hε.2).le))
    rwa [one_div, inv_mul_eq_div, le_div_iff₀ (sub_pos.2 hε.2)] at h3
  have h : 2 * π * d ≤ g.length := by
    have ht : Tendsto (fun ε ↦ 2 * π * (d - ε)) (𝓝[>] 0) (𝓝 (2 * π * d)) := by
      have : Continuous fun ε : ℝ ↦ 2 * π * (d - ε) := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    exact le_of_tendsto ht (by filter_upwards [Ioo_mem_nhdsGT hd0] using hkey)
  rw [rotundity, div_le_one g.length_pos]
  exact h

/-- A cell whose boundary lies on a circle centred at `A` is the disc. -/
private theorem domain_eq_ball_of_frontier_subset (g : Cell)
    (h : frontier g.domain ⊆ sphere g.center (infDist g.center (frontier g.domain))) :
    g.domain = ball g.center (infDist g.center (frontier g.domain)) := by
  have hd0 : 0 < infDist g.center (frontier g.domain) := g.infDist_center_pos
  set d := infDist g.center (frontier g.domain)
  have hopen := g.isJordanDomain.isOpen
  have hfr : ∀ x ∈ frontier g.domain, x ∉ g.domain := fun x hx hxg ↦ by
    rw [hopen.frontier_eq] at hx; exact hx.2 hxg
  have hsplit : ∀ s : Set ℂ, IsPreconnected s → Disjoint s (frontier g.domain) →
      (s ∩ g.domain).Nonempty → s ⊆ g.domain := by
    intro s hs hdisj hne
    refine hs.subset_left_of_subset_union hopen isClosed_closure.isOpen_compl
      (disjoint_compl_right.mono_left subset_closure) (fun x hx ↦ ?_) hne
    by_cases hxg : x ∈ g.domain
    · exact Or.inl hxg
    · refine Or.inr fun hcl ↦ hdisj.le_bot ⟨hx, ?_⟩
      rw [hopen.frontier_eq]; exact ⟨hcl, hxg⟩
  refine Subset.antisymm (fun x hx ↦ ?_) (hsplit _ (convex_ball _ _).isPreconnected ?_
    ⟨g.center, mem_ball_self hd0, g.center_mem⟩)
  · by_contra hxd
    rw [mem_ball, not_lt, dist_eq_norm] at hxd
    set ray : ℝ → ℂ := fun t ↦ g.center + t * (x - g.center) with hray
    have hx1 : ray 1 = x := by simp [hray]
    have hsub : ray '' Ici 1 ⊆ g.domain := by
      refine hsplit _ (isPreconnected_Ici.image _ (by fun_prop)) ?_
        ⟨x, ⟨1, self_mem_Ici, hx1⟩, hx⟩
      rw [disjoint_left]
      rintro _ ⟨t, ht, rfl⟩ hfront
      rcases (mem_Ici.1 ht).eq_or_lt with rfl | ht1
      · exact hfr _ hfront (hx1.symm ▸ hx)
      · have := h hfront
        rw [mem_sphere, dist_eq_norm] at this
        simp only [hray, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (zero_le_one.trans ht1.le)] at this
        nlinarith
    obtain ⟨R, hR⟩ := g.isJordanDomain.isBounded.subset_closedBall g.center
    have hR0 : 0 ≤ R := dist_nonneg.trans (mem_closedBall.1 (hR g.center_mem))
    have hxpos : 0 < ‖x - g.center‖ := hd0.trans_le hxd
    set t : ℝ := 1 + (R + 1) / ‖x - g.center‖ with ht
    have ht1 : 1 ≤ t := le_add_of_nonneg_right (div_nonneg (by linarith) hxpos.le)
    have := mem_closedBall.1 (hR (hsub ⟨t, ht1, rfl⟩))
    simp only [hray, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (zero_le_one.trans ht1)] at this
    rw [ht, add_mul, one_mul, div_mul_cancel₀ _ hxpos.ne'] at this
    linarith
  · exact disjoint_left.2 fun x hx hfront ↦
        (mem_ball'.1 hx).not_ge (infDist_le_dist_of_mem hfront)

/-- In the case `ρ(g) = 1` the boundary lies on the circle of radius `dist(A, ∂g)`. -/
private theorem frontier_subset_sphere (g : Cell) (hρ : g.rotundity = 1) :
    frontier g.domain ⊆ sphere g.center (infDist g.center (frontier g.domain)) := by
  set d := infDist g.center (frontier g.domain)
  have hd0 : 0 < d := g.infDist_center_pos
  have hℓ : g.length = 2 * π * d := ((div_eq_one_iff_eq g.length_pos.ne').1 hρ).symm
  obtain ⟨Φ, hd, hc, hbij, hbd, hlen⟩ := g.exists_conformal_map
  intro q₀ hq₀
  rw [mem_sphere, dist_eq_norm]
  refine le_antisymm (not_lt.1 fun hD ↦ ?_)
    (by rw [← dist_eq_norm, dist_comm]; exact infDist_le_dist_of_mem hq₀)
  obtain ⟨y, hy, hyA⟩ := hbij.surjOn g.center_mem
  obtain ⟨d2, hd2, hd2D⟩ := exists_between hD
  obtain ⟨ζ, hζ, hζq⟩ := hbd.surjOn hq₀
  obtain ⟨α, η, lam, r₂, hη, hη2, hlam, hr₂, harc⟩ :=
    exists_arc_far hc hbd.injOn hζ (p := g.center) (d := d2) (by rwa [hζq])
  have key : ∀ ε ∈ Ioo 0 d, 2 * π ≤
      2 * π * d / (d - ε) - (1 / (d - ε) - 1 / d2) * lam := by
    intro ε hε
    obtain ⟨r₁, hr₁, h₁⟩ := exists_radius_infDist_sub_le hc hbd.mapsTo g.center hε.1
    obtain ⟨r, hr, hr1⟩ := exists_between (max_lt (max_lt hr₁ hr₂) (mem_ball_zero_iff.1 hy))
    have hr₁r : r₁ < r := ((le_max_left _ _).trans (le_max_left _ _)).trans_lt hr
    have hr₂r : r₂ < r := ((le_max_right _ _).trans (le_max_left _ _)).trans_lt hr
    have hyr : y ∈ ball (0 : ℂ) r := mem_ball_zero_iff.2 ((le_max_right _ _).trans_lt hr)
    have hr0 : 0 < r := (norm_nonneg y).trans_lt (mem_ball_zero_iff.1 hyr)
    have h2π : 2 * π ≤ ∫ θ in (0 : ℝ)..(2 * π),
        r * ‖deriv Φ (circleMap 0 r θ)‖ / ‖Φ (circleMap 0 r θ) - g.center‖ := by
      have h1 := circleIntegral_comp_mul_div (h := fun _ ↦ 1) hd hbij.injOn
        (differentiableOn_const 1) hr1 hyr
      have h2 := norm_circleIntegral_comp_le Φ hr0.le g.center
      rw [← hyA] at h2 ⊢
      simp only [one_mul, mul_one] at h1
      rw [h1, norm_mul, norm_mul, norm_I, mul_one, Complex.norm_two, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le] at h2
      exact h2
    have hfar := harc r ⟨hr₂r, hr1⟩
    have hsplit := integral_div_le_of_arc hd hr0.le hr1 (p := g.center) (α := α)
      (sub_pos.2 hε.2) (by linarith [hε.1]) hη.le hη2.le
      (fun θ ↦ h₁ r ⟨hr₁r, hr1⟩ _ (circleMap_mem_sphere 0 hr0.le θ)) hfar.1
    have harclen : lam ≤ ∫ θ in α..(α + η), r * ‖deriv Φ (circleMap 0 r θ)‖ :=
      hfar.2.trans (norm_sub_le_integral_circleMap hd hr0.le hr1 (by linarith))
    have hA : (∫ θ in (0 : ℝ)..(2 * π), r * ‖deriv Φ (circleMap 0 r θ)‖) ≤ 2 * π * d :=
      hℓ ▸ hlen r ⟨hr0, hr1⟩
    have hcoef : 0 ≤ 1 / (d - ε) - 1 / d2 :=
      sub_nonneg.2 (one_div_le_one_div_of_le (sub_pos.2 hε.2) (by linarith [hε.1]))
    refine h2π.trans (hsplit.trans (sub_le_sub ?_ (mul_le_mul_of_nonneg_left harclen hcoef)))
    exact div_le_div_of_nonneg_right hA (sub_pos.2 hε.2).le
  have ht : Tendsto (fun ε ↦ 2 * π * d / (d - ε) - (1 / (d - ε) - 1 / d2) * lam) (𝓝[>] 0)
      (𝓝 (2 * π * d / (d - 0) - (1 / (d - 0) - 1 / d2) * lam)) := by
    have h0 : d - 0 ≠ 0 := by simpa using hd0.ne'
    have h1 : ContinuousAt (fun ε : ℝ ↦ 2 * π * d / (d - ε) - (1 / (d - ε) - 1 / d2) * lam) 0 := by
      fun_prop (disch := exact h0)
    exact h1.tendsto.mono_left nhdsWithin_le_nhds
  have h := ge_of_tendsto ht (by filter_upwards [Ioo_mem_nhdsGT hd0] using key)
  rw [sub_zero, mul_div_cancel_right₀ _ hd0.ne'] at h
  have : 0 < (1 / d - 1 / d2) * lam :=
    mul_pos (sub_pos.2 (one_div_lt_one_div_of_lt hd0 hd2)) hlam
  linarith

/-- `ρ(g) = 1` if and only if `g` is a disc with centre `A`. -/
theorem rotundity_eq_one_iff (g : Cell) :
    g.rotundity = 1 ↔ ∃ r : ℝ, 0 < r ∧ g.domain = ball g.center r := by
  constructor
  · intro h
    refine ⟨_, g.infDist_center_pos, g.domain_eq_ball_of_frontier_subset ?_⟩
    exact g.frontier_subset_sphere h
  · rintro ⟨r, hr, h⟩
    have hfr : frontier g.domain = sphere g.center r := by rw [h, frontier_ball _ hr.ne']
    have hdist : infDist g.center (frontier g.domain) = r := by
      refine le_antisymm ?_ ((le_infDist g.frontier_nonempty).2 fun w hw ↦ ?_)
      · obtain ⟨w, hw⟩ := g.frontier_nonempty
        refine (infDist_le_dist_of_mem hw).trans_eq ?_
        rw [hfr, mem_sphere] at hw
        rwa [dist_comm]
      · rw [hfr, mem_sphere] at hw
        rw [dist_comm, hw]
    have hlen : g.length ≤ 2 * π * r := by
      have himg : sphere g.center r ⊆ circleMap g.center r '' Icc 0 (2 * π) := by
        rw [← abs_of_pos hr, ← image_circleMap_Ioc, abs_of_pos hr]
        exact image_mono Ioc_subset_Icc_self
      have h1 := (lipschitzWith_circleMap g.center r).hausdorffMeasure_image_le zero_le_one
        (Icc 0 (2 * π))
      rw [ENNReal.rpow_one, hausdorffMeasure_real, Real.volume_Icc, sub_zero] at h1
      have h2 := (measure_mono (μ := μH[1]) himg).trans h1
      have h3 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top
        ENNReal.ofReal_ne_top) h2
      rw [ENNReal.toReal_mul, ENNReal.coe_toReal, Real.coe_nnabs, abs_of_pos hr,
        ENNReal.toReal_ofReal Real.two_pi_pos.le, mul_comm] at h3
      rwa [length, hfr]
    refine le_antisymm g.rotundity_le_one ?_
    rw [rotundity, one_le_div g.length_pos, hdist]
    exact hlen

/-! ### The proof of Lemma 1 -/

/-- A function analytic off the compact set `K` that vanishes at `∞` is, outside a compact
neighbourhood `T ⊆ U` of `K`, the Cauchy transform of a continuous function supported in `T`. -/
private theorem exists_eq_cauchyTransform {K U : Set ℂ} {φ : ℂ → ℂ} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) {L : Set ℂ} (hL : IsCompact L) (hUL : U ⊆ L)
    (hφ : DifferentiableOn ℂ φ Kᶜ) (hφ₀ : Tendsto φ (cocompact ℂ) (𝓝 0)) :
    ∃ (T : Set ℂ) (ρ : ℂ → ℂ), IsCompact T ∧ T ⊆ U ∧ Continuous ρ ∧ HasCompactSupport ρ ∧
      (∀ w ∉ T, ρ w = 0) ∧ ∀ w ∉ T, φ w = TauCeti.cauchyTransform ρ w := by
  obtain ⟨κ, hκ0, hκ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    (modelWithCornersSelf ℝ ℂ) (n := ⊤) hU.isClosed_compl hK.isClosed
    (disjoint_compl_left_iff_subset.2 hKU)
  have hκ : ContDiff ℝ (⊤ : ℕ∞) κ := κ.contMDiff.contDiff
  set T := tsupport κ
  have hTU : T ⊆ U := fun x hx ↦ by
    by_contra hxU
    exact notMem_tsupport_iff_eventuallyEq.2 (hκ0.filter_mono (nhds_le_nhdsSet hxU)) hx
  have hTc : IsCompact T := hL.of_isClosed_subset (isClosed_tsupport _) (hTU.trans hUL)
  have hKT : K ⊆ T := fun x hx ↦ by
    refine subset_tsupport _ ?_
    rw [Function.mem_support, (hκ1.self_of_nhdsSet x hx)]
    exact one_ne_zero
  set F : ℂ → ℂ := fun w ↦ (1 - (κ w : ℂ)) * φ w with hF
  have hFd : ContDiff ℝ (⊤ : ℕ∞) F := by
    refine contDiff_iff_contDiffAt.2 fun w ↦ ?_
    by_cases hw : w ∈ K
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [hκ1.filter_mono (nhds_le_nhdsSet hw)] with x hx
      simp [hF, hx]
    · have h1 : ContDiffAt ℂ (⊤ : ℕ∞) φ w :=
        (hφ.analyticAt (hK.isClosed.isOpen_compl.mem_nhds hw)).contDiffAt
      exact (contDiffAt_const.sub (ofRealCLM.contDiff.comp hκ).contDiffAt).mul
        (h1.restrict_scalars ℝ)
  have hFφ : ∀ w ∉ T, F =ᶠ[𝓝 w] φ := fun w hw ↦ by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hw] with x hx
    simp [hF, hx]
  set ρ : ℂ → ℂ := fun w ↦ TauCeti.conjWirtingerDeriv F w 1 with hρ
  have hρd : ContDiff ℝ 1 ρ := by
    simp only [hρ, TauCeti.conjWirtingerDeriv_apply]
    have : ContDiff ℝ 1 (fderiv ℝ F) := hFd.fderiv_right (WithTop.coe_le_coe.2 le_top)
    exact ((this.clm_apply contDiff_const).add
      ((this.clm_apply contDiff_const).const_smul I)).const_smul (2 : ℂ)⁻¹
  have hρ0 : ∀ w ∉ T, ρ w = 0 := fun w hw ↦ by
    have h1 : DifferentiableAt ℂ φ w :=
      hφ.differentiableAt (hK.isClosed.isOpen_compl.mem_nhds fun h ↦ hw (hKT h))
    simp only [hρ, (h1.congr_of_eventuallyEq (hFφ w hw)).conjWirtingerDeriv_eq_zero,
      zero_apply]
  have hρc : HasCompactSupport ρ := HasCompactSupport.intro hTc hρ0
  set u : ℂ → ℂ := fun w ↦ F w - TauCeti.cauchyTransform ρ w
  have hud : Differentiable ℂ u := fun w ↦ by
    have h1 : DifferentiableAt ℝ F w := (hFd.differentiable (by simp)) w
    have h2 : DifferentiableAt ℝ (TauCeti.cauchyTransform ρ) w :=
      ((hρc.contDiff_cauchyTransform (n := 1) hρd).differentiable one_ne_zero) w
    refine (TauCeti.differentiableAt_iff_conjWirtingerDeriv_eq_zero (h1.sub h2)).2 ?_
    refine ContinuousLinearMap.ext fun v ↦ ?_
    have h3 : TauCeti.conjWirtingerDeriv (F - TauCeti.cauchyTransform ρ) w 1 = 0 := by
      rw [TauCeti.conjWirtingerDeriv_sub h1 h2, sub_apply,
        hρc.conjWirtingerDeriv_cauchyTransform hρd, sub_eq_zero]
    rw [show v = v • (1 : ℂ) by simp, map_smulₛₗ, h3, smul_zero, zero_apply]
  have hu0 : Tendsto u (cocompact ℂ) (𝓝 0) := by
    have h1 : Tendsto F (cocompact ℂ) (𝓝 0) := by
      refine hφ₀.congr' ?_
      filter_upwards [hTc.compl_mem_cocompact] with w hw using (hFφ w hw).self_of_nhds.symm
    have h2 := hρc.tendsto_cauchyTransform_cobounded
      (hρd.continuous.integrable_of_hasCompactSupport hρc)
    rw [Metric.cobounded_eq_cocompact] at h2
    simpa using h1.sub h2
  refine ⟨T, ρ, hTc, hTU, hρd.continuous, hρc, hρ0, fun w hw ↦ ?_⟩
  rw [← (hFφ w hw).self_of_nhds, ← sub_eq_zero]
  exact hud.apply_eq_of_tendsto_cocompact w hu0

/-- Integrability of the integrand of the double integral in the proof of Lemma 1. -/
private theorem integrable_cauchy_kernel_prod {ρ : ℂ → ℂ} {u v : ℝ → ℂ} (hu : Continuous u)
    (hv : Continuous v) (hρi : Integrable ρ) (hρm : Measurable ρ) {δ B : ℝ} (hδ : 0 < δ) {p : ℂ}
    (hζ : ∀ θ ζ, ρ ζ ≠ 0 → δ ≤ ‖u θ - ζ‖) (hp : ∀ θ, δ ≤ ‖u θ - p‖) (hB : ∀ θ, ‖v θ‖ ≤ B)
    {s t : ℝ} : Integrable (Function.uncurry fun θ ζ ↦
      (u θ - ζ)⁻¹ * ρ ζ * (v θ / (u θ - p))) ((volume.restrict (uIoc s t)).prod volume) := by
  have : IsFiniteMeasure (volume.restrict (uIoc s t)) :=
    inferInstanceAs (IsFiniteMeasure (volume.restrict (Ioc (min s t) (max s t))))
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  refine ((hρi.norm.comp_snd (volume.restrict (uIoc s t))).const_mul (δ⁻¹ * (B / δ))).mono' ?_
    (Eventually.of_forall fun x ↦ ?_)
  · have h1 : Measurable fun x : ℝ × ℂ ↦ u x.1 := (hu.comp continuous_fst).measurable
    have h2 : Measurable fun x : ℝ × ℂ ↦ v x.1 := (hv.comp continuous_fst).measurable
    exact (((h1.sub measurable_snd).inv.mul (hρm.comp measurable_snd)).mul
      (h2.div (h1.sub_const p))).aestronglyMeasurable
  · obtain ⟨θ, ζ⟩ := x
    simp only [Function.uncurry_apply_pair]
    rcases eq_or_ne (ρ ζ) 0 with h0 | h0
    · simp [h0]
    have h1 := hζ θ ζ h0
    have h2 := hp θ
    rw [norm_mul, norm_mul, norm_inv, norm_div]
    calc ‖u θ - ζ‖⁻¹ * ‖ρ ζ‖ * (‖v θ‖ / ‖u θ - p‖) ≤ δ⁻¹ * ‖ρ ζ‖ * (B / δ) := by
          gcongr
          exact hB θ
      _ = δ⁻¹ * (B / δ) * ‖ρ ζ‖ := by ring

/-- `∮ φ(q) dq / (q - p) = 0` over `Φ(|z| = r)` if the singularities of `φ` and the point `p` are
inside the curve and `φ(∞) = 0`. -/
private theorem circleIntegral_comp_eq_zero {Φ φ : ℂ → ℂ} (hd : DifferentiableOn ℂ Φ (ball 0 1))
    (hinj : InjOn Φ (ball 0 1)) {r : ℝ} (hr0 : 0 < r) (hr : r < 1) {K : Set ℂ} (hK : IsCompact K)
    (hKU : K ⊆ Φ '' ball 0 r) (hφ : DifferentiableOn ℂ φ Kᶜ)
    (hφ₀ : Tendsto φ (cocompact ℂ) (𝓝 0)) {p : ℂ} (hp : p ∈ Φ '' ball 0 r) :
    (∮ z in C(0, r), φ (Φ z) * (deriv Φ z / (Φ z - p))) = 0 := by
  have hsub : closedBall (0 : ℂ) r ⊆ ball 0 1 := closedBall_subset_ball hr
  have hbsub : ball (0 : ℂ) r ⊆ ball 0 1 := ball_subset_ball hr.le
  have hopen : IsOpen (Φ '' ball 0 r) :=
    TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball (hd.mono hbsub)
      (hinj.mono hbsub)
  obtain ⟨T, ρ, hTc, hTU, hρc, hρs, hρ0, hφρ⟩ := exists_eq_cauchyTransform hK hopen hKU
    ((isCompact_closedBall (0 : ℂ) r).image_of_continuousOn (hd.continuousOn.mono hsub))
    (image_mono ball_subset_closedBall) hφ hφ₀
  set c : ℝ → ℂ := circleMap 0 r with hc
  have hmem : ∀ θ, c θ ∈ sphere (0 : ℂ) r := circleMap_mem_sphere 0 hr0.le
  have hΦc : Continuous fun θ ↦ Φ (c θ) := continuous_iff_continuousAt.2 fun θ ↦
    (hasDerivAt_comp_circleMap hd hr0.le hr θ).continuousAt
  have hΦ'c : Continuous fun θ ↦ deriv Φ (c θ) := continuous_deriv_circleMap hd hr0.le hr
  have hderiv : ∀ θ, deriv c θ = c θ * I := deriv_circleMap 0 r
  have hTU' : insert p T ⊆ Φ '' ball 0 r := insert_subset hp hTU
  obtain ⟨δ, hδ, hδle⟩ : ∃ δ > 0, ∀ x ∈ insert p T ×ˢ sphere (0 : ℂ) r, δ ≤ ‖Φ x.2 - x.1‖ := by
    refine ((hTc.insert p).prod (isCompact_sphere (0 : ℂ) r)).exists_forall_le' ?_ fun x hx ↦ ?_
    · exact ((hd.continuousOn.mono (sphere_subset_closedBall.trans hsub)).comp
        continuousOn_snd (fun x hx ↦ (mem_prod.1 hx).2) |>.sub continuousOn_fst).norm
    · exact norm_pos_iff.2 (sub_ne_zero.2 (ne_of_mem_image_ball hinj hr hx.2 (hTU' hx.1)))
  have hne : ∀ ζ ∈ Φ '' ball 0 r, ∀ θ, Φ (c θ) - ζ ≠ 0 := fun ζ hζ θ ↦
    sub_ne_zero.2 (ne_of_mem_image_ball hinj hr (hmem θ) hζ)
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : ℂ) r).exists_bound_of_continuousOn
    (f := deriv Φ) ((hd.deriv isOpen_ball).continuousOn.mono
      (sphere_subset_closedBall.trans hsub))
  set G : ℝ → ℂ → ℂ := fun θ ζ ↦
    (Φ (c θ) - ζ)⁻¹ * ρ ζ * (c θ * I * deriv Φ (c θ) / (Φ (c θ) - p)) with hG
  have hint : Integrable (Function.uncurry G)
      ((volume.restrict (uIoc 0 (2 * π))).prod volume) := by
    refine integrable_cauchy_kernel_prod hΦc (((continuous_circleMap 0 r).mul
      continuous_const).mul hΦ'c) (hρc.integrable_of_hasCompactSupport hρs) hρc.measurable hδ
      (fun θ ζ h0 ↦ ?_) (fun θ ↦ hδle (p, c θ) ⟨mem_insert _ _, hmem θ⟩) (B := r * C) fun θ ↦ ?_
    · exact hδle (ζ, c θ)
        ⟨mem_insert_of_mem _ (by_contra fun h ↦ h0 (hρ0 ζ h)), hmem θ⟩
    · rw [Pi.mul_apply, Pi.mul_apply, norm_mul, norm_mul, hc, norm_circleMap_zero, norm_I,
        mul_one, abs_of_nonneg hr0.le]
      exact mul_le_mul_of_nonneg_left (hC _ (hmem θ)) hr0.le
  have hLHS : (∮ z in C(0, r), φ (Φ z) * (deriv Φ z / (Φ z - p))) =
      (π : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), ∫ ζ, G θ ζ := by
    rw [circleIntegral, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hnot : Φ (c θ) ∉ T := fun h ↦
      ne_of_mem_image_ball hinj hr (hmem θ) (hTU h) rfl
    simp only [← hc, hderiv, smul_eq_mul, hG]
    rw [hφρ _ hnot, TauCeti.cauchyTransform_apply, integral_mul_const]
    simp only [smul_eq_mul]
    ring
  have hzero : ∀ᵐ ζ : ℂ, (∫ θ in (0 : ℝ)..(2 * π), G θ ζ) = 0 := by
    filter_upwards [volume.ae_ne p] with ζ hζp
    rcases eq_or_ne (ρ ζ) 0 with h0 | h0
    · simp [hG, h0]
    have hζ : ζ ∈ Φ '' ball 0 r := hTU (by_contra fun h ↦ h0 (hρ0 ζ h))
    have hci : ∀ w ∈ Φ '' ball 0 r,
        CircleIntegrable (fun z ↦ deriv Φ z / (Φ z - w)) 0 r ∧
          (∮ z in C(0, r), deriv Φ z / (Φ z - w)) = 2 * π * I := by
      intro w hw
      refine ⟨ContinuousOn.circleIntegrable hr0.le ?_, ?_⟩
      · refine ((hd.deriv isOpen_ball).continuousOn.mono
          (sphere_subset_closedBall.trans hsub)).div
          ((hd.continuousOn.mono (sphere_subset_closedBall.trans hsub)).sub continuousOn_const)
          fun z hz ↦ sub_ne_zero.2 (ne_of_mem_image_ball hinj hr hz hw)
      · obtain ⟨y, hy, rfl⟩ := hw
        simpa using circleIntegral_comp_mul_div (h := fun _ ↦ 1) hd hinj
          (differentiableOn_const 1) hr hy
    have h1 : (∫ θ in (0 : ℝ)..(2 * π), G θ ζ) = ∮ z in C(0, r), ρ ζ * (ζ - p)⁻¹ *
        (deriv Φ z / (Φ z - ζ) - deriv Φ z / (Φ z - p)) := by
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      have h2 := hne ζ hζ θ
      have h3 := hne p hp θ
      have h4 : ζ - p ≠ 0 := sub_ne_zero.2 hζp
      simp only [hG, ← hc, hderiv, smul_eq_mul]
      field_simp
      ring
    rw [h1, circleIntegral.integral_const_mul,
      circleIntegral.integral_sub (hci ζ hζ).1 (hci p hp).1,
      (hci ζ hζ).2, (hci p hp).2, sub_self, mul_zero]
  rw [hLHS, intervalIntegral_integral_swap hint, integral_eq_zero_of_ae hzero, mul_zero]

/-- A compact subset of a cell is inside all the curves `Φ(|z| = r)` with `r` near `1`. -/
private theorem exists_radius_subset_image {Φ : ℂ → ℂ} {g s : Set ℂ} {K : Set ℂ}
    (hc : ContinuousOn Φ (closedBall 0 1)) (hbij : BijOn Φ (ball 0 1) g)
    (hs : MapsTo Φ (sphere 0 1) s) (hgs : Disjoint g s) (hK : IsCompact K) (hKg : K ⊆ g) :
    ∃ r₀ : ℝ, r₀ < 1 ∧ ∀ r, r₀ < r → K ⊆ Φ '' ball 0 r := by
  set S := closedBall (0 : ℂ) 1 ∩ Φ ⁻¹' K
  have hSc : IsCompact S := (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_closedBall hK.isClosed) inter_subset_left
  have hS1 : ∀ z ∈ S, 0 < 1 - ‖z‖ := fun z hz ↦ by
    rcases (mem_closedBall_zero_iff.1 hz.1).lt_or_eq with h | h
    · exact sub_pos.2 h
    · exact absurd (hs (mem_sphere_zero_iff_norm.2 h)) (disjoint_left.1 hgs (hKg hz.2))
  obtain ⟨δ, hδ, h⟩ := hSc.exists_forall_le' (f := fun z ↦ 1 - ‖z‖)
    (by fun_prop) (a := 0) hS1
  refine ⟨1 - δ, by linarith, fun r hr w hw ↦ ?_⟩
  obtain ⟨z, hz, rfl⟩ := hbij.surjOn (hKg hw)
  refine ⟨z, mem_ball_zero_iff.2 ?_, rfl⟩
  have := h z ⟨ball_subset_closedBall hz, hw⟩
  linarith

/-- The estimate of Lemma 1 at one point. -/
private theorem norm_le_of_forall_norm_sub_le (g : Cell) {K : Set ℂ} (hK : IsCompact K)
    (hKg : K ⊆ g.domain) {φ h : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ Kᶜ)
    (hφ₀ : Tendsto φ (cocompact ℂ) (𝓝 0)) (hh : DifferentiableOn ℂ h g.domain) {M : ℝ}
    (hM : ∀ z ∈ g.domain \ K, ‖φ z - h z‖ ≤ M) {p : ℂ} (hp : p ∈ g.domain \ K) :
    ‖φ p‖ ≤ M + M * g.length / (2 * π * infDist p (frontier g.domain)) := by
  obtain ⟨Φ, hd, hc, hbij, hbd, hlen⟩ := g.exists_conformal_map
  set d := infDist p (frontier g.domain) with hd_def
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM p hp)
  have hd0 : 0 < d := by
    refine (isClosed_frontier.notMem_iff_infDist_pos g.frontier_nonempty).1 fun h ↦ ?_
    rw [g.isJordanDomain.isOpen.frontier_eq] at h
    exact h.2 hp.1
  have hgs : Disjoint g.domain (frontier g.domain) := by
    rw [disjoint_iff_inter_eq_empty, g.isJordanDomain.isOpen.inter_frontier_eq]
  obtain ⟨r₀, hr₀, hK₀⟩ := exists_radius_subset_image hc hbij hbd.mapsTo hgs
    (hK.insert p) (insert_subset hp.1 hKg)
  have key : ∀ ε ∈ Ioo 0 d, ‖h p‖ ≤ M * g.length / (2 * π * (d - ε)) := by
    intro ε hε
    obtain ⟨r₁, hr₁, h₁⟩ := exists_radius_infDist_sub_le hc hbd.mapsTo p hε.1
    obtain ⟨r, hr, hr1⟩ := exists_between (max_lt (max_lt hr₀ hr₁) one_half_lt_one)
    have hr₀r : r₀ < r := ((le_max_left _ _).trans (le_max_left _ _)).trans_lt hr
    have hr₁r : r₁ < r := ((le_max_right _ _).trans (le_max_left _ _)).trans_lt hr
    have hr0 : 0 < r := one_half_pos.trans ((le_max_right _ _).trans_lt hr)
    have hsphere : sphere (0 : ℂ) r ⊆ ball 0 1 :=
      sphere_subset_closedBall.trans (closedBall_subset_ball hr1)
    have hKr := hK₀ r hr₀r
    have hKU : K ⊆ Φ '' ball 0 r := (subset_insert _ _).trans hKr
    have hpU : p ∈ Φ '' ball 0 r := hKr (mem_insert _ _)
    have h1 := circleIntegral_comp_eq_zero hd hbij.injOn hr0 hr1 hK hKU hφ hφ₀ hpU
    have hmaps : MapsTo Φ (sphere (0 : ℂ) r) (g.domain \ K) := fun z hz ↦
      ⟨hbij.mapsTo (hsphere hz), fun hzK ↦
        ne_of_mem_image_ball hbij.injOn hr1 hz (hKU hzK) rfl⟩
    have h2 : (∮ z in C(0, r), h (Φ z) * (deriv Φ z / (Φ z - p))) = 2 * π * I * h p := by
      obtain ⟨y, hy, rfl⟩ := hpU
      exact circleIntegral_comp_mul_div hd hbij.injOn (hbij.image_eq ▸ hh) hr1 hy
    have hcont : ContinuousOn (fun z ↦ deriv Φ z / (Φ z - p)) (sphere (0 : ℂ) r) :=
      ((hd.deriv isOpen_ball).continuousOn.mono hsphere).div
        ((hd.continuousOn.mono hsphere).sub continuousOn_const)
        fun z hz ↦ sub_ne_zero.2 (ne_of_mem_image_ball hbij.injOn hr1 hz hpU)
    have hhc : ContinuousOn (fun z ↦ h (Φ z)) (sphere (0 : ℂ) r) :=
      hh.continuousOn.comp (hd.continuousOn.mono hsphere) fun z hz ↦ (hmaps hz).1
    have hφc : ContinuousOn (fun z ↦ φ (Φ z)) (sphere (0 : ℂ) r) :=
      hφ.continuousOn.comp (hd.continuousOn.mono hsphere) fun z hz ↦ (hmaps hz).2
    have h3 : (∮ z in C(0, r), (h (Φ z) - φ (Φ z)) * (deriv Φ z / (Φ z - p))) =
        2 * π * I * h p := by
      simp only [sub_mul]
      rw [circleIntegral.integral_sub, h1, h2, sub_zero]
      · exact (hhc.mul hcont).circleIntegrable hr0.le
      · exact (hφc.mul hcont).circleIntegrable hr0.le
    have h4 := norm_circleIntegral_mul_div_le (F := fun z ↦ h (Φ z) - φ (Φ z)) hd hr0.le hr1
      (p := p) hM0 (sub_pos.2 hε.2) (fun z hz ↦ by
        rw [norm_sub_rev]; exact hM _ (hmaps hz)) (h₁ r ⟨hr₁r, hr1⟩)
    rw [h3, norm_mul, norm_mul, norm_mul, norm_I, mul_one, Complex.norm_two,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le] at h4
    have h5 := h4.trans (mul_le_mul_of_nonneg_left (hlen r ⟨hr0, hr1⟩)
      (div_nonneg hM0 (sub_pos.2 hε.2).le))
    have hde : 0 < d - ε := sub_pos.2 hε.2
    rw [le_div_iff₀ (mul_pos Real.two_pi_pos hde)]
    rw [div_mul_eq_mul_div, le_div_iff₀ hde] at h5
    linarith
  have hhp : ‖h p‖ ≤ M * g.length / (2 * π * d) := by
    have ht : Tendsto (fun ε ↦ M * g.length / (2 * π * (d - ε))) (𝓝[>] 0)
        (𝓝 (M * g.length / (2 * π * (d - 0)))) := by
      have h0 : 2 * π * (d - 0) ≠ 0 := by
        rw [sub_zero]; exact (mul_pos Real.two_pi_pos hd0).ne'
      have h1 : ContinuousAt (fun ε : ℝ ↦ M * g.length / (2 * π * (d - ε))) 0 := by
        fun_prop (disch := exact h0)
      exact h1.tendsto.mono_left nhdsWithin_le_nhds
    rw [sub_zero] at ht
    exact ge_of_tendsto ht (by filter_upwards [Ioo_mem_nhdsGT hd0] using key)
  have := norm_le_norm_sub_add (φ p) (h p)
  linarith [hM p hp]

end Cell

/-- **Lemma 1.** Let `K` be a compact subset of the cell `g` with centre `A`, and `φ` a function
analytic in `ℂ \ K` with `φ(∞) = 0`. Then for every `h` analytic in `g`,
`sup_{g \ K} |φ - h| ≥ (ρ(g) / 2) limsup_{z → A} |φ(z)|`. (In the paper `A` is a boundary point of
`K`, which is the case of interest; the proof does not need it.) -/
theorem lemma1 (g : Cell) {K : Set ℂ} (hK : IsCompact K) (hKg : K ⊆ g.domain)
    {φ h : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ Kᶜ)
    (hφ₀ : Tendsto φ (cocompact ℂ) (𝓝 0)) (hh : DifferentiableOn ℂ h g.domain) :
    ENNReal.ofReal (g.rotundity / 2) * limsup (fun z ↦ ‖φ z‖ₑ) (𝓝[Kᶜ] g.center) ≤
      ⨆ z ∈ g.domain \ K, ‖φ z - h z‖ₑ := by
  set m := ⨆ z ∈ g.domain \ K, ‖φ z - h z‖ₑ
  rcases eq_or_ne m ∞ with htop | htop
  · rw [htop]; exact le_top
  set M := m.toReal with hM
  have hMle : ∀ z ∈ g.domain \ K, ‖φ z - h z‖ ≤ M := fun z hz ↦ by
    have h1 : ‖φ z - h z‖ₑ ≤ m := le_iSup₂ (f := fun z _ ↦ ‖φ z - h z‖ₑ) z hz
    simpa [hM] using ENNReal.toReal_mono htop h1
  rcases eq_or_neBot (𝓝[Kᶜ] g.center) with hbot | hbot
  · rw [hbot, limsup_bot, bot_eq_zero, mul_zero]; exact zero_le
  have hρ := g.rotundity_pos
  set d := infDist g.center (frontier g.domain)
  have hd0 : 0 < d := g.infDist_center_pos
  set B : ℂ → ℝ := fun p ↦ M + M * g.length / (2 * π * infDist p (frontier g.domain)) with hB
  have hBc : ContinuousAt B g.center := by
    have h0 : 2 * π * infDist g.center (frontier g.domain) ≠ 0 :=
      (mul_pos Real.two_pi_pos hd0).ne'
    have := continuous_infDist_pt (frontier g.domain)
    fun_prop (disch := exact h0)
  have hle : ∀ᶠ p in 𝓝[Kᶜ] g.center, ‖φ p‖ₑ ≤ ENNReal.ofReal (B p) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (g.isJordanDomain.isOpen.mem_nhds g.center_mem)] with p hpK hpg
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal
      (g.norm_le_of_forall_norm_sub_le hK hKg hφ hφ₀ hh hMle ⟨hpg, hpK⟩)
  have hlim : limsup (fun z ↦ ‖φ z‖ₑ) (𝓝[Kᶜ] g.center) ≤ ENNReal.ofReal (B g.center) :=
    (limsup_le_limsup hle).trans_eq
      ((ENNReal.tendsto_ofReal hBc.tendsto).mono_left nhdsWithin_le_nhds).limsup_eq
  refine (mul_le_mul_right hlim _).trans ?_
  have hB' : B g.center = M + M / g.rotundity := by
    have := g.length_pos.ne'
    simp only [hB, Cell.rotundity]
    field_simp
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_toReal htop, ← hM]
  refine ENNReal.ofReal_le_ofReal ?_
  have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
  have h1 : g.rotundity / 2 * B g.center = M * (g.rotundity + 1) / 2 := by
    rw [hB']; field_simp
  rw [h1]
  nlinarith [g.rotundity_le_one]

end SepSing
