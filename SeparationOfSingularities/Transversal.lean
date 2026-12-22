/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module


public import SeparationOfSingularities.Defs
import SeparationOfSingularities.Localization
import SeparationOfSingularities.Reduction
import SeparationOfSingularities.SectorSolution
import AnalysisToolkit.Complex.Wirtinger.Basic

/-!
# Transversal pairs

The results on transversal pairs that the paper quotes from [HN01] (Example 4.1 and Section 4.6,
Figure 6) and from Polyakov. The transversality at a common boundary point `p` is expressed with
cones instead of tangents of arcs: the points of `S₁` and `S₂` near `p` are separated by an angle,
and `O` has an exterior cone at `p`. Arcs of class `C¹` that meet at positive angles satisfy this.
The proof is the one of Section 1.6, with the reflected point `|z| e`, where `e` is the axis of the
exterior cone.

## Main results

* `isBSPair_of_isTransversalAt`: sets that are transversal at the common points of their closures
  form a bs-pair.
* `splitsBoundedly_of_isTransversalAt`: the same for two open sets (Figure 6).
* `polyakov_splitsBoundedly`: Polyakov's splitting for two half-discs.
* `splitsBoundedly_discs`: an example with two discs.
-/

@[expose] public section

open Complex Set MeasureTheory Metric Filter Topology UpperHalfPlane AnalysisToolkit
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

/-- The common points of the closures of two sets that are separated by an angle at each of them
are finitely many, if one of the sets is bounded. -/
private lemma finite_of_angle (hb : Bornology.IsBounded S₁)
    (ht : ∀ p ∈ closure S₁ ∩ closure S₂, IsTransversalAt O S₁ S₂ p) :
    (closure S₁ ∩ closure S₂).Finite := by
  have hK : IsCompact (closure S₁ ∩ closure S₂) :=
    hb.isCompact_closure.inter_right isClosed_closure
  refine hK.finite (isDiscrete_iff_forall_mem_exists_isOpen.2 fun p hp ↦ ?_)
  obtain ⟨c, δ, e, hc, hδ, -, h, -⟩ := ht p hp
  refine ⟨ball p δ, isOpen_ball, ?_⟩
  ext q
  constructor
  · rintro ⟨hq, hq1, hq2⟩
    by_contra hne
    have hd : 0 < ‖q - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    have h1 : q ∈ closure (S₁ ∩ ball p δ) := by
      simpa [inter_comm] using isOpen_ball.inter_closure ⟨hq, hq1⟩
    have h2 : q ∈ closure (S₂ ∩ ball p δ) := by
      simpa [inter_comm] using isOpen_ball.inter_closure ⟨hq, hq2⟩
    have hcl : IsClosed {x : ℂ × ℂ | c * ‖x.1 - p‖ ≤ ‖x.1 - x.2‖} := by
      apply isClosed_le <;> fun_prop
    have h3 : ((q, q) : ℂ × ℂ) ∈ closure ((S₁ ∩ ball p δ) ×ˢ (S₂ ∩ ball p δ)) := by
      rw [closure_prod_eq]; exact ⟨h1, h2⟩
    have hsub : (S₁ ∩ ball p δ) ×ˢ (S₂ ∩ ball p δ) ⊆
        {x : ℂ × ℂ | c * ‖x.1 - p‖ ≤ ‖x.1 - x.2‖} := by
      rintro ⟨x, y⟩ ⟨hx, hy⟩; exact h x hx y hy
    have h4 : c * ‖q - p‖ ≤ ‖q - q‖ := closure_minimal hsub hcl h3
    rw [sub_self, norm_zero] at h4
    nlinarith
  · rintro rfl
    exact ⟨mem_ball_self hδ, hp⟩

/-- The cutoff `χ₀` of the sector: `0` where `infDist z S / ‖z‖ ≤ d / 3` and `1` where it is at
least `2 d / 3`. -/
private noncomputable def angleCutoff (S : Set ℂ) (d : ℝ) (z : ℂ) : ℝ :=
  max 0 (min 1 (3 * (infDist z S / ‖z‖) / d - 1))

private lemma angleCutoff_mem_Icc (S : Set ℂ) (d : ℝ) (z : ℂ) : angleCutoff S d z ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- `χ₀` is `12 / (d ‖z‖)`-Lipschitz on the disc of radius `‖z‖ / 2` centred at `z ≠ 0`. -/
private lemma lipschitzOnWith_angleCutoff {S : Set ℂ} {d : ℝ} (hd : 0 < d)
    (h0 : (0 : ℂ) ∈ closure S) {z : ℂ} (hz : z ≠ 0) :
    LipschitzOnWith (Real.toNNReal (12 / (d * ‖z‖))) (angleCutoff S d) (ball z (‖z‖ / 2)) := by
  have : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hnorm (a : ℂ) (ha : a ∈ ball z (‖z‖ / 2)) : ‖z‖ / 2 ≤ ‖a‖ := by
    rw [mem_ball_iff_norm] at ha
    have := norm_sub_norm_le z a
    rw [norm_sub_rev] at this
    linarith
  have hle (a : ℂ) : infDist a S ≤ ‖a‖ := by
    have := infDist_le_dist_of_mem (x := a) h0
    rwa [infDist_closure, dist_zero_right] at this
  refine LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_
  have han : 0 < ‖a‖ := lt_of_lt_of_le (by positivity) (hnorm a ha)
  have hbn : 0 < ‖b‖ := lt_of_lt_of_le (by positivity) (hnorm b hb)
  have hq : |infDist a S / ‖a‖ - infDist b S / ‖b‖| ≤ 4 * ‖a - b‖ / ‖z‖ := by
    have h1 : |infDist a S - infDist b S| ≤ ‖a - b‖ := by
      have := (lipschitz_infDist_pt S).dist_le_mul a b
      rwa [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm] at this
    have h2 : |‖b‖ - ‖a‖| ≤ ‖a - b‖ := by
      rw [norm_sub_rev a b]; exact abs_norm_sub_norm_le _ _
    have h3 : |infDist b S / ‖b‖| ≤ 1 := by
      rw [abs_of_nonneg (div_nonneg infDist_nonneg hbn.le)]
      exact div_le_one_of_le₀ (hle b) hbn.le
    have e : infDist a S / ‖a‖ - infDist b S / ‖b‖ =
        (infDist a S - infDist b S) / ‖a‖ + infDist b S / ‖b‖ * ((‖b‖ - ‖a‖) / ‖a‖) := by
      field_simp
      ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_div (infDist a S - infDist b S), abs_div (‖b‖ - ‖a‖), abs_of_pos han]
    calc _ ≤ ‖a - b‖ / ‖a‖ + 1 * (‖a - b‖ / ‖a‖) := by gcongr
      _ = 2 * ‖a - b‖ / ‖a‖ := by ring
      _ ≤ 2 * ‖a - b‖ / (‖z‖ / 2) := by gcongr; exact hnorm a ha
      _ = 4 * ‖a - b‖ / ‖z‖ := by ring
  rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, dist_eq_norm]
  rw [angleCutoff, angleCutoff, max_comm 0, max_comm 0]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
  have e : 3 * (infDist a S / ‖a‖) / d - 1 - (3 * (infDist b S / ‖b‖) / d - 1) =
      3 / d * (infDist a S / ‖a‖ - infDist b S / ‖b‖) := by ring
  rw [e, abs_mul, abs_of_pos (div_pos three_pos hd)]
  refine (mul_le_mul_of_nonneg_left hq (by positivity)).trans_eq ?_
  field_simp
  ring

/-- The cutoff `χ = χ₀ χ₁`: it is locally Lipschitz off `0`, `|∇χ| ≤ M / |z|`, and `∇χ = 0` for
`|z| > δ / 2`. -/
private lemma exists_fderiv_angleCutoff_mul_le {S : Set ℂ} {d δ : ℝ} (hd : 0 < d) (hδ : 0 < δ)
    (h0 : (0 : ℂ) ∈ closure S) (χ₁ : ContDiffBump (0 : ℂ)) (hout : χ₁.rOut = δ / 2) :
    LocallyLipschitzOn {0}ᶜ (fun z ↦ angleCutoff S d z * χ₁ z) ∧
      ∃ M : ℝ, 0 ≤ M ∧ (∀ z : ℂ, z ≠ 0 →
        ‖fderiv ℝ (fun w ↦ angleCutoff S d w * χ₁ w) z‖ ≤ M / ‖z‖) ∧
          ∀ z : ℂ, δ / 2 < ‖z‖ → fderiv ℝ (fun w ↦ angleCutoff S d w * χ₁ w) z = 0 := by
  obtain ⟨L, hL⟩ := (χ₁.contDiff (n := 1)).lipschitzWith_of_hasCompactSupport
    χ₁.hasCompactSupport one_ne_zero
  set χ : ℂ → ℝ := fun w ↦ angleCutoff S d w * χ₁ w with hχ
  have hlip (z : ℂ) (hz : z ≠ 0) :
      LipschitzOnWith (Real.toNNReal (12 / (d * ‖z‖)) + L) χ (ball z (‖z‖ / 2)) := by
    refine LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_
    have h1 := (lipschitzOnWith_angleCutoff hd h0 hz).dist_le_mul a ha b hb
    have h2 := hL.dist_le_mul a b
    have ha0 := angleCutoff_mem_Icc S d a
    have hbI : |χ₁ b| ≤ 1 := by
      rw [abs_of_nonneg χ₁.nonneg]; exact χ₁.le_one
    have haI : |angleCutoff S d a| ≤ 1 := by
      rw [abs_of_nonneg ha0.1]; exact ha0.2
    rw [Real.dist_eq] at h1 h2 ⊢
    have e : χ a - χ b = angleCutoff S d a * (χ₁ a - χ₁ b) +
        (angleCutoff S d a - angleCutoff S d b) * χ₁ b := by
      simp only [hχ]; ring
    rw [e, NNReal.coe_add, add_mul, add_comm (_ * dist a b)]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact (mul_le_mul haI h2 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    · rw [abs_mul]
      exact (mul_le_mul h1 hbI (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
  have hzero (z : ℂ) (hz : δ / 2 < ‖z‖) : fderiv ℝ χ z = 0 := by
    have : χ =ᶠ[𝓝 z] fun _ ↦ 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with w hw
      have : χ₁ w = 0 := χ₁.zero_of_le_dist (by rw [hout, dist_zero_right]; exact le_of_lt hw)
      simp [hχ, this]
    rw [this.fderiv_eq, fderiv_fun_const, Pi.zero_apply]
  refine ⟨fun z (hz : z ≠ 0) ↦ ?_, 12 / d + L * (δ / 2), by positivity, fun z hz ↦ ?_, hzero⟩
  · exact ⟨_, _, mem_nhdsWithin_of_mem_nhds
      (ball_mem_nhds z (half_pos (norm_pos_iff.2 hz))), hlip z hz⟩
  have hzn : 0 < ‖z‖ := norm_pos_iff.2 hz
  rcases le_or_gt ‖z‖ (δ / 2) with h | h
  · refine (norm_fderiv_le_of_lipschitzOn ℝ (ball_mem_nhds z (half_pos hzn)) (hlip z hz)).trans ?_
    rw [NNReal.coe_add, Real.coe_toNNReal _ (by positivity), add_div]
    refine add_le_add (le_of_eq (by field_simp)) ?_
    rw [le_div_iff₀ hzn]
    exact mul_le_mul_of_nonneg_left h L.coe_nonneg
  · rw [hzero z h, norm_zero]
    positivity

/-- The reflected point `|z| e` stays away from `ζ ∈ O`, by the exterior cone at `0`. -/
private lemma le_norm_sub_reflected {c δ : ℝ} {e ζ z : ℂ} (hc : 0 < c) (he : ‖e‖ = 1)
    (hcone : ‖ζ‖ < δ → ∀ t : ℝ, 0 ≤ t → c * t ≤ ‖ζ - t * e‖) (hz : ‖z‖ ≤ δ / 2) :
    min (1 / 3) (1 / (1 + 2 / c)) * (‖ζ‖ + ‖z‖) ≤ ‖ζ - ‖z‖ * e‖ := by
  set D := ‖ζ - ‖z‖ * e‖
  have : 0 ≤ D := norm_nonneg _
  have hze : ‖(‖z‖ : ℂ) * e‖ = ‖z‖ := by
    rw [norm_mul, he, mul_one, norm_real, norm_norm]
  have htri : ‖ζ‖ ≤ D + ‖z‖ := by
    have := norm_le_norm_sub_add ζ (‖z‖ * e)
    rwa [hze] at this
  have hsum : 0 ≤ ‖ζ‖ + ‖z‖ := by positivity
  rcases lt_or_ge ‖ζ‖ δ with h | h
  · refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hsum).trans ?_
    have h1 : c * ‖z‖ ≤ D := hcone h _ (norm_nonneg z)
    have h2 : ‖z‖ ≤ D / c := by rw [le_div_iff₀ hc, mul_comm]; exact h1
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity),
      show D * (1 + 2 / c) = D + 2 * (D / c) by ring]
    linarith
  · refine (mul_le_mul_of_nonneg_right (min_le_left _ _) hsum).trans ?_
    have := norm_nonneg z
    linarith

/-- The explicit solution of Section 1.6 for the cutoff `χ`, with the reflected point `|z| e`:
`∂̄u = f ∂̄χ` has a bounded solution in `O`. -/
private lemma exists_bounded_solution_of_cutoff {S : Set ℂ} (hO : IsOpen O) (h0O : (0 : ℂ) ∉ O)
    (hS : IsRelClosed S O) {c δ M : ℝ} {e : ℂ} (hc : 0 < c) (he : ‖e‖ = 1) (hM0 : 0 ≤ M)
    {χ : ℂ → ℝ} (hM : ∀ z ∈ O, ‖fderiv ℝ χ z‖ ≤ M / ‖z‖)
    (hMz : ∀ z : ℂ, δ / 2 < ‖z‖ → fderiv ℝ χ z = 0) (hdS : ∀ z ∈ S, dbar (cplx χ) z = 0)
    (hcone : ∀ ζ ∈ O ∩ ball (0 : ℂ) δ, ∀ t : ℝ, 0 ≤ t → c * t ≤ ‖ζ - t * e‖)
    {f : ℂ → ℂ} (hf : IsHInf f (O \ S)) :
    ∃ u : ℂ → ℂ, IsWeakDbarSol O u (fun z ↦ f z * dbar (cplx χ) z) ∧
      ∃ M : ℝ, ∀ᵐ z ∂volume.restrict O, ‖u z‖ ≤ M := by
  have hOS : IsOpen (O \ S) := hS.isOpen_diff hO
  set ρ : ℂ → ℂ := (O \ S).indicator fun z ↦ f z * dbar (cplx χ) z with hρ
  have hρO : ∀ z ∈ O, ρ z = f z * dbar (cplx χ) z := by
    intro z hz
    by_cases h : z ∈ S
    · have h' : z ∉ O \ S := fun h' ↦ h'.2 h
      rw [hρ, indicator_of_notMem h', hdS z h, mul_zero]
    · have h' : z ∈ O \ S := ⟨hz, h⟩
      exact indicator_of_mem h' _
  obtain ⟨B, hB⟩ := hf.exists_bound
  have hfd (z : ℂ) : 2 * ‖dbar (cplx χ) z‖ = ‖fderiv ℝ χ z‖ := two_mul_norm_dbar_cplx χ z
  have hρ0 : ∀ z, ρ z ≠ 0 → z ∈ O \ S ∧ ‖z‖ ≤ δ / 2 := by
    intro z hz
    have hzm : z ∈ O \ S := mem_of_indicator_ne_zero hz
    refine ⟨hzm, not_lt.1 fun h ↦ hz ?_⟩
    have := hfd z
    rw [hMz z h, norm_zero] at this
    have : dbar (cplx χ) z = 0 := norm_eq_zero.1 (by linarith)
    rw [hρO z hzm.1, this, mul_zero]
  have hρb : ∀ z, ‖ρ z‖ ≤ |B| * M / ‖z‖ := by
    intro z
    by_cases h : ρ z = 0
    · rw [h, norm_zero]; positivity
    have hzm := (hρ0 z h).1
    have h1 : ‖dbar (cplx χ) z‖ ≤ M / ‖z‖ := by
      have := hM z hzm.1
      rw [← hfd] at this
      linarith [norm_nonneg (dbar (cplx χ) z)]
    rw [hρO z hzm.1, norm_mul, mul_div_assoc]
    exact mul_le_mul ((hB z hzm).trans (le_abs_self B)) h1 (norm_nonneg _) (abs_nonneg _)
  have hρm : AEStronglyMeasurable ρ volume := by
    refine (aestronglyMeasurable_indicator_iff hOS.measurableSet).2
      ((hf.differentiableOn.continuousOn.aestronglyMeasurable hOS.measurableSet).mul ?_)
    exact (measurable_dbar _).aestronglyMeasurable
  have hρi : Integrable ρ := integrable_of_norm_le_div_norm hρm hρb (R := δ / 2)
    fun z hz ↦ mem_closedBall_zero_iff.2 (hρ0 z hz).2
  -- the explicit solution of Section 1.6 with the reflected point `|z| e`
  set s : ℂ → ℂ := fun z ↦ ‖z‖ * e with hs_def
  have hs : Measurable s := (by fun_prop : Continuous s).measurable
  have hsn (z : ℂ) : ‖s z‖ = ‖z‖ := by rw [hs_def]; simp [he]
  set c' := min (1 / 3 : ℝ) (1 / (1 + 2 / c))
  have hc' : 0 < c' := lt_min (by norm_num) (by positivity)
  have hfar : ∀ ζ ∈ O, ∀ z, ρ z ≠ 0 → c' * (‖ζ‖ + ‖z‖) ≤ ‖ζ - s z‖ := fun ζ hζ z hz ↦
    le_norm_sub_reflected hc he (fun h ↦ hcone ζ ⟨hζ, mem_ball_zero_iff.2 h⟩) (hρ0 z hz).2
  have hweak := isWeakDbarSol_sectorSolution (s := s) (ρ := ρ) hO h0O hs hsn hρi hc'
    fun ζ hζ ↦ .of_forall fun z hz ↦ le_trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg z)) hc'.le) (hfar ζ hζ z hz)
  obtain ⟨N, hN⟩ := exists_norm_sectorSolution_le (s := s) (ρ := ρ) (O := O) hs hsn hρi
    (.of_forall hρb) hc' fun ζ hζ ↦ .of_forall (hfar ζ hζ)
  exact ⟨sectorSolution s ρ, hweak.congr hO.measurableSet (eqOn_refl _ _) hρO, N,
    (ae_restrict_iff' hO.measurableSet).2 (.of_forall hN)⟩

/-- The vertex of an exterior cone is not in the open set. -/
private lemma zero_notMem_of_cone (hO : IsOpen O) {c δ : ℝ} {e : ℂ} (hc : 0 < c) (hδ : 0 < δ)
    (he : ‖e‖ = 1) (hcone : ∀ ζ ∈ O ∩ ball (0 : ℂ) δ, ∀ t : ℝ, 0 ≤ t → c * t ≤ ‖ζ - t * e‖) :
    (0 : ℂ) ∉ O := by
  intro h
  obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.1 (hO.inter isOpen_ball) 0 ⟨h, mem_ball_self hδ⟩
  have hn : ‖((r / 2 : ℝ) : ℂ) * e‖ = r / 2 := by
    rw [norm_mul, he, mul_one, norm_real, Real.norm_of_nonneg (by positivity)]
  have hmem := hrO (show ((r / 2 : ℝ) : ℂ) * e ∈ ball 0 r by
    rw [mem_ball_zero_iff, hn]; exact half_lt_self hr)
  have := hcone _ hmem (r / 2) (by positivity)
  rw [sub_self, norm_zero] at this
  nlinarith

/-- The cutoff `χ = χ₀ χ₁` of the sector is `0` in a neighbourhood of `S₁` and `1` in a
neighbourhood of `S₂`, if the two sets are separated by an angle at `0`. -/
private lemma exists_nhds_angleCutoff {c δ : ℝ} (hc : 0 < c) (h0S₁ : (0 : ℂ) ∉ S₁)
    (h0S₂ : (0 : ℂ) ∉ S₂) (hS₁ : S₁ ⊆ closedBall 0 (δ / 8)) (hS₂ : S₂ ⊆ closedBall 0 (δ / 8))
    (h0 : (0 : ℂ) ∈ closure S₁)
    (hang : ∀ z ∈ S₁ ∩ ball 0 δ, ∀ w ∈ S₂ ∩ ball 0 δ, c * ‖z‖ ≤ ‖z - w‖)
    (χ₁ : ContDiffBump (0 : ℂ)) (hin : χ₁.rIn = δ / 4) :
    ∃ U₁ U₂ : Set ℂ, IsOpen U₁ ∧ IsOpen U₂ ∧ S₁ ⊆ U₁ ∧ S₂ ⊆ U₂ ∧
      (∀ z ∈ U₁, angleCutoff S₁ (c / (1 + c)) z * χ₁ z = 0) ∧
      ∀ z ∈ U₂, angleCutoff S₁ (c / (1 + c)) z * χ₁ z = 1 := by
  set d := c / (1 + c) with hd_def
  have hd : 0 < d := by positivity
  set q : ℂ → ℝ := fun z ↦ infDist z S₁ / ‖z‖ with hq
  have hqc : ContinuousOn q {0}ᶜ :=
    (continuous_infDist_pt S₁).continuousOn.div continuous_norm.continuousOn
      fun z hz ↦ norm_ne_zero_iff.2 hz
  set U₁ : Set ℂ := {0}ᶜ ∩ q ⁻¹' Iio (d / 3)
  set U₂ : Set ℂ := ({0}ᶜ ∩ q ⁻¹' Ioi (2 * d / 3)) ∩ ball 0 (δ / 4)
  have hU₁o : IsOpen U₁ := hqc.isOpen_inter_preimage isOpen_compl_singleton isOpen_Iio
  have hU₂o : IsOpen U₂ :=
    (hqc.isOpen_inter_preimage isOpen_compl_singleton isOpen_Ioi).inter isOpen_ball
  have hSU₁ : S₁ ⊆ U₁ := fun z hz ↦ by
    refine ⟨fun h ↦ h0S₁ (h ▸ hz), ?_⟩
    simp only [mem_preimage, mem_Iio, hq, infDist_zero_of_mem hz, zero_div]
    positivity
  have hSU₂ : S₂ ⊆ U₂ := by
    intro w hw
    have hw0 : w ≠ 0 := fun h ↦ h0S₂ (h ▸ hw)
    have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw0
    have hwδ : ‖w‖ ≤ δ / 8 := mem_closedBall_zero_iff.1 (hS₂ hw)
    have hdist : d * ‖w‖ ≤ infDist w S₁ := by
      refine (le_infDist (closure_nonempty_iff.1 ⟨0, h0⟩)).2 fun z hz ↦ ?_
      have hzδ : ‖z‖ ≤ δ / 8 := mem_closedBall_zero_iff.1 (hS₁ hz)
      have hz' := hang z ⟨hz, mem_ball_zero_iff.2 (by linarith)⟩ w
        ⟨hw, mem_ball_zero_iff.2 (by linarith)⟩
      have htri : ‖w‖ ≤ ‖z - w‖ + ‖z‖ := by
        have := norm_le_norm_sub_add w z
        rwa [norm_sub_rev] at this
      rw [dist_eq_norm, norm_sub_rev, hd_def, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left htri hc.le]
    refine ⟨⟨hw0, ?_⟩, mem_ball_zero_iff.2 (by linarith)⟩
    have : d ≤ q w := (le_div_iff₀ hwn).2 hdist
    exact lt_of_lt_of_le (by linarith) this
  refine ⟨U₁, U₂, hU₁o, hU₂o, hSU₁, hSU₂, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · have hz' : q z < d / 3 := hz.2
    have : 3 * q z / d - 1 ≤ 0 := by
      rw [sub_nonpos, div_le_one hd]; linarith
    have : angleCutoff S₁ d z = 0 := max_eq_left ((min_le_right _ _).trans this)
    rw [this, zero_mul]
  · have hz' : 2 * d / 3 < q z := hz.1.2
    have : 1 ≤ 3 * q z / d - 1 := by
      rw [le_sub_iff_add_le, le_div_iff₀ hd]; linarith
    have h1 : angleCutoff S₁ d z = 1 := by
      change max 0 (min 1 (3 * q z / d - 1)) = 1
      rw [min_eq_left this, max_eq_right zero_le_one]
    have h2 : χ₁ z = 1 := χ₁.one_of_mem_closedBall (hin.symm ▸ ball_subset_closedBall hz.2)
    rw [h1, h2, mul_one]

/-- The situation at one transversal point, placed at `0`. -/
private lemma isBSPair_of_transversal_zero (hO : IsOpen O) (h₁ : IsRelClosed S₁ O)
    (h₂ : IsRelClosed S₂ O) {c δ : ℝ} {e : ℂ} (hc : 0 < c) (hδ : 0 < δ) (he : ‖e‖ = 1)
    (hS₁ : S₁ ⊆ closedBall 0 (δ / 8)) (hS₂ : S₂ ⊆ closedBall 0 (δ / 8))
    (h0 : (0 : ℂ) ∈ closure S₁)
    (hang : ∀ z ∈ S₁ ∩ ball 0 δ, ∀ w ∈ S₂ ∩ ball 0 δ, c * ‖z‖ ≤ ‖z - w‖)
    (hcone : ∀ ζ ∈ O ∩ ball (0 : ℂ) δ, ∀ t : ℝ, 0 ≤ t → c * t ≤ ‖ζ - t * e‖) :
    IsBSPair O S₁ S₂ := by
  have h0O := zero_notMem_of_cone hO hc hδ he hcone
  have hne : ∀ z ∈ O, z ≠ 0 := fun z hz h ↦ h0O (h ▸ hz)
  have hd : 0 < c / (1 + c) := by positivity
  set χ₁ : ContDiffBump (0 : ℂ) := ⟨δ / 4, δ / 2, by positivity, by linarith⟩
  obtain ⟨hlip, M, hM0, hM, hMz⟩ :=
    exists_fderiv_angleCutoff_mul_le (S := S₁) hd hδ h0 χ₁ rfl
  obtain ⟨U₁, U₂, hU₁o, hU₂o, hSU₁, hSU₂, hχ₁', hχ₂'⟩ :=
    exists_nhds_angleCutoff hc (fun h ↦ h0O (h₁.subset h)) (fun h ↦ h0O (h₂.subset h))
      hS₁ hS₂ h0 hang χ₁ rfl
  set χ : ℂ → ℝ := fun w ↦ angleCutoff S₁ (c / (1 + c)) w * χ₁ w
  have hχlip : LocallyLipschitzOn O χ := hlip.mono fun z hz ↦ hne z hz
  have hχb : ∃ C : ℝ, ∀ z ∈ O, |χ z| ≤ C := by
    refine ⟨1, fun z _ ↦ ?_⟩
    have h01 := angleCutoff_mem_Icc S₁ (c / (1 + c)) z
    rw [abs_of_nonneg (mul_nonneg h01.1 χ₁.nonneg)]
    exact (mul_le_mul h01.2 χ₁.le_one χ₁.nonneg zero_le_one).trans_eq (one_mul _)
  refine isBSPair_of_exists_bounded_solution hO h₁ h₂ hχlip hχb hU₁o hU₂o hSU₁ hSU₂
    (fun z hz ↦ hχ₁' z hz.2) (fun z hz ↦ hχ₂' z hz.2) fun f hf ↦ ?_
  -- `∂̄χ = 0` on `S₁ ∪ S₂`
  have hdS : ∀ z ∈ S₁ ∪ S₂, dbar (cplx χ) z = 0 := by
    intro z hz
    have key : ∀ (U : Set ℂ) (a : ℝ), IsOpen U → z ∈ U → (∀ w ∈ U, χ w = a) →
        dbar (cplx χ) z = 0 := by
      intro U a hU hzU h
      have : cplx χ =ᶠ[𝓝 z] fun _ ↦ (a : ℂ) := by
        filter_upwards [hU.mem_nhds hzU] with w hw
        rw [cplx_apply, h w hw]
      rw [dbar_congr this, dbar_const]
    rcases hz with hz | hz
    · exact key U₁ 0 hU₁o (hSU₁ hz) hχ₁'
    · exact key U₂ 1 hU₂o (hSU₂ hz) hχ₂'
  exact exists_bounded_solution_of_cutoff hO h0O (h₁.union h₂) hc he hM0
    (fun z hz ↦ hM z (hne z hz)) hMz hdS hcone hf

/-- The situation at one transversal point `p`: the sets are near `p` and `p ∈ Clos S₁`. -/
private lemma isBSPair_of_transversal_point (hO : IsOpen O) (h₁ : IsRelClosed S₁ O)
    (h₂ : IsRelClosed S₂ O) {p e : ℂ} {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) (he : ‖e‖ = 1)
    (hS₁ : S₁ ⊆ closedBall p (δ / 8)) (hS₂ : S₂ ⊆ closedBall p (δ / 8)) (hp : p ∈ closure S₁)
    (hang : ∀ z ∈ S₁ ∩ ball p δ, ∀ w ∈ S₂ ∩ ball p δ, c * ‖z - p‖ ≤ ‖z - w‖)
    (hcone : ∀ ζ ∈ O ∩ ball p δ, ∀ t : ℝ, 0 ≤ t → c * t ≤ ‖ζ - (p + t * e)‖) :
    IsBSPair O S₁ S₂ := by
  set φ : ℂ → ℂ := fun z ↦ z - p
  set ψ : ℂ → ℂ := fun z ↦ z + p with hψ
  have hψφ (z : ℂ) : ψ (φ z) = z := sub_add_cancel z p
  have hφψ (z : ℂ) : φ (ψ z) = z := add_sub_cancel_right z p
  have himg (A : Set ℂ) : φ '' A = ψ ⁻¹' A :=
    congrFun (image_eq_preimage_of_inverse hψφ hφψ) A
  have hψc : Continuous ψ := by fun_prop
  have hrel : ∀ S, IsRelClosed S O → IsRelClosed (φ '' S) (φ '' O) := by
    rintro S ⟨F, hF, rfl⟩
    exact ⟨ψ ⁻¹' F, hF.preimage hψc, by rw [himg, himg, preimage_inter]⟩
  refine (isBSPair_image_iff (O := O) (O' := φ '' O) (φ := φ) (ψ := ψ) (by fun_prop) (by fun_prop)
    (mapsTo_image φ O) (by rintro _ ⟨z, hz, rfl⟩; rwa [hψφ]) (fun z _ ↦ hψφ z) (fun z _ ↦ hφψ z)
    h₁.subset h₂.subset).1 ?_
  have hball (z : ℂ) (r : ℝ) : ψ z ∈ ball p r ↔ z ∈ ball 0 r := by
    simp [hψ, dist_eq_norm]
  have hcball : ∀ A : Set ℂ, A ⊆ closedBall p (δ / 8) → φ '' A ⊆ closedBall 0 (δ / 8) := by
    rintro A hA _ ⟨z, hz, rfl⟩
    have := hA hz
    rw [mem_closedBall_iff_norm] at this
    rwa [mem_closedBall_zero_iff]
  refine isBSPair_of_transversal_zero (himg O ▸ hO.preimage hψc) (hrel _ h₁) (hrel _ h₂)
    hc hδ he (hcball _ hS₁) (hcball _ hS₂) ?_ ?_ ?_
  · have := image_closure_subset_closure_image (by fun_prop : Continuous φ)
      (mem_image_of_mem φ hp)
    rwa [show φ p = 0 from sub_self p] at this
  · rw [himg, himg]
    rintro z ⟨hz, hzb⟩ w ⟨hw, hwb⟩
    have := hang (ψ z) ⟨hz, (hball _ _).2 hzb⟩ (ψ w) ⟨hw, (hball _ _).2 hwb⟩
    simpa [hψ] using this
  · rw [himg]
    rintro ζ ⟨hζ, hζb⟩ t ht
    have := hcone (ψ ζ) ⟨hζ, (hball _ _).2 hζb⟩ t ht
    rwa [show ψ ζ - (p + t * e) = ζ - t * e by simp only [hψ]; ring] at this

/-- The union of two bs-problems that are localized in disjoint closed sets: preseparation. -/
private lemma isBSPair_inter_union (hO : IsOpen O) (h₁ : IsRelClosed S₁ O)
    (h₂ : IsRelClosed S₂ O) {D E : Set ℂ} (hD : IsClosed D) (hE : IsClosed E) {κ : ℂ → ℝ}
    (hκ : ContDiff ℝ 1 κ) (hc : HasCompactSupport κ) (hκD : D ⊆ interior {z | κ z = 1})
    (hκE : Disjoint (tsupport κ) E)
    (hbD : IsBSPair O (S₁ ∩ D) (S₂ ∩ D)) (hbE : IsBSPair O (S₁ ∩ E) (S₂ ∩ E)) :
    IsBSPair O (S₁ ∩ (D ∪ E)) (S₂ ∩ (D ∪ E)) := by
  intro f hf
  rw [← union_inter_distrib_right] at hf
  obtain ⟨T, r, hT, hr, hfTr⟩ := exists_preseparation hO ((h₁.union h₂).inter (hD.union hE)) hf
    hκ hc
  have hTD : IsHInf T (O \ (S₁ ∩ D ∪ S₂ ∩ D)) := by
    refine hT.mono fun z ⟨hzO, hz⟩ ↦ ?_
    by_cases h : z ∈ tsupport κ
    · refine .inr ⟨hzO, fun ⟨hS, hzDE⟩ ↦ hz ?_⟩
      rw [← union_inter_distrib_right]
      exact ⟨hS, hzDE.resolve_right (disjoint_left.1 hκE h)⟩
    · exact .inl h
  have hrE : IsHInf r (O \ (S₁ ∩ E ∪ S₂ ∩ E)) := by
    refine hr.mono fun z ⟨hzO, hz⟩ ↦ ⟨hzO, fun ⟨⟨hS, hzDE⟩, hzκ⟩ ↦ hz ?_⟩
    rw [← union_inter_distrib_right]
    exact ⟨hS, hzDE.resolve_left fun h ↦ hzκ (hκD h)⟩
  obtain ⟨T₁, T₂, hT₁, hT₂, hTe⟩ := hbD T hTD
  obtain ⟨r₁, r₂, hr₁, hr₂, hre⟩ := hbE r hrE
  have hsub (S : Set ℂ) : O \ (S ∩ (D ∪ E)) ⊆ O \ (S ∩ D) ∧ O \ (S ∩ (D ∪ E)) ⊆ O \ (S ∩ E) :=
    ⟨sdiff_subset_sdiff_right (inter_subset_inter_right _ subset_union_left),
      sdiff_subset_sdiff_right (inter_subset_inter_right _ subset_union_right)⟩
  refine ⟨fun z ↦ T₁ z + r₁ z, fun z ↦ T₂ z + r₂ z, (hT₁.mono (hsub S₁).1).add
    (hr₁.mono (hsub S₁).2), (hT₂.mono (hsub S₂).1).add (hr₂.mono (hsub S₂).2), fun z hz ↦ ?_⟩
  have hzO : z ∈ O := hz.1
  have h1 : z ∉ S₁ ∩ (D ∪ E) := fun h ↦ hz.2 (.inl h)
  have h2 : z ∉ S₂ ∩ (D ∪ E) := fun h ↦ hz.2 (.inr h)
  have hz' : z ∈ O \ ((S₁ ∪ S₂) ∩ (D ∪ E)) :=
    ⟨hzO, fun ⟨h, h'⟩ ↦ h.elim (fun h ↦ h1 ⟨h, h'⟩) fun h ↦ h2 ⟨h, h'⟩⟩
  rw [hfTr z hz', hTe z ⟨hzO, fun h ↦ h.elim (fun h ↦ h1 ⟨h.1, .inl h.2⟩)
    fun h ↦ h2 ⟨h.1, .inl h.2⟩⟩, hre z ⟨hzO, fun h ↦ h.elim (fun h ↦ h1 ⟨h.1, .inr h.2⟩)
    fun h ↦ h2 ⟨h.1, .inr h.2⟩⟩]
  ring

/-- **Transversal pairs ([HN01]).** Let `S₁`, `S₂` be disjoint and relatively closed in the open set
`O`, `S₁` bounded. If `S₁`, `S₂` are transversal at all the common points of their closures (there
are finitely many such points), then `(S₁, S₂)` is a bs-pair in `O`. -/
theorem isBSPair_of_isTransversalAt (hO : IsOpen O) (h₁ : IsRelClosed S₁ O)
    (h₂ : IsRelClosed S₂ O) (hb : Bornology.IsBounded S₁) (hd : Disjoint S₁ S₂)
    (ht : ∀ p ∈ closure S₁ ∩ closure S₂, IsTransversalAt O S₁ S₂ p) :
    IsBSPair O S₁ S₂ := by
  have hk := finite_of_angle hb ht
  set k := closure S₁ ∩ closure S₂
  choose! c δ e hc hδ he hang hcone using ht
  -- one radius for the disjoint discs around the common points
  have hrad : ∃ r : ℝ, 0 < r ∧ (∀ p ∈ k, r ≤ δ p / 8) ∧
      ∀ p ∈ k, ∀ q ∈ k, p ≠ q → 5 * r ≤ dist p q := by
    have h1 : ∀ᶠ r : ℝ in 𝓝[>] 0, (∀ p ∈ k, r ≤ δ p / 8) ∧
        ∀ p ∈ k, ∀ q ∈ k, p ≠ q → 5 * r ≤ dist p q := by
      refine nhdsWithin_le_nhds (((eventually_all_finite hk).2 fun p hp ↦
        eventually_le_nhds (by linarith [hδ p hp])).and ?_)
      refine (eventually_all_finite hk).2 fun p _ ↦ (eventually_all_finite hk).2 fun q _ ↦ ?_
      rcases eq_or_ne p q with rfl | hpq
      · exact .of_forall fun _ h ↦ absurd rfl h
      filter_upwards [eventually_le_nhds (div_pos (dist_pos.2 hpq) (by norm_num : (0 : ℝ) < 5))]
        with r hr _
      linarith
    obtain ⟨r, hr, hr0⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨r, hr0, hr⟩
  obtain ⟨r, hr, hrδ, hrk⟩ := hrad
  set v : Set ℂ → Set ℂ := fun F ↦ ⋃ p ∈ F, closedBall p r with hv
  have hvc (F : Set ℂ) (hF : F.Finite) : IsClosed (v F) :=
    hF.isClosed_biUnion fun _ _ ↦ isClosed_closedBall
  refine (isBSPair_inter_iff hO h₁ h₂ hb hd (hvc k hk) fun p hp ↦ ?_).1 ?_
  · exact mem_interior.2 ⟨ball p r, (ball_subset_closedBall.trans
      (subset_biUnion_of_mem (u := fun q ↦ closedBall q r) hp)), isOpen_ball, mem_ball_self hr⟩
  suffices ∀ F : Set ℂ, F.Finite → F ⊆ k → IsBSPair O (S₁ ∩ v F) (S₂ ∩ v F) from
    this k hk Subset.rfl
  intro F hF
  induction F, hF using Set.Finite.induction_on with
  | empty =>
    intro _ f hf
    have e0 : v ∅ = ∅ := by simp [hv]
    simp only [e0, inter_empty, union_self, sdiff_empty] at hf ⊢
    exact ⟨f, fun _ ↦ 0, hf, ⟨differentiableOn_const 0, 0, fun _ _ ↦ by simp⟩,
      fun _ _ ↦ (add_zero _).symm⟩
  | @insert p F hpF hF ih =>
    intro hsub
    obtain ⟨hpk, hFk⟩ := insert_subset_iff.1 hsub
    have e1 : v (insert p F) = closedBall p r ∪ v F := by
      simp only [hv, biUnion_insert]
    rw [e1]
    have hfar : ∀ q ∈ F, 5 * r ≤ dist p q := fun q hq ↦
      hrk p hpk q (hFk hq) fun h ↦ hpF (h ▸ hq)
    have hdisj : ∀ s : ℝ, s ≤ 3 * r → Disjoint (closedBall p s) (v F) := by
      intro s hs
      refine disjoint_iUnion₂_right.2 fun q hq ↦ closedBall_disjoint_closedBall ?_
      linarith [hfar q hq]
    set κ : ContDiffBump p := ⟨2 * r, 3 * r, by positivity, by linarith⟩
    have hκD : closedBall p r ⊆ interior {z | κ z = 1} := by
      refine (closedBall_subset_ball (by linarith : r < 2 * r)).trans
        (interior_maximal (fun z hz ↦ ?_) isOpen_ball)
      exact κ.one_of_mem_closedBall (ball_subset_closedBall hz)
    refine isBSPair_inter_union hO h₁ h₂ isClosed_closedBall (hvc F hF) κ.contDiff
      κ.hasCompactSupport hκD (κ.tsupport_eq ▸ hdisj _ le_rfl) ?_ (ih hFk)
    have hr8 := hrδ p hpk
    have hD : IsClosed (closedBall p r) := isClosed_closedBall
    refine isBSPair_of_transversal_point hO (h₁.inter hD) (h₂.inter hD) (hc p hpk) (hδ p hpk)
      (he p hpk) (inter_subset_right.trans (closedBall_subset_closedBall hr8))
      (inter_subset_right.trans (closedBall_subset_closedBall hr8)) ?_
      (fun z hz w hw ↦ hang p hpk z ⟨hz.1.1, hz.2⟩ w ⟨hw.1.1, hw.2⟩) (hcone p hpk)
    refine closure_mono (show ball p r ∩ S₁ ⊆ S₁ ∩ closedBall p r from
      fun z hz ↦ ⟨hz.2, ball_subset_closedBall hz.1⟩) ?_
    exact isOpen_ball.inter_closure ⟨mem_ball_self hr, hpk.1⟩

/-- **The situation of Figure 6 ([HN01], Example 4.1 and Section 4.6).** Let `G₁`, `G₂` be open
sets, `G₂` bounded, whose boundaries cross transversally, in the sense that `G₂ \ G₁` and `G₁ \ G₂`
are transversal in `G₁ ∪ G₂` at the common points of their closures. Then every function of `H^∞(G₁
∩ G₂)` splits. -/
theorem splitsBoundedly_of_isTransversalAt (hG₁ : IsOpen G₁) (hG₂ : IsOpen G₂)
    (hb : Bornology.IsBounded G₂)
    (ht : ∀ p ∈ closure (G₂ \ G₁) ∩ closure (G₁ \ G₂),
      IsTransversalAt (G₁ ∪ G₂) (G₂ \ G₁) (G₁ \ G₂) p) :
    SplitsBoundedly G₁ G₂ := by
  have e1 : (G₁ ∪ G₂) \ (G₂ \ G₁) = G₁ := by
    ext z; simp only [Set.mem_sdiff, mem_union]; tauto
  have e2 : (G₁ ∪ G₂) \ (G₁ \ G₂) = G₂ := by
    ext z; simp only [Set.mem_sdiff, mem_union]; tauto
  have h := isBSPair_of_isTransversalAt (hG₁.union hG₂)
    ((isRelClosed_iff (hG₁.union hG₂)).2
      ⟨sdiff_subset.trans subset_union_right, e1.symm ▸ hG₁⟩)
    ((isRelClosed_iff (hG₁.union hG₂)).2
      ⟨sdiff_subset.trans subset_union_left, e2.symm ▸ hG₂⟩)
    (hb.subset sdiff_subset) (disjoint_left.2 fun _ h h' ↦ h.2 h'.1) ht
  rwa [isBSPair_iff_splitsBoundedly, e1, e2] at h

/-- **Polyakov's splitting** for the half-discs `G₁ = 𝔻 ∩ {Im z > 0}` and `G₂ = 𝔻 ∩ {Re z > 0}`. The
paper quotes it with `f_j` bounded in `G_j ∩ ½𝔻`; the functions `f_j` can be taken bounded in `G_j`.
-/
theorem polyakov_splitsBoundedly :
    SplitsBoundedly (ball 0 1 ∩ {z : ℂ | 0 < z.im}) (ball 0 1 ∩ {z : ℂ | 0 < z.re}) := by
  set G₁ : Set ℂ := ball 0 1 ∩ {z : ℂ | 0 < z.im}
  set G₂ : Set ℂ := ball 0 1 ∩ {z : ℂ | 0 < z.re}
  refine splitsBoundedly_of_isTransversalAt
    (isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im))
    (isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_re))
    (isBounded_ball.subset inter_subset_left) fun p hp ↦ ?_
  have h1 : G₂ \ G₁ ⊆ {z : ℂ | 0 < z.re ∧ z.im ≤ 0} := fun z hz ↦
    ⟨hz.1.2, not_lt.1 fun h ↦ hz.2 ⟨hz.1.1, h⟩⟩
  have h2 : G₁ \ G₂ ⊆ {z : ℂ | z.re ≤ 0 ∧ 0 < z.im} := fun z hz ↦
    ⟨not_lt.1 fun h ↦ hz.2 ⟨hz.1.1, h⟩, hz.1.2⟩
  have hp0 : p = 0 := by
    have c1 : closure (G₂ \ G₁) ⊆ {z : ℂ | 0 ≤ z.re ∧ z.im ≤ 0} :=
      closure_minimal (h1.trans fun z hz ↦ ⟨le_of_lt hz.1, hz.2⟩)
        ((isClosed_le continuous_const Complex.continuous_re).inter
          (isClosed_le Complex.continuous_im continuous_const))
    have c2 : closure (G₁ \ G₂) ⊆ {z : ℂ | z.re ≤ 0 ∧ 0 ≤ z.im} :=
      closure_minimal (h2.trans fun z hz ↦ ⟨hz.1, le_of_lt hz.2⟩)
        ((isClosed_le Complex.continuous_re continuous_const).inter
          (isClosed_le continuous_const Complex.continuous_im))
    have a := c1 hp.1
    have b := c2 hp.2
    exact Complex.ext (le_antisymm b.1 a.1) (le_antisymm a.2 b.2)
  subst hp0
  have hsq : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have h2pos : 0 < (√2 : ℝ) := by positivity
  refine ⟨√2 / 2, 1, ⟨-(√2 / 2), -(√2 / 2)⟩, by positivity, one_pos, ?_, ?_, ?_⟩
  · rw [Complex.norm_def, Real.sqrt_eq_one, normSq_mk]
    linear_combination (1 / 2 : ℝ) * hsq
  · intro z hz w hw
    have a := h1 hz.1
    have b := h2 hw.1
    rw [sub_zero]
    refine (mul_le_of_le_one_left (norm_nonneg z) ?_).trans ?_
    · nlinarith
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply, sub_re, sub_im]
    nlinarith [mul_nonneg a.1.le (neg_nonneg.2 b.1),
      mul_nonneg (neg_nonneg.2 a.2) b.2.le, mul_self_nonneg w.re, mul_self_nonneg w.im]
  · rintro ζ ⟨hζ, -⟩ t _
    rw [zero_add]
    have key : 0 < ζ.re ∨ 0 < ζ.im := hζ.elim (fun h ↦ .inr h.2) fun h ↦ .inl h.2
    rcases key with h | h
    · refine le_trans ?_ (Complex.re_le_norm _)
      simp only [sub_re, re_ofReal_mul]
      linarith
    · refine le_trans ?_ (Complex.im_le_norm _)
      simp only [sub_im, im_ofReal_mul]
      linarith

/-- The transversality of the discs `|z ∓ 1| < √2` at the point `εi`, `ε = ±1`. -/
private lemma isTransversalAt_discs {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    IsTransversalAt (ball (-1 : ℂ) √2 ∪ ball 1 √2) (ball 1 √2 \ ball (-1) √2)
      (ball (-1) √2 \ ball 1 √2) ⟨0, ε⟩ := by
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hεa : |ε| = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hsq : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have h2pos : 0 < (√2 : ℝ) := by positivity
  -- the two discs in the coordinates `a = Re z`, `b = ε Im z - 1`
  have hmem (z : ℂ) (σ : ℝ) (hσ : σ * σ = 1) : z ∈ ball (σ : ℂ) √2 ↔
      z.re ^ 2 + (ε * z.im - 1) ^ 2 + 2 * (ε * z.im - 1) < 2 * (σ * z.re) := by
    rw [mem_ball_iff_norm, ← sq_lt_sq₀ (norm_nonneg _) h2pos.le, Complex.sq_norm, hsq,
      normSq_apply, sub_re, sub_im, ofReal_re, ofReal_im, sub_zero]
    have e : (ε * z.im - 1) ^ 2 + 2 * (ε * z.im - 1) = z.im * z.im - 1 := by
      linear_combination z.im ^ 2 * hε2
    constructor <;> intro h <;> nlinarith
  have hm1 (z : ℂ) := hmem z 1 (by norm_num)
  have hm2 (z : ℂ) := hmem z (-1) (by norm_num)
  simp only [ofReal_one, one_mul, ofReal_neg, neg_one_mul] at hm1 hm2
  refine ⟨1 / 10, 1 / 2, ⟨0, ε⟩, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · rw [Complex.norm_def, normSq_mk, zero_mul, zero_add, hε2, Real.sqrt_one]
  · rintro z ⟨⟨hz1, hz2⟩, hzb⟩ w ⟨⟨hw1, hw2⟩, -⟩
    rw [hm1] at hz1 hw2
    rw [hm2] at hz2 hw1
    set a := z.re
    set b := ε * z.im - 1 with hb
    have ha : 0 < a := by linarith
    have haw : w.re < 0 := by linarith
    have hzim : (z - ⟨0, ε⟩ : ℂ).im = ε * b := by
      rw [sub_im, hb]; linear_combination (-z.im) * hε2
    have hzre : (z - ⟨0, ε⟩ : ℂ).re = a := by rw [sub_re, sub_zero]
    have hn : ‖z - ⟨0, ε⟩‖ ≤ a + |b| := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans_eq ?_
      rw [hzre, hzim, abs_mul, hεa, one_mul, abs_of_pos ha]
    rw [mem_ball_iff_norm] at hzb
    have haδ : a < 1 / 2 := by
      have := Complex.abs_re_le_norm (z - ⟨0, ε⟩)
      rw [hzre, abs_of_pos ha] at this
      linarith
    have hbδ : |b| < 1 / 2 := by
      have := Complex.abs_im_le_norm (z - ⟨0, ε⟩)
      rw [hzim, abs_mul, hεa, one_mul] at this
      linarith
    have hb2 : |b| ≤ 2 * a := by
      rw [abs_le]
      obtain ⟨hb1, _⟩ := abs_lt.1 hbδ
      constructor
      · by_contra h
        push Not at hz2 h
        nlinarith [mul_le_mul_of_nonneg_left haδ.le ha.le,
          mul_nonneg (show (0 : ℝ) ≤ b + 1 / 2 by linarith) (show (0 : ℝ) ≤ -b by linarith)]
      · nlinarith [sq_nonneg a, sq_nonneg b]
    have hzw : a ≤ ‖z - w‖ := by
      refine le_trans ?_ (Complex.re_le_norm _)
      rw [sub_re]; linarith
    linarith
  · rintro ζ ⟨hζ, -⟩ t ht
    set a := ζ.re
    set b := ε * ζ.im - 1 with hb
    have hab : a ^ 2 + b ^ 2 + 2 * b < 2 * |a| := by
      rcases hζ with h | h
      · rw [hm2] at h
        linarith [neg_le_abs a]
      · rw [hm1] at h
        linarith [le_abs_self a]
    set w : ℂ := ζ - (⟨0, ε⟩ + t * ⟨0, ε⟩) with hw
    have hwre : w.re = a := by simp [hw, a]
    have hwim : w.im = ε * (b - t) := by
      simp only [hw, sub_im, add_im, im_ofReal_mul, hb]
      linear_combination (-ζ.im) * hε2
    by_contra h
    push Not at h
    have h1 : |a| ≤ ‖w‖ := hwre ▸ Complex.abs_re_le_norm w
    have h2 : |b - t| ≤ ‖w‖ := by
      have := Complex.abs_im_le_norm w
      rwa [hwim, abs_mul, hεa, one_mul] at this
    have := (abs_le.1 h2).1
    nlinarith [sq_nonneg a, sq_nonneg b, abs_nonneg a]

/-- An example for Figure 6 with two Jordan domains: two discs of radius `√2` whose boundaries cross
at right angles at `±i`. -/
theorem splitsBoundedly_discs :
    SplitsBoundedly (ball (-1 : ℂ) (Real.sqrt 2)) (ball (1 : ℂ) (Real.sqrt 2)) := by
  refine splitsBoundedly_of_isTransversalAt isOpen_ball isOpen_ball isBounded_ball fun p hp ↦ ?_
  have : 0 < (√2 : ℝ) := by positivity
  have c (a b : ℂ) : closure (ball a √2 \ ball b √2) ⊆ closedBall a √2 ∩ (ball b √2)ᶜ :=
    closure_minimal (sdiff_subset_sdiff_left ball_subset_closedBall)
      (isClosed_closedBall.inter isOpen_ball.isClosed_compl)
  have a := c _ _ hp.1
  have b := c _ _ hp.2
  have e1 : ‖p - 1‖ = √2 := by
    refine le_antisymm (mem_closedBall_iff_norm.1 a.1) (not_lt.1 fun h ↦ b.2 ?_)
    exact mem_ball_iff_norm.2 h
  have e2 : ‖p - -1‖ = √2 := by
    refine le_antisymm (mem_closedBall_iff_norm.1 b.1) (not_lt.1 fun h ↦ a.2 ?_)
    exact mem_ball_iff_norm.2 h
  have hsq : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  replace e1 := congrArg (· ^ 2) e1
  replace e2 := congrArg (· ^ 2) e2
  simp only [Complex.sq_norm, normSq_apply, sub_re, sub_im, neg_re, neg_im, one_re, one_im,
    hsq] at e1 e2
  have hre : p.re = 0 := by linarith
  have him : p.im = 1 ∨ p.im = -1 := by
    refine mul_self_eq_one_iff.1 ?_
    rw [hre] at e1
    linarith
  rw [show p = ⟨0, p.im⟩ from Complex.ext hre rfl]
  exact isTransversalAt_discs him

end SepSing
