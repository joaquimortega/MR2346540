/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import SeparationOfSingularities.Defs
import SeparationOfSingularities.Arcs
import SeparationOfSingularities.SeparatedByGraphs
import SeparationOfSingularities.TangentGraphs
import SeparationOfSingularities.Localization
import TauCeti.Topology.JordanCurve.Basic

/-!
# Functions analytic in the intersection of Jordan domains (Section 3.2)

* If `G₁ ∪ G₂` agrees with `ℂ⁺` near the origin and the parts of the boundaries of `G₁` and `G₂`
  near the origin contain a pair of arcs that is not a bs-pair in `ℂ⁺`, not all functions of `H^∞(G₁
  ∩ G₂)` split. The proof is the one of the paper: a splitting in `G₁ ∩ G₂` is carried to `ℂ⁺` with
  the preseparation of [HN01]. This gives the situation of Figure 7 and the negative case of Figure
  8, with concrete examples of Jordan domains.
* When the arcs are tangent to the boundary of `G₁ ∪ G₂` (Figure 8) and `liminf (φ₂ - φ₁) / φ₁ > 0`,
  all functions split.

## Main results

* `isJordanDomain_between`, `isJordanDomain_between'`: domains between graphs are Jordan domains.
* `not_splitsBoundedly_of_not_isBSPair`: the argument of Section 3.2.
* `section3_2_not_splits`, `section3_2_not_splits_tangent`: not all functions split.
* `section3_2_splits_of_tangent`, `section3_2_splits`: all functions split.
* `section3_2_example`, `section3_2_example_tangent`, `section3_2_example_splits`: the examples.
-/

public section

open Complex Set MeasureTheory Metric Filter Topology UpperHalfPlane
open scoped Real

namespace SepSing

variable {G₁ G₂ : Set ℂ}

/-! ### Jordan domains between two graphs -/

/-- A function continuous on `[0, 1]` agrees there with a continuous function on the line. -/
private theorem exists_continuous_eqOn {α : ℝ → ℝ} (hα : ContinuousOn α (Icc 0 1)) :
    ∃ α' : ℝ → ℝ, Continuous α' ∧ EqOn α' α (Icc 0 1) :=
  ⟨IccExtend zero_le_one ((Icc 0 1).domRestrict α), hα.domRestrict.Icc_extend',
    fun _ hx ↦ IccExtend_of_mem _ _ hx⟩

/-- The domain between two graphs is open. -/
private theorem isOpen_between {α β : ℝ → ℝ} (hα : ContinuousOn α (Icc 0 1))
    (hβ : ContinuousOn β (Icc 0 1)) :
    IsOpen {z : ℂ | z.re ∈ Ioo 0 1 ∧ α z.re < z.im ∧ z.im < β z.re} := by
  obtain ⟨α', hα', eα⟩ := exists_continuous_eqOn hα
  obtain ⟨β', hβ', eβ⟩ := exists_continuous_eqOn hβ
  have : {z : ℂ | z.re ∈ Ioo 0 1 ∧ α z.re < z.im ∧ z.im < β z.re} =
      {z : ℂ | z.re ∈ Ioo 0 1 ∧ α' z.re < z.im ∧ z.im < β' z.re} := by
    ext z
    refine and_congr_right fun hz ↦ ?_
    rw [eα (Ioo_subset_Icc_self hz), eβ (Ioo_subset_Icc_self hz)]
  rw [this]
  exact (isOpen_Ioo.preimage Complex.continuous_re).inter
    ((isOpen_lt (hα'.comp Complex.continuous_re) Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im (hβ'.comp Complex.continuous_re)))

/-- The image of the interior of a compact convex body under a continuous injection is a Jordan
domain, if it is open. -/
private theorem isJordanDomain_image_interior {K : Set ℂ} {H : ℂ → ℂ} (hK : Convex ℝ K)
    (hKc : IsCompact K) (hne : (interior K).Nonempty) (hH : ContinuousOn H K) (hi : InjOn H K)
    (ho : IsOpen (H '' interior K)) : IsJordanDomain (H '' interior K) := by
  have hcl : closure (interior K) = K := by
    rw [hK.closure_interior_eq_closure_of_nonempty_interior hne, hKc.isClosed.closure_eq]
  have hcU : closure (H '' interior K) = H '' K := by
    refine (closure_minimal (image_mono interior_subset)
      (hKc.image_of_continuousOn hH).isClosed).antisymm ?_
    have := (show ContinuousOn H (closure (interior K)) by rwa [hcl]).image_closure
    rwa [hcl] at this
  refine ⟨ho, ⟨hne.image H, hK.interior.isPreconnected.image H (hH.mono interior_subset)⟩,
    (hKc.image_of_continuousOn hH).isBounded.subset (image_mono interior_subset), ?_⟩
  have hfr : _root_.frontier (H '' interior K) = H '' _root_.frontier K := by
    rw [ho.frontier_eq, hcU, hKc.isClosed.frontier_eq, hi.image_sdiff_subset interior_subset]
  rw [hfr]
  have hJ := TauCeti.isJordanCurve_frontier_of_convex hK hne hKc.isBounded
  exact TauCeti.isJordanCurve_iff.1
    (hJ.image (hH.mono hKc.isClosed.frontier_subset) (hi.mono hKc.isClosed.frontier_subset))

/-- The square (`c = 1`) or triangle (`c = 0`) that parametrizes a domain between two graphs. -/
private def paramSet (c : ℝ) : Set ℂ :=
  {w | w.re ∈ Icc 0 1 ∧ 0 ≤ w.im ∧ w.im ≤ c + (1 - c) * w.re}

/-- The parameter set is a compact convex body. -/
private theorem paramSet_props {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    Convex ℝ (paramSet c) ∧ IsCompact (paramSet c) ∧
      interior (paramSet c) = {w | w.re ∈ Ioo 0 1 ∧ 0 < w.im ∧ w.im < c + (1 - c) * w.re} := by
  have hconv : Convex ℝ (paramSet c) := by
    rintro x ⟨⟨x1, x2⟩, x3, x4⟩ y ⟨⟨y1, y2⟩, y3, y4⟩ a b ha hb hab
    have hre : (a • x + b • y).re = a * x.re + b * y.re := by simp
    have him : (a • x + b • y).im = a * x.im + b * y.im := by simp
    obtain rfl : b = 1 - a := by linarith
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · rw [hre]; positivity
    · rw [hre]; nlinarith
    · rw [him]; positivity
    · rw [hre, him]
      nlinarith [mul_le_mul_of_nonneg_left x4 ha, mul_le_mul_of_nonneg_left y4 hb]
  have hclosed : IsClosed (paramSet c) :=
    (isClosed_Icc.preimage Complex.continuous_re).inter
      ((isClosed_le continuous_const Complex.continuous_im).inter
        (isClosed_le Complex.continuous_im (by fun_prop)))
  have hsub : paramSet c ⊆ Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1 := fun w hw ↦
    ⟨hw.1, hw.2.1, hw.2.2.trans (by nlinarith [hc.1, hc.2, hw.1.1, hw.1.2])⟩
  refine ⟨hconv, (isCompact_Icc.reProdIm isCompact_Icc).of_isClosed_subset hclosed hsub, ?_⟩
  refine subset_antisymm (fun w hw ↦ ?_) (interior_maximal ?_ ?_)
  · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior w hw
    have hmem : ∀ v : ℂ, ‖v‖ < ε → w + v ∈ paramSet c := fun v hv ↦
      interior_subset (hball (by rwa [mem_ball, dist_eq_norm, add_sub_cancel_left]))
    have hn : ‖((ε / 2 : ℝ) : ℂ)‖ < ε := by
      rw [norm_real, Real.norm_of_nonneg (by positivity)]
      linarith
    have h1 := (hmem _ hn).1.2
    have h2 := (hmem (-((ε / 2 : ℝ) : ℂ)) (by rwa [norm_neg])).1.1
    have h3 := (hmem (((ε / 2 : ℝ) : ℂ) * I) (by rwa [norm_mul, norm_I, mul_one])).2.2
    have h4 := (hmem (-(((ε / 2 : ℝ) : ℂ) * I))
      (by rwa [norm_neg, norm_mul, norm_I, mul_one])).2.1
    simp only [add_re, neg_re, ofReal_re, add_im, neg_im, mul_re, mul_im, Complex.I_re,
      Complex.I_im, ofReal_im, mul_zero, mul_one, add_zero, sub_zero] at h1 h2 h3 h4
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · exact fun w hw ↦ ⟨Ioo_subset_Icc_self hw.1, hw.2.1.le, hw.2.2.le⟩
  · exact (isOpen_Ioo.preimage Complex.continuous_re).inter
      ((isOpen_lt continuous_const Complex.continuous_im).inter
        (isOpen_lt Complex.continuous_im (by fun_prop)))

/-- The function `(Im w / l(Re w)) d(Re w)` is continuous on a set where `0 ≤ Im w ≤ l(Re w)`,
if `d` vanishes where `l` does. -/
private theorem continuousOn_im_div_mul {K : Set ℂ} {l d : ℝ → ℝ} (hl : Continuous l)
    (hd : Continuous d) (hK : ∀ w ∈ K, 0 ≤ w.im ∧ w.im ≤ l w.re)
    (h0 : ∀ w ∈ K, l w.re = 0 → d w.re = 0) :
    ContinuousOn (fun w ↦ w.im / l w.re * d w.re) K := by
  have hlc : Continuous fun w : ℂ ↦ l w.re := hl.comp Complex.continuous_re
  have hdc : Continuous fun w : ℂ ↦ d w.re := hd.comp Complex.continuous_re
  intro w hw
  by_cases hw0 : l w.re = 0
  · have hd0 : d w.re = 0 := h0 w hw hw0
    have hlim : Tendsto (fun v : ℂ ↦ |d v.re|) (𝓝[K] w) (𝓝 0) := by
      have := (hdc.abs.tendsto w).mono_left (nhdsWithin_le_nhds (s := K))
      rwa [hd0, abs_zero] at this
    rw [ContinuousWithinAt, hd0, mul_zero]
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with v hv
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    refine mul_le_of_le_one_left (abs_nonneg _) ?_
    have hl0 : 0 ≤ l v.re := (hK v hv).1.trans (hK v hv).2
    rw [abs_of_nonneg (div_nonneg (hK v hv).1 hl0)]
    exact div_le_one_of_le₀ (hK v hv).2 hl0
  · exact ((Complex.continuous_im.continuousAt.div hlc.continuousAt hw0).mul
      hdc.continuousAt).continuousWithinAt

/-- The map of the parameter set onto the closure of the domain between the graphs of `α`, `β`. -/
private noncomputable def paramMap (α β : ℝ → ℝ) (c : ℝ) (w : ℂ) : ℂ :=
  (w.re : ℂ) + ((α w.re + w.im / (c + (1 - c) * w.re) * (β w.re - α w.re) : ℝ) : ℂ) * I

private lemma paramMap_re (α β : ℝ → ℝ) (c : ℝ) (w : ℂ) : (paramMap α β c w).re = w.re := by
  simp [paramMap, -ofReal_add, -ofReal_div, -ofReal_mul]

private lemma paramMap_im (α β : ℝ → ℝ) (c : ℝ) (w : ℂ) :
    (paramMap α β c w).im = α w.re + w.im / (c + (1 - c) * w.re) * (β w.re - α w.re) := by
  simp [paramMap, -ofReal_add, -ofReal_div, -ofReal_mul]

/-- The width `c + (1 - c) x` of the parameter set is positive for `x ∈ (0, 1]`. -/
private lemma paramSet_width_pos {c x : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (hx : x ∈ Ioc (0 : ℝ) 1) :
    0 < c + (1 - c) * x := by
  rcases hc.1.eq_or_lt with h0 | h0
  · simpa [← h0] using hx.1
  · have := mul_nonneg (sub_nonneg.2 hc.2) hx.1.le
    linarith

/-- The interior of the parameter set is mapped onto the domain between the graphs. -/
private lemma image_paramMap_interior {α β : ℝ → ℝ} {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1)
    (h : ∀ x ∈ Ioc (0 : ℝ) 1, α x < β x) :
    paramMap α β c '' interior (paramSet c) =
      {z : ℂ | z.re ∈ Ioo 0 1 ∧ α z.re < z.im ∧ z.im < β z.re} := by
  rw [(paramSet_props hc).2.2]
  ext z
  constructor
  · rintro ⟨w, ⟨hx, hy0, hy1⟩, rfl⟩
    have hlx := paramSet_width_pos hc (Ioo_subset_Ioc_self hx)
    have hdx : 0 < β w.re - α w.re := sub_pos.2 (h _ (Ioo_subset_Ioc_self hx))
    have hq0 : 0 < w.im / (c + (1 - c) * w.re) := div_pos hy0 hlx
    have hq1 : w.im / (c + (1 - c) * w.re) < 1 := (div_lt_one hlx).2 hy1
    refine ⟨by rwa [paramMap_re], ?_, ?_⟩ <;> rw [paramMap_re, paramMap_im]
    · linarith [mul_pos hq0 hdx]
    · linarith [mul_lt_mul_of_pos_right hq1 hdx]
  · rintro ⟨hx, hz0, hz1⟩
    have hlx := paramSet_width_pos hc (Ioo_subset_Ioc_self hx)
    have hdx : 0 < β z.re - α z.re := sub_pos.2 (h _ (Ioo_subset_Ioc_self hx))
    set t : ℝ := (z.im - α z.re) / (β z.re - α z.re) with ht
    have ht0 : 0 < t := div_pos (sub_pos.2 hz0) hdx
    have ht1 : t < 1 := (div_lt_one hdx).2 (by linarith)
    set w : ℂ := (z.re : ℂ) + ((t * (c + (1 - c) * z.re) : ℝ) : ℂ) * I with hw
    have hwre : w.re = z.re := by simp [hw]
    have hwim : w.im = t * (c + (1 - c) * z.re) := by simp [hw]
    refine ⟨w, ⟨by rwa [hwre], ?_, ?_⟩, Complex.ext (by rw [paramMap_re, hwre]) ?_⟩
    · rw [hwim]; exact mul_pos ht0 hlx
    · rw [hwim, hwre]; exact mul_lt_of_lt_one_left hlx ht1
    · rw [paramMap_im, hwre, hwim, mul_div_cancel_right₀ _ hlx.ne', ht,
        div_mul_cancel₀ _ hdx.ne']
      ring

/-- The domain between two graphs is the image of the interior of the parameter set, for continuous
`α`, `β` on the line. -/
private theorem isJordanDomain_between_aux {α β : ℝ → ℝ} (hα : Continuous α) (hβ : Continuous β)
    {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (hc0 : c ≠ 0 → α 0 < β 0) (hc1 : c = 0 → α 0 = β 0)
    (h : ∀ x ∈ Ioc (0 : ℝ) 1, α x < β x)
    (ho : IsOpen {z : ℂ | z.re ∈ Ioo 0 1 ∧ α z.re < z.im ∧ z.im < β z.re}) :
    IsJordanDomain {z : ℂ | z.re ∈ Ioo 0 1 ∧ α z.re < z.im ∧ z.im < β z.re} := by
  set l : ℝ → ℝ := fun x ↦ c + (1 - c) * x with hl
  set d : ℝ → ℝ := fun x ↦ β x - α x with hd
  set q : ℂ → ℝ := fun w ↦ w.im / l w.re with hq
  set H : ℂ → ℂ := paramMap α β c
  have hHre : ∀ w, (H w).re = w.re := paramMap_re α β c
  have hHim : ∀ w, (H w).im = α w.re + q w * d w.re := paramMap_im α β c
  obtain ⟨hconv, hcomp, -⟩ := paramSet_props hc
  have hlpos : ∀ x ∈ Ioc (0 : ℝ) 1, 0 < l x := fun _ hx ↦ paramSet_width_pos hc hx
  have himage : H '' interior (paramSet c) =
      {z : ℂ | z.re ∈ Ioo 0 1 ∧ α z.re < z.im ∧ z.im < β z.re} := image_paramMap_interior hc h
  have hzero : ∀ w ∈ paramSet c, l w.re = 0 → c = 0 ∧ w.re = 0 ∧ w.im = 0 := by
    intro w hw h0
    have hx : w.re = 0 := by
      by_contra hne
      exact (hlpos _ ⟨hw.1.1.lt_of_ne' hne, hw.1.2⟩).ne' h0
    have hc' : c = 0 := by simpa [hl, hx] using h0
    exact ⟨hc', hx, le_antisymm (hw.2.2.trans_eq h0) hw.2.1⟩
  have hinj : InjOn H (paramSet c) := by
    intro v hv w hw hvw
    have hre : v.re = w.re := by simpa only [hHre] using congrArg Complex.re hvw
    refine Complex.ext hre ?_
    by_cases h0 : l w.re = 0
    · rw [(hzero w hw h0).2.2, (hzero v hv (by rwa [hre])).2.2]
    have hdx : 0 < d w.re := by
      rcases hw.1.1.eq_or_lt with hx | hx
      · rw [← hx]
        refine sub_pos.2 (hc0 fun hc' ↦ h0 ?_)
        simp [hl, hc', ← hx]
      · exact sub_pos.2 (h _ ⟨hx, hw.1.2⟩)
    have him := congrArg Complex.im hvw
    rw [hHim, hHim, hre, add_right_inj] at him
    have := mul_right_cancel₀ hdx.ne' him
    simp only [hq, hre] at this
    exact (div_left_inj₀ h0).1 this
  have hcont : ContinuousOn H (paramSet c) := by
    have hterm : ContinuousOn (fun w ↦ q w * d w.re) (paramSet c) :=
      continuousOn_im_div_mul (l := l) (d := d) (by fun_prop) (hβ.sub hα)
        (fun w hw ↦ ⟨hw.2.1, hw.2.2⟩) fun w hw h0 ↦ by
          obtain ⟨hc', hx, -⟩ := hzero w hw h0
          simp [hd, hx, hc1 hc']
    exact (Complex.continuous_ofReal.comp_continuousOn Complex.continuous_re.continuousOn).add
      ((Complex.continuous_ofReal.comp_continuousOn
        ((hα.comp Complex.continuous_re).continuousOn.add hterm)).mul continuousOn_const)
  have hne : (interior (paramSet c)).Nonempty := by
    refine (image_nonempty (f := H)).1 ?_
    rw [himage]
    have h12 := h (1 / 2) ⟨by norm_num, by norm_num⟩
    refine ⟨((1 / 2 : ℝ) : ℂ) + (((α (1 / 2) + β (1 / 2)) / 2 : ℝ) : ℂ) * I, ?_⟩
    simp only [mem_ofPred_eq, add_re, ofReal_re, mul_re, Complex.I_re, mul_zero, ofReal_im,
      Complex.I_im, mul_one, sub_self, add_zero, add_im, mul_im, zero_add]
    exact ⟨⟨by norm_num, by norm_num⟩, by linarith, by linarith⟩
  rw [← himage]
  exact isJordanDomain_image_interior hconv hcomp hne hcont hinj (himage ▸ ho)

/-- The domain `{x + iy : 0 < x < 1, α(x) < y < β(x)}` between two graphs is a Jordan domain, if
`α`, `β` are continuous on `[0, 1]`, `α < β` on `(0, 1]` and `α(0) ≤ β(0)`. -/
theorem isJordanDomain_between {α β : ℝ → ℝ} (hα : ContinuousOn α (Icc 0 1))
    (hβ : ContinuousOn β (Icc 0 1)) (h0 : α 0 ≤ β 0) (h : ∀ x ∈ Ioc (0 : ℝ) 1, α x < β x) :
    IsJordanDomain {z : ℂ | z.re ∈ Ioo 0 1 ∧ α z.re < z.im ∧ z.im < β z.re} := by
  obtain ⟨α', hα', eα⟩ := exists_continuous_eqOn hα
  obtain ⟨β', hβ', eβ⟩ := exists_continuous_eqOn hβ
  have hset : {z : ℂ | z.re ∈ Ioo 0 1 ∧ α z.re < z.im ∧ z.im < β z.re} =
      {z : ℂ | z.re ∈ Ioo 0 1 ∧ α' z.re < z.im ∧ z.im < β' z.re} := by
    ext z
    refine and_congr_right fun hz ↦ ?_
    rw [eα (Ioo_subset_Icc_self hz), eβ (Ioo_subset_Icc_self hz)]
  have ho := isOpen_between hα hβ
  rw [hset] at ho ⊢
  have e0 : α' 0 = α 0 ∧ β' 0 = β 0 := ⟨eα (by simp), eβ (by simp)⟩
  have h' : ∀ x ∈ Ioc (0 : ℝ) 1, α' x < β' x := fun x hx ↦ by
    rw [eα (Ioc_subset_Icc_self hx), eβ (Ioc_subset_Icc_self hx)]
    exact h x hx
  rcases h0.lt_or_eq with hlt | heq
  · exact isJordanDomain_between_aux hα' hβ' (c := 1) (by simp) (fun _ ↦ by rwa [e0.1, e0.2])
      (fun h ↦ absurd h one_ne_zero) h' ho
  · exact isJordanDomain_between_aux hα' hβ' (c := 0) (by simp) (fun h ↦ absurd rfl h)
      (fun _ ↦ by rwa [e0.1, e0.2]) h' ho

/-- The domain `{x + iy : 0 < y < 1, α(y) < x < β(y)}` is a Jordan domain under the same
hypotheses. -/
theorem isJordanDomain_between' {α β : ℝ → ℝ} (hα : ContinuousOn α (Icc 0 1))
    (hβ : ContinuousOn β (Icc 0 1)) (h0 : α 0 ≤ β 0) (h : ∀ x ∈ Ioc (0 : ℝ) 1, α x < β x) :
    IsJordanDomain {z : ℂ | z.im ∈ Ioo 0 1 ∧ α z.im < z.re ∧ z.re < β z.im} := by
  set e : ℂ ≃ₜ ℂ := conjCLE.toHomeomorph.trans (Homeomorph.mulLeft₀ I I_ne_zero) with he
  have hre : ∀ z, (e z).re = z.im := fun z ↦ by simp [he]
  have him : ∀ z, (e z).im = z.re := fun z ↦ by simp [he]
  have hU := isJordanDomain_between hα hβ h0 h
  have hset : {z : ℂ | z.im ∈ Ioo 0 1 ∧ α z.im < z.re ∧ z.re < β z.im} =
      e '' {z : ℂ | z.re ∈ Ioo 0 1 ∧ α z.re < z.im ∧ z.im < β z.re} := by
    rw [e.image_eq_preimage_symm]
    ext z
    have h1 := hre (e.symm z)
    have h2 := him (e.symm z)
    rw [e.apply_symm_apply] at h1 h2
    simp only [mem_preimage, mem_ofPred_eq, ← h1, ← h2]
  rw [hset]
  refine ⟨e.isOpenMap _ hU.isOpen, hU.isConnected.image _ e.continuous.continuousOn,
    (hU.isBounded.isCompact_closure.image e.continuous).isBounded.subset
      (image_mono subset_closure), ?_⟩
  rw [← e.image_frontier]
  exact TauCeti.isJordanCurve_iff.1
    ((TauCeti.isJordanCurve_iff.2 hU.frontier).image_homeomorph e)

/-! ### The argument of Section 3.2 -/

/-- (36): `F - φ₁ - φ₂` in `Ω \ (S₁ ∪ S₂)` and `r₁ + r₂` in `H` define a function of `H^∞(Ω)`. -/
private theorem exists_glued_remainder {Ω H S₁ S₂ : Set ℂ} {F φ₁ φ₂ r₁ r₂ : ℂ → ℂ}
    (hH : IsOpen H) (h₁ : IsOpen (Ω \ S₁)) (h₂ : IsOpen (Ω \ S₂))
    (hS₁H : S₁ ⊆ H) (hS₂H : S₂ ⊆ H) (hF : IsHInf F (Ω \ (S₁ ∪ S₂)))
    (hφ₁ : IsHInf φ₁ (Ω \ S₁)) (hφ₂ : IsHInf φ₂ (Ω \ S₂)) (hr₁ : IsHInf r₁ H)
    (hr₂ : IsHInf r₂ H) (e : ∀ z ∈ H, z ∉ S₁ → z ∉ S₂ → F z - φ₁ z - φ₂ z = r₁ z + r₂ z) :
    ∃ h : ℂ → ℂ, IsHInf h Ω ∧ ∀ z ∈ Ω \ (S₁ ∪ S₂), h z = F z - φ₁ z - φ₂ z := by
  classical
  set h : ℂ → ℂ := fun z ↦ if z ∈ H then r₁ z + r₂ z else F z - φ₁ z - φ₂ z with hh
  have hhF : ∀ z ∈ Ω \ (S₁ ∪ S₂), h z = F z - φ₁ z - φ₂ z := by
    intro z hz
    by_cases hzH : z ∈ H
    · simp only [hh, ite_eq_left hzH]
      exact (e z hzH (fun h ↦ hz.2 (Or.inl h)) fun h ↦ hz.2 (Or.inr h)).symm
    · exact ite_eq_right hzH
  have hopen : IsOpen (Ω \ (S₁ ∪ S₂)) := by
    rw [← sdiff_inter_sdiff]
    exact h₁.inter h₂
  have hhd : DifferentiableOn ℂ h Ω := by
    intro z hz
    refine DifferentiableAt.differentiableWithinAt ?_
    by_cases hzH : z ∈ H
    · refine ((hr₁.differentiableOn.differentiableAt (hH.mem_nhds hzH)).add
        (hr₂.differentiableOn.differentiableAt (hH.mem_nhds hzH))).congr_of_eventuallyEq ?_
      filter_upwards [hH.mem_nhds hzH] with w hw using ite_eq_left hw
    · have hz' : z ∈ Ω \ (S₁ ∪ S₂) :=
        ⟨hz, fun h ↦ hzH (h.elim (fun h ↦ hS₁H h) fun h ↦ hS₂H h)⟩
      have d₁ := hφ₁.differentiableOn.differentiableAt
        (h₁.mem_nhds ⟨hz, fun h ↦ hz'.2 (Or.inl h)⟩)
      have d₂ := hφ₂.differentiableOn.differentiableAt
        (h₂.mem_nhds ⟨hz, fun h ↦ hz'.2 (Or.inr h)⟩)
      refine (((hF.differentiableOn.differentiableAt (hopen.mem_nhds hz')).sub d₁).sub
        d₂).congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds hz'] with w hw using hhF w hw
  obtain ⟨MF, hMF⟩ := hF.exists_bound
  obtain ⟨N₁, hN₁⟩ := hφ₁.exists_bound
  obtain ⟨N₂, hN₂⟩ := hφ₂.exists_bound
  obtain ⟨P₁, hP₁⟩ := hr₁.exists_bound
  obtain ⟨P₂, hP₂⟩ := hr₂.exists_bound
  refine ⟨h, ⟨hhd, max (P₁ + P₂) (MF + N₁ + N₂), fun z hz ↦ ?_⟩, hhF⟩
  by_cases hzH : z ∈ H
  · simp only [hh, ite_eq_left hzH]
    exact (norm_add_le _ _).trans ((add_le_add (hP₁ z hzH) (hP₂ z hzH)).trans (le_max_left _ _))
  · have n₁ : z ∉ S₁ := fun h ↦ hzH (hS₁H h)
    have n₂ : z ∉ S₂ := fun h ↦ hzH (hS₂H h)
    simp only [hh, ite_eq_right hzH]
    refine (norm_sub_le _ _).trans (le_trans ?_ (le_max_right _ _))
    exact add_le_add ((norm_sub_le _ _).trans (add_le_add
      (hMF z ⟨hz, fun h ↦ h.elim n₁ n₂⟩) (hN₁ z ⟨hz, n₁⟩))) (hN₂ z ⟨hz, n₂⟩)

/-- If `F = f₁ + f₂` in `G₁ ∩ G₂` with `f_j ∈ H^∞(G_j)`, then `f₁` continues to
`(G₁ ∪ G₂) \ S₁` by `F - f₂`. -/
private theorem exists_continuation {Ω S₁ S₂ G₁ G₂ : Set ℂ} {F f₁ f₂ : ℂ → ℂ} (hG₁ : IsOpen G₁)
    (hG₂ : IsOpen G₂) (hG₂Ω : G₂ ⊆ Ω) (h₁ : IsOpen (Ω \ S₁)) (hSG₂ : Disjoint S₂ G₂)
    (hF : IsHInf F (Ω \ (S₁ ∪ S₂))) (hf₁ : IsHInf f₁ G₁)
    (hf₂ : IsHInf f₂ G₂) (hsum : ∀ z ∈ G₁ ∩ G₂, F z = f₁ z + f₂ z) :
    ∃ g : ℂ → ℂ, IsHInf g ((G₁ ∪ G₂) \ S₁) ∧ (∀ z ∈ G₁, g z = f₁ z) ∧
      ∀ z ∈ G₂, g z = F z - f₂ z := by
  classical
  set g : ℂ → ℂ := fun z ↦ if z ∈ G₁ then f₁ z else F z - f₂ z
  have hg₁ : ∀ z ∈ G₁, g z = f₁ z := fun z hz ↦ ite_eq_left hz
  have hg₂ : ∀ z ∈ G₂, g z = F z - f₂ z := fun z hz ↦ by
    by_cases h : z ∈ G₁
    · rw [hg₁ z h, hsum z ⟨h, hz⟩, add_sub_cancel_right]
    · exact ite_eq_right h
  have hsub : G₂ \ S₁ ⊆ Ω \ (S₁ ∪ S₂) := fun z hz ↦
    ⟨hG₂Ω hz.1, fun h ↦ h.elim hz.2 fun h' ↦ disjoint_left.1 hSG₂ h' hz.1⟩
  have hopen : IsOpen (G₂ \ S₁) := by
    have : G₂ \ S₁ = G₂ ∩ (Ω \ S₁) :=
      Set.ext fun z ↦ ⟨fun h ↦ ⟨h.1, hG₂Ω h.1, h.2⟩, fun h ↦ ⟨h.1, h.2.2⟩⟩
    rw [this]
    exact hG₂.inter h₁
  obtain ⟨MF, hMF⟩ := hF.exists_bound
  obtain ⟨M₁, hM₁⟩ := hf₁.exists_bound
  obtain ⟨M₂, hM₂⟩ := hf₂.exists_bound
  refine ⟨g, ⟨fun z hz ↦ DifferentiableAt.differentiableWithinAt ?_, max M₁ (MF + M₂),
    fun z hz ↦ ?_⟩, hg₁, hg₂⟩
  · by_cases h : z ∈ G₁
    · refine (hf₁.differentiableOn.differentiableAt (hG₁.mem_nhds h)).congr_of_eventuallyEq ?_
      filter_upwards [hG₁.mem_nhds h] with w hw using hg₁ w hw
    · have h' : z ∈ G₂ \ S₁ := ⟨hz.1.resolve_left h, hz.2⟩
      have hFd : DifferentiableAt ℂ F z :=
        (hF.differentiableOn.mono hsub).differentiableAt (hopen.mem_nhds h')
      refine (hFd.sub (hf₂.differentiableOn.differentiableAt
        (hG₂.mem_nhds h'.1))).congr_of_eventuallyEq ?_
      filter_upwards [hG₂.mem_nhds h'.1] with w hw using hg₂ w hw
  · by_cases h : z ∈ G₁
    · rw [hg₁ z h]
      exact (hM₁ z h).trans (le_max_left _ _)
    · have h' : z ∈ G₂ := hz.1.resolve_left h
      rw [hg₂ z h']
      exact (norm_sub_le _ _).trans
        ((add_le_add (hMF z (hsub ⟨h', hz.2⟩)) (hM₂ z h')).trans (le_max_right _ _))

/-- Preseparation of a function of `H^∞(H \ S)`, `H ⊆ Ω`, with respect to a cut-off function `κ`
that is `1` near `S` and whose support meets `Ω` only in `H`: the singular part lives in
`Ω \ S` and the remainder in `H`. -/
private theorem exists_preseparation_of_subset {Ω H S : Set ℂ} {g : ℂ → ℂ} {κ : ℂ → ℝ}
    (hH : IsOpen H) (hHΩ : H ⊆ Ω) (hS : IsRelClosed S Ω) (hg : IsHInf g (H \ S))
    (hκ : ContDiff ℝ 1 κ) (hc : HasCompactSupport κ) (hκ1 : S ⊆ interior {z | κ z = 1})
    (hκH : Ω ∩ tsupport κ ⊆ H) :
    ∃ φ r : ℂ → ℂ, IsHInf φ (Ω \ S) ∧ IsHInf r H ∧ ∀ z ∈ H, z ∉ S → g z = φ z + r z := by
  have hrc : IsRelClosed (S ∩ H) H := by
    obtain ⟨C, hC, rfl⟩ := hS
    exact ⟨C, hC, Set.ext fun z ↦ ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨hHΩ h.1, h.2⟩, h.1⟩⟩⟩
  have hdiff : H \ (S ∩ H) = H \ S := Set.sdiff_inter_self_eq_sdiff
  obtain ⟨T, r, hT, hr, hsum⟩ := exists_preseparation hH hrc (hdiff.symm ▸ hg) hκ hc
  refine ⟨T, r, hT.mono fun z hz ↦ ?_, hr.mono fun z hz ↦ ⟨hz, fun h ↦ h.2 (hκ1 h.1.1)⟩,
    fun z hz hzS ↦ hsum z (hdiff.symm ▸ ⟨hz, hzS⟩)⟩
  rw [hdiff]
  by_cases h : z ∈ tsupport κ
  · exact Or.inr ⟨hκH ⟨hz.1, h⟩, hz.2⟩
  · exact Or.inl h

/-- **The argument of Section 3.2.** Let `(S₁, S₂)` be a pair of relatively closed subsets
of the open set `Ω`, contained in `{|z| ≤ r}`, that is not a bs-pair in `Ω`. If `G₁, G₂ ⊆ Ω` are
open sets with `S_j ∩ G_j = ∅` whose union contains `Ω ∩ {|z| < R}`, `r < R`, then there is `f ∈
H^∞(G₁ ∩ G₂)` that is not `f₁ + f₂` with `f_j ∈ H^∞(G_j)`. (In the paper `Ω = ℂ⁺`; with Theorem 7
this covers the Figures 7 and 8.) -/
theorem not_splitsBoundedly_of_not_isBSPair {Ω S₁ S₂ : Set ℂ} (hΩ : IsOpen Ω) (hG₁ : IsOpen G₁)
    (hG₂ : IsOpen G₂) (hG₁Ω : G₁ ⊆ Ω) (hG₂Ω : G₂ ⊆ Ω) (h₁ : IsRelClosed S₁ Ω)
    (h₂ : IsRelClosed S₂ Ω) {r R : ℝ} (hrR : r < R)
    (hS₁ : S₁ ⊆ closedBall 0 r) (hS₂ : S₂ ⊆ closedBall 0 r) (hU : Ω ∩ ball 0 R ⊆ G₁ ∪ G₂)
    (hSG₁ : Disjoint S₁ G₁) (hSG₂ : Disjoint S₂ G₂) (hbs : ¬ IsBSPair Ω S₁ S₂) :
    ¬ SplitsBoundedly G₁ G₂ := by
  intro hs
  apply hbs
  intro F hF
  have hGsub : G₁ ∩ G₂ ⊆ Ω \ (S₁ ∪ S₂) := fun z hz ↦ ⟨hG₁Ω hz.1,
    fun h ↦ h.elim (fun h ↦ disjoint_left.1 hSG₁ h hz.1) fun h ↦ disjoint_left.1 hSG₂ h hz.2⟩
  -- the degenerate case in which both sets are empty
  by_cases hR : max r 0 < R
  swap
  · have hr : r < 0 := by
      by_contra h0
      rw [max_eq_left (not_lt.1 h0)] at hR
      exact hR hrR
    rw [closedBall_eq_empty.2 hr, subset_empty_iff] at hS₁ hS₂
    subst hS₁ hS₂
    exact ⟨F, fun _ ↦ 0, by simpa using hF, ⟨differentiableOn_const 0, 0, by simp⟩, by simp⟩
  obtain ⟨f₁, f₂, hf₁, hf₂, hsum⟩ := hs F (hF.mono hGsub)
  -- continuation of `f₁`, `f₂`
  obtain ⟨g₁, hg₁, hg₁f, hg₁F⟩ := exists_continuation hG₁ hG₂ hG₂Ω (h₁.isOpen_diff hΩ) hSG₂
    hF hf₁ hf₂ hsum
  obtain ⟨g₂, hg₂, hg₂f, hg₂F⟩ := exists_continuation hG₂ hG₁ hG₁Ω (h₂.isOpen_diff hΩ) hSG₁
    (by rwa [union_comm]) hf₂ hf₁
    (fun z hz ↦ (hsum z ⟨hz.2, hz.1⟩).trans (add_comm _ _))
  rw [union_comm G₂ G₁] at hg₂
  set H := G₁ ∪ G₂
  have hH : IsOpen H := hG₁.union hG₂
  have hHΩ : H ⊆ Ω := union_subset hG₁Ω hG₂Ω
  have hFg : ∀ z ∈ H, F z = g₁ z + g₂ z := by
    intro z hz
    by_cases h : z ∈ G₁
    · rw [hg₁f z h]
      by_cases h' : z ∈ G₂
      · rw [hg₂f z h', hsum z ⟨h, h'⟩]
      · rw [hg₂F z h]
        ring
    · have h' : z ∈ G₂ := hz.resolve_left h
      rw [hg₂f z h', hg₁F z h', sub_add_cancel]
  -- the cut-off function
  have hρ : 0 ≤ max r 0 := le_max_right _ _
  set ρ := max r 0
  let κ : ContDiffBump (0 : ℂ) :=
    ⟨ρ + (R - ρ) / 3, ρ + 2 * (R - ρ) / 3, by linarith, by linarith⟩
  have hκ1 : closedBall (0 : ℂ) r ⊆ interior {z | κ z = 1} := by
    refine Subset.trans (fun z hz ↦ ?_) (interior_maximal (t := ball 0 κ.rIn)
      (fun z hz ↦ κ.one_of_mem_closedBall (ball_subset_closedBall hz)) isOpen_ball)
    rw [mem_closedBall] at hz
    rw [mem_ball]
    have : r ≤ ρ := le_max_left _ _
    change dist z 0 < ρ + (R - ρ) / 3
    linarith
  have hκH : Ω ∩ tsupport κ ⊆ H := fun z hz ↦ by
    refine hU ⟨hz.1, closedBall_subset_ball ?_ (κ.tsupport_eq ▸ hz.2)⟩
    change ρ + 2 * (R - ρ) / 3 < R
    linarith
  have hSH : ∀ S : Set ℂ, S ⊆ Ω → S ⊆ closedBall 0 r → S ⊆ H := fun S hSΩ hSr z hz ↦
    hU ⟨hSΩ hz, closedBall_subset_ball hrR (hSr hz)⟩
  have hS₁H := hSH S₁ h₁.subset hS₁
  have hS₂H := hSH S₂ h₂.subset hS₂
  -- preseparation
  obtain ⟨φ₁, r₁, hφ₁, hr₁, e₁⟩ := exists_preseparation_of_subset hH hHΩ h₁ hg₁ κ.contDiff
    κ.hasCompactSupport (hS₁.trans hκ1) hκH
  obtain ⟨φ₂, r₂, hφ₂, hr₂, e₂⟩ := exists_preseparation_of_subset hH hHΩ h₂ hg₂ κ.contDiff
    κ.hasCompactSupport (hS₂.trans hκ1) hκH
  -- the remainder is bounded and analytic in `Ω`
  obtain ⟨h, hhb, hhF⟩ := exists_glued_remainder hH (h₁.isOpen_diff hΩ) (h₂.isOpen_diff hΩ)
    hS₁H hS₂H hF hφ₁ hφ₂ hr₁ hr₂ fun z hz n₁ n₂ ↦ by
      rw [hFg z hz, e₁ z hz n₁, e₂ z hz n₂]
      ring
  refine ⟨φ₁, fun z ↦ φ₂ z + h z, hφ₁, hφ₂.add (hhb.mono sdiff_subset), fun z hz ↦ ?_⟩
  change F z = φ₁ z + (φ₂ z + h z)
  rw [hhF z hz]
  ring

/-- **Section 3.2, Figures 7 and 8, as in the paper.** Let `G₁, G₂ ⊆ ℂ⁺` be open sets whose union
contains `ℂ⁺ ∩ {|z| < R}`, and let the arcs `oM_j` be the trajectories of `γ_j`, with `oM_j`
disjoint from `G_j`. If the arcs are not a bs-pair in `ℂ⁺` (see Theorem 7), not all functions of
`H^∞(G₁ ∩ G₂)` split. -/
theorem section3_2_not_splits_of_not_isBSPair (hG₁ : IsOpen G₁) (hG₂ : IsOpen G₂)
    (hG₁C : G₁ ⊆ upperHalfPlaneSet) (hG₂C : G₂ ⊆ upperHalfPlaneSet) {γ₁ γ₂ : ℝ → ℂ}
    (hγ₁ : IsArc γ₁) (hγ₂ : IsArc γ₂) (hd : Disjoint (trajectory γ₁) (trajectory γ₂))
    (hbs : ¬ IsBSPair upperHalfPlaneSet (trajectory γ₁) (trajectory γ₂)) {R : ℝ} (hR : 0 < R)
    (hU : upperHalfPlaneSet ∩ ball 0 R ⊆ G₁ ∪ G₂) (h₁ : Disjoint (trajectory γ₁) G₁)
    (h₂ : Disjoint (trajectory γ₂) G₂) : ¬ SplitsBoundedly G₁ G₂ := by
  have hb : ∀ γ : ℝ → ℂ, IsArc γ → Bornology.IsBounded (trajectory γ) := fun γ hγ ↦
    (isCompact_Icc.image_of_continuousOn hγ.contDiffOn.continuousOn).isBounded.subset
      (image_mono Ioc_subset_Icc_self)
  have hrc₁ := hγ₁.isRelClosed_trajectory
  have hrc₂ := hγ₂.isRelClosed_trajectory
  set v : Set ℂ := closedBall 0 (R / 2)
  have hk : closure (trajectory γ₁) ∩ closure (trajectory γ₂) ⊆ interior v := by
    rw [hγ₁.closure_trajectory, hγ₂.closure_trajectory]
    rintro z ⟨h1, h2⟩
    have hz : z = 0 := by
      by_contra hz
      exact disjoint_left.1 hd (h1.resolve_left hz) (h2.resolve_left hz)
    exact ball_subset_interior_closedBall (hz ▸ mem_ball_self (by positivity))
  refine not_splitsBoundedly_of_not_isBSPair isOpen_upperHalfPlaneSet hG₁ hG₂ hG₁C hG₂C
    (hrc₁.inter_isClosed isClosed_closedBall) (hrc₂.inter_isClosed isClosed_closedBall) (r := R / 2)
    (R := R) (by linarith) inter_subset_right inter_subset_right hU
    (h₁.mono_left inter_subset_left) (h₂.mono_left inter_subset_left)
    fun h ↦ hbs ?_
  exact (isBSPair_inter_iff isOpen_upperHalfPlaneSet hrc₁ hrc₂ (hb _ hγ₁) hd isClosed_closedBall
    hk).1 h

/-- **Section 3.2, the situation of Figure 7.** Let `G₁, G₂ ⊆ ℂ⁺` be open sets whose union contains
`ℂ⁺ ∩ {|z| < R}`, and let the arcs `oM_j` be the trajectories of `γ_j` near the origin, with `oM_j`
disjoint from `G_j`. If the arcs have the same tangent `τ` at the origin and `Im τ > 0`, not all
functions of `H^∞(G₁ ∩ G₂)` split. -/
theorem section3_2_not_splits (hG₁ : IsOpen G₁) (hG₂ : IsOpen G₂)
    (hG₁C : G₁ ⊆ upperHalfPlaneSet) (hG₂C : G₂ ⊆ upperHalfPlaneSet) {γ₁ γ₂ : ℝ → ℂ}
    (hγ₁ : IsArc γ₁) (hγ₂ : IsArc γ₂) (hd : Disjoint (trajectory γ₁) (trajectory γ₂))
    (hτ : unitTangent γ₁ = unitTangent γ₂) (him : 0 < (unitTangent γ₁).im) {R : ℝ} (hR : 0 < R)
    (hU : upperHalfPlaneSet ∩ ball 0 R ⊆ G₁ ∪ G₂) (h₁ : Disjoint (trajectory γ₁) G₁)
    (h₂ : Disjoint (trajectory γ₂) G₂) : ¬ SplitsBoundedly G₁ G₂ :=
  section3_2_not_splits_of_not_isBSPair hG₁ hG₂ hG₁C hG₂C hγ₁ hγ₂ hd
    (theorem7_IIa hγ₁ hγ₂ hd hτ him) hR hU h₁ h₂

/-! ### Examples -/

/-- The arc `t ↦ s t² / 4 + i t / 2`, `|s| ≤ 1`: it is an arc with unit tangent `i`. -/
private theorem isArc_parabola {s : ℝ} (hs : |s| ≤ 1) {γ : ℝ → ℂ}
    (hγ : ∀ t, γ t = ((s * t ^ 2 / 4 : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) * I) :
    IsArc γ ∧ unitTangent γ = I := by
  have hd : ∀ t : ℝ, HasDerivAt γ (((s * t / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * I) t := fun t ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ s * t ^ 2 / 4) (s * t / 2) t :=
      (((hasDerivAt_pow 2 t).const_mul s).div_const 4).congr_deriv (by push_cast; ring)
    have h2 : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2) t := (hasDerivAt_id' t).div_const 2
    rw [show γ = fun t : ℝ ↦ ((s * t ^ 2 / 4 : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) * I from funext hγ]
    exact h1.ofReal_comp.add (h2.ofReal_comp.mul_const I)
  have him : ∀ t, (γ t).im = t / 2 := fun t ↦ by
    rw [hγ, add_im, ofReal_im, im_ofReal_mul, Complex.I_im, zero_add, mul_one]
  refine ⟨isArc_of_hasDerivAt (H := 1) hd (by fun_prop) (fun a _ b _ ↦ ?_) (fun a _ b _ h ↦ ?_)
    (fun t _ h ↦ ?_) (by simp [hγ]) (fun t ht ↦ by rw [him]; exact half_pos ht.1), ?_⟩
  · rw [one_mul, add_sub_add_right_eq_sub, ← ofReal_sub, norm_real, Real.norm_eq_abs,
      show s * a / 2 - s * b / 2 = s / 2 * (a - b) by ring, abs_mul]
    refine mul_le_of_le_one_left (abs_nonneg _) ?_
    rw [abs_div, abs_two]
    linarith
  · have := congrArg Complex.im h
    rw [him, him] at this
    linarith
  · have := congrArg Complex.im h
    rw [add_im, ofReal_im, im_ofReal_mul, Complex.I_im, zero_im] at this
    norm_num at this
  · have e : derivWithin γ (Icc 0 1) 0 = ((1 / 2 : ℝ) : ℂ) * I := by
      rw [(hd 0).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc one_pos 0 (by simp))]
      simp
    rw [unitTangent, e, norm_mul, norm_I, mul_one, norm_real,
      Real.norm_of_nonneg (by norm_num), mul_div_cancel_left₀]
    norm_num

/-- **An example for Figure 7**: the Jordan domains `G₁ = {0 < y < 1, -1 < x < y²}` and
`G₂ = {0 < y < 1, -y² < x < 1}`. Their intersection is a Jordan domain, and not all functions of
`H^∞(G₁ ∩ G₂)` split. -/
theorem section3_2_example :
    let G₁ : Set ℂ := {z | z.im ∈ Ioo 0 1 ∧ -1 < z.re ∧ z.re < z.im ^ 2}
    let G₂ : Set ℂ := {z | z.im ∈ Ioo 0 1 ∧ -z.im ^ 2 < z.re ∧ z.re < 1}
    IsJordanDomain G₁ ∧ IsJordanDomain G₂ ∧ IsJordanDomain (G₁ ∩ G₂) ∧
      ¬ SplitsBoundedly G₁ G₂ := by
  intro G₁ G₂
  have hsq : ContinuousOn (fun y : ℝ ↦ y ^ 2) (Icc 0 1) := by fun_prop
  have hsq' : ContinuousOn (fun y : ℝ ↦ -y ^ 2) (Icc 0 1) := by fun_prop
  have hJ₁ : IsJordanDomain G₁ := by
    refine isJordanDomain_between' (α := fun _ ↦ -1) (β := fun y ↦ y ^ 2) continuousOn_const hsq
      (by norm_num) fun y _ ↦ ?_
    linarith [sq_nonneg y]
  have hJ₂ : IsJordanDomain G₂ := by
    refine isJordanDomain_between' (α := fun y ↦ -y ^ 2) (β := fun _ ↦ 1) hsq' continuousOn_const
      (by norm_num) fun y _ ↦ ?_
    linarith [sq_nonneg y]
  have hJ : IsJordanDomain (G₁ ∩ G₂) := by
    have e : G₁ ∩ G₂ = {z : ℂ | z.im ∈ Ioo 0 1 ∧ -z.im ^ 2 < z.re ∧ z.re < z.im ^ 2} := by
      ext z
      constructor
      · rintro ⟨⟨h, -, h1⟩, -, h2, -⟩
        exact ⟨h, h2, h1⟩
      · rintro ⟨h, h2, h1⟩
        have : z.im ^ 2 < 1 := pow_lt_one₀ h.1.le h.2 two_ne_zero
        exact ⟨⟨h, by linarith, h1⟩, h, h2, by linarith⟩
    rw [e]
    refine isJordanDomain_between' (α := fun y ↦ -y ^ 2) (β := fun y ↦ y ^ 2) hsq' hsq
      (by norm_num) fun y hy ↦ ?_
    have := pow_pos hy.1 2
    linarith
  refine ⟨hJ₁, hJ₂, hJ, ?_⟩
  set γ₁ : ℝ → ℂ := fun t ↦ ((1 * t ^ 2 / 4 : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) * I with hγ₁
  set γ₂ : ℝ → ℂ := fun t ↦ ((-1 * t ^ 2 / 4 : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) * I with hγ₂
  obtain ⟨a₁, τ₁⟩ := isArc_parabola (s := 1) (γ := γ₁) (by simp) fun _ ↦ rfl
  obtain ⟨a₂, τ₂⟩ := isArc_parabola (s := -1) (γ := γ₂) (by simp) fun _ ↦ rfl
  have re₁ : ∀ t, (γ₁ t).re = t ^ 2 / 4 := fun t ↦ by
    simp only [hγ₁, add_re, ofReal_re, re_ofReal_mul, Complex.I_re]; ring
  have re₂ : ∀ t, (γ₂ t).re = -(t ^ 2 / 4) := fun t ↦ by
    simp only [hγ₂, add_re, ofReal_re, re_ofReal_mul, Complex.I_re]; ring
  have im₁ : ∀ t, (γ₁ t).im = t / 2 := fun t ↦ by
    simp only [hγ₁, add_im, ofReal_im, im_ofReal_mul, Complex.I_im]; ring
  have im₂ : ∀ t, (γ₂ t).im = t / 2 := fun t ↦ by
    simp only [hγ₂, add_im, ofReal_im, im_ofReal_mul, Complex.I_im]; ring
  refine section3_2_not_splits hJ₁.isOpen hJ₂.isOpen (fun z hz ↦ hz.1.1) (fun z hz ↦ hz.1.1)
    a₁ a₂ ?_ (τ₁.trans τ₂.symm) (by simp [τ₁]) one_pos ?_ ?_ ?_
  · refine disjoint_left.2 ?_
    rintro _ ⟨t, ht, rfl⟩ ⟨u, hu, h⟩
    have h' := congrArg Complex.re h
    rw [re₁, re₂] at h'
    linarith [pow_pos ht.1 2, pow_pos hu.1 2]
  · rintro z ⟨hz0, hz⟩
    rw [mem_ball_zero_iff] at hz
    have h0 : 0 < z.im := hz0
    have hx := (abs_le.1 (abs_re_le_norm z))
    have hy := (le_abs_self z.im).trans (abs_im_le_norm z)
    have hy1 : z.im ∈ Ioo 0 1 := ⟨h0, hy.trans_lt hz⟩
    have := pow_pos h0 2
    by_cases h : z.re < z.im ^ 2
    · exact Or.inl ⟨hy1, by linarith, h⟩
    · exact Or.inr ⟨hy1, by linarith, by linarith⟩
  · refine disjoint_left.2 ?_
    rintro _ ⟨t, -, rfl⟩ ⟨-, -, h⟩
    rw [re₁, im₁] at h
    linarith
  · refine disjoint_left.2 ?_
    rintro _ ⟨t, -, rfl⟩ ⟨-, h, -⟩
    rw [re₂, im₂] at h
    linarith

/-! ### Arcs tangent to the boundary -/

/-- If `liminf (φ₂ - φ₁) / φ₁ > 0`, then `φ₂ - φ₁ ≥ l φ₁` near the origin for some `l > 0`. -/
private theorem exists_mul_le_of_liminf_pos {φ₁ φ₂ : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hpos : ∀ t ∈ Ioc 0 b, 0 < φ₁ t)
    (hlim : 0 < liminf (fun t ↦ (((φ₂ t - φ₁ t) / φ₁ t : ℝ) : EReal)) (𝓝[>] 0)) :
    ∃ l u : ℝ, 0 < l ∧ 0 < u ∧ u ≤ b ∧ ∀ t ∈ Ioc 0 u, l * φ₁ t ≤ φ₂ t - φ₁ t := by
  obtain ⟨l, hl0, hl⟩ := EReal.lt_iff_exists_real_btwn.1 hlim
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 (eventually_lt_of_lt_liminf hl)
  refine ⟨l, min u b, EReal.coe_pos.1 hl0, lt_min hu hb, min_le_right _ _, fun t ht ↦ ?_⟩
  have h1 : (l : EReal) < (((φ₂ t - φ₁ t) / φ₁ t : ℝ) : EReal) :=
    hsub ⟨ht.1, ht.2.trans (min_le_left _ _)⟩
  exact ((lt_div_iff₀ (hpos t ⟨ht.1, ht.2.trans (min_le_right _ _)⟩)).1
    (EReal.coe_lt_coe_iff.1 h1)).le

/-- If `liminf (φ₂ - φ₁) / φ₁ > 0`, then `φ₂ - φ₁ ≥ l φ₁` on the whole of `(0, b]` for some
`l > 0`: near the origin by the hypothesis, elsewhere by compactness. -/
private theorem exists_mul_le_on_Ioc {φ₁ φ₂ : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hc₁ : ContinuousOn φ₁ (Icc 0 b)) (hc₂ : ContinuousOn φ₂ (Icc 0 b))
    (hpos : ∀ t ∈ Ioc 0 b, 0 < φ₁ t) (hlt : ∀ t ∈ Ioc 0 b, φ₁ t < φ₂ t)
    (hlim : 0 < liminf (fun t ↦ (((φ₂ t - φ₁ t) / φ₁ t : ℝ) : EReal)) (𝓝[>] 0)) :
    ∃ l : ℝ, 0 < l ∧ ∀ t ∈ Ioc 0 b, l * φ₁ t ≤ φ₂ t - φ₁ t := by
  obtain ⟨l, u, hl, hu, hub, hle⟩ := exists_mul_le_of_liminf_pos hb hpos hlim
  have huI : Icc u b ⊆ Ioc (0 : ℝ) b := fun t ht ↦ ⟨hu.trans_le ht.1, ht.2⟩
  have hqc : ContinuousOn (fun t ↦ (φ₂ t - φ₁ t) / φ₁ t) (Icc u b) :=
    ((hc₂.sub hc₁).mono (huI.trans Ioc_subset_Icc_self)).div
      (hc₁.mono (huI.trans Ioc_subset_Icc_self)) fun t ht ↦ (hpos t (huI ht)).ne'
  obtain ⟨m, hm, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hub) hqc
  have hm0 : 0 < (φ₂ m - φ₁ m) / φ₁ m :=
    div_pos (sub_pos.2 (hlt m (huI hm))) (hpos m (huI hm))
  refine ⟨min l ((φ₂ m - φ₁ m) / φ₁ m), lt_min hl hm0, fun t ht ↦ ?_⟩
  have h0 := (hpos t ht).le
  rcases le_or_gt t u with h | h
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) h0).trans (hle t ⟨ht.1, h⟩)
  · exact (le_div_iff₀ (hpos t ht)).1 ((min_le_right _ _).trans (hmin ⟨h.le, ht.2⟩))

/-- Two functions of class `C¹` on a compact interval have a common Lipschitz constant. -/
private theorem exists_lipschitzOnWith_two {φ₁ φ₂ : ℝ → ℝ} {b : ℝ}
    (hφ₁ : ContDiffOn ℝ 1 φ₁ (Icc 0 b)) (hφ₂ : ContDiffOn ℝ 1 φ₂ (Icc 0 b)) :
    ∃ L, LipschitzOnWith L φ₁ (Icc 0 b) ∧ LipschitzOnWith L φ₂ (Icc 0 b) := by
  obtain ⟨L₁, h₁⟩ := hφ₁.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
  obtain ⟨L₂, h₂⟩ := hφ₂.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
  exact ⟨max L₁ L₂, h₁.weaken (le_max_left _ _), h₂.weaken (le_max_right _ _)⟩

/-- The set `O \ G`, `G` open, is relatively closed in `O`. -/
private theorem isRelClosed_sdiff_of_isOpen {O G : Set ℂ} (hG : IsOpen G) :
    IsRelClosed (O \ G) O :=
  ⟨Gᶜ, hG.isClosed_compl, sdiff_eq _ _⟩

/-- **Section 3.2, Figure 8, positive case.** Let `G₁, G₂ ⊆ ℂ⁺` be bounded open sets such that near
the origin the complement of `G₁` in `G₁ ∪ G₂` is below the graph of `φ₁` and the complement of `G₂`
is above the graph of `φ₂` or in `Re z ≤ 0`, where `φ₁ > 0` and `φ_j(0) = φ_j'(0) = 0`; let the
origin be the only common point of the closures of these complements. If
`liminf_{x → 0} (φ₂ - φ₁) / φ₁ > 0`, every function of `H^∞(G₁ ∩ G₂)` splits. (The hypothesis
`φ₁ < φ₂` of the paper follows near the origin.) -/
theorem section3_2_splits_of_tangent (hG₁ : IsOpen G₁) (hG₂ : IsOpen G₂)
    (hG₁C : G₁ ⊆ upperHalfPlaneSet) (hG₂C : G₂ ⊆ upperHalfPlaneSet)
    (hb₁ : Bornology.IsBounded G₁) (hb₂ : Bornology.IsBounded G₂) {φ₁ φ₂ : ℝ → ℝ} {b R : ℝ}
    (hb : 0 < b) (hR : 0 < R) (hφ₁ : IsFlatAtZero φ₁ b) (hφ₂ : IsFlatAtZero φ₂ b)
    (hpos : ∀ t ∈ Ioc 0 b, 0 < φ₁ t)
    (hcl : closure (G₂ \ G₁) ∩ closure (G₁ \ G₂) ⊆ {0})
    (h₁ : ∀ z ∈ (G₂ \ G₁) ∩ ball 0 R, 0 < z.re ∧ z.im ≤ φ₁ z.re)
    (h₂ : ∀ z ∈ (G₁ \ G₂) ∩ ball 0 R, 0 < z.re → φ₂ z.re ≤ z.im)
    (hlim : 0 < liminf (fun t ↦ (((φ₂ t - φ₁ t) / φ₁ t : ℝ) : EReal)) (𝓝[>] 0)) :
    SplitsBoundedly G₁ G₂ := by
  have hrc₁ : IsRelClosed ((G₁ ∪ G₂) \ G₁) (G₁ ∪ G₂) := isRelClosed_sdiff_of_isOpen hG₁
  have hrc₂ : IsRelClosed ((G₁ ∪ G₂) \ G₂) (G₁ ∪ G₂) := isRelClosed_sdiff_of_isOpen hG₂
  have e₁ : (G₁ ∪ G₂) \ G₁ = G₂ \ G₁ := union_sdiff_left
  have e₂ : (G₁ ∪ G₂) \ G₂ = G₁ \ G₂ := union_sdiff_right
  have hOG₁ : (G₁ ∪ G₂) \ ((G₁ ∪ G₂) \ G₁) = G₁ := Set.sdiff_sdiff_cancel_left subset_union_left
  have hOG₂ : (G₁ ∪ G₂) \ ((G₁ ∪ G₂) \ G₂) = G₂ := Set.sdiff_sdiff_cancel_left subset_union_right
  suffices IsBSPair (G₁ ∪ G₂) ((G₁ ∪ G₂) \ G₁) ((G₁ ∪ G₂) \ G₂) by
    rwa [isBSPair_iff_splitsBoundedly, hOG₁, hOG₂] at this
  have hO : IsOpen (G₁ ∪ G₂) := hG₁.union hG₂
  have hd : Disjoint ((G₁ ∪ G₂) \ G₁) ((G₁ ∪ G₂) \ G₂) := by
    rw [e₁, e₂]
    exact disjoint_sdiff_sdiff
  have hbd₁ : Bornology.IsBounded ((G₁ ∪ G₂) \ G₁) := e₁ ▸ hb₂.subset sdiff_subset
  have hbd₂ : Bornology.IsBounded ((G₁ ∪ G₂) \ G₂) := e₂ ▸ hb₁.subset sdiff_subset
  obtain ⟨l, u, hl, hu, hub, hle⟩ := exists_mul_le_of_liminf_pos hb hpos hlim
  set ρ := min R u / 2
  have hρ0 : 0 < ρ := half_pos (lt_min hR hu)
  have hρR : ρ < R := (half_lt_self (lt_min hR hu)).trans_le (min_le_left _ _)
  have hρu : ρ ≤ u := (half_le_self (lt_min hR hu).le).trans (min_le_right _ _)
  set v : Set ℂ := closedBall 0 ρ
  have hk : closure ((G₁ ∪ G₂) \ G₁) ∩ closure ((G₁ ∪ G₂) \ G₂) ⊆ interior v := by
    rw [e₁, e₂]
    refine hcl.trans (singleton_subset_iff.2 ?_)
    exact ball_subset_interior_closedBall (mem_ball_self hρ0)
  rw [← isBSPair_inter_iff hO hrc₁ hrc₂ hbd₁ hd isClosed_closedBall hk]
  obtain ⟨L, hL₁, hL₂⟩ := exists_lipschitzOnWith_two hφ₁.contDiffOn hφ₂.contDiffOn
  have hI : Icc 0 u ⊆ Icc 0 b := Icc_subset_Icc_right hub
  have hre : ∀ z ∈ v, z.re ≤ u ∧ z ∈ ball (0 : ℂ) R := fun z hz ↦
    ⟨(re_le_norm z).trans ((mem_closedBall_zero_iff.1 hz).trans hρu),
      closedBall_subset_ball hρR hz⟩
  refine isBSPair_of_graphs hO (union_subset hG₁C hG₂C) (hrc₁.inter_isClosed isClosed_closedBall)
    (hrc₂.inter_isClosed isClosed_closedBall) (hbd₁.subset inter_subset_left)
    (hbd₂.subset inter_subset_left)
    hu (hL₁.mono hI)
    (hL₂.mono hI) hφ₁.map_zero hφ₂.map_zero (fun t ht ↦ hpos t ⟨ht.1, ht.2.trans hub⟩) hl hle
    (fun z hz ↦ ?_) (fun z hz ↦ ?_)
  · have := h₁ z ⟨e₁ ▸ hz.1, (hre z hz.2).2⟩
    exact ⟨⟨this.1, (hre z hz.2).1⟩, this.2⟩
  · rcases le_or_gt z.re 0 with h | h
    · exact Or.inl h
    · exact Or.inr ⟨(hre z hz.2).1, h₂ z ⟨e₂ ▸ hz.1, (hre z hz.2).2⟩ h⟩

/-- The graph of a flat function over `[0, 1]` is close to the origin for small `t`. -/
private theorem eventually_norm_graphPt_lt {φ : ℝ → ℝ} (hφ : IsFlatAtZero φ 1) {ρ : ℝ}
    (hρ : 0 < ρ) : ∀ᶠ t in 𝓝[Icc 0 1] (0 : ℝ), ‖graphPt φ t‖ < ρ := by
  have h1 : ContinuousWithinAt φ (Icc 0 1) 0 := hφ.contDiffOn.continuousOn 0 (by simp)
  have hc : ContinuousWithinAt (fun t ↦ ‖graphPt φ t‖) (Icc 0 1) 0 :=
    ((Complex.continuous_ofReal.continuousWithinAt).add
      ((Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt h1).mul
        continuousWithinAt_const)).norm
  refine hc.eventually_lt_const ?_
  simpa [graphPt, hφ.map_zero] using hρ

/-- The graphs of `φ₁`, `φ₂` over a short interval are not a bs-pair in the first quadrant: this is
Theorem 6. -/
private theorem exists_not_isBSPair_graphs {φ₁ φ₂ : ℝ → ℝ} (hφ₁ : IsHolderFlatAtZero φ₁ 1)
    (hφ₂ : IsHolderFlatAtZero φ₂ 1) (hpos : ∀ t ∈ Ioc (0 : ℝ) 1, 0 < φ₁ t)
    (hlt : ∀ t ∈ Ioc (0 : ℝ) 1, φ₁ t < φ₂ t)
    (hlim : Tendsto (fun t ↦ (φ₂ t - φ₁ t) / φ₁ t) (𝓝[>] 0) (𝓝 0)) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ S₁ S₂ : Set ℂ, IsRelClosed S₁ {z | 0 < z.re ∧ 0 < z.im} ∧
      IsRelClosed S₂ {z | 0 < z.re ∧ 0 < z.im} ∧ S₁ ⊆ closedBall 0 ρ ∧ S₂ ⊆ closedBall 0 ρ ∧
      (∀ z ∈ S₁, z.im = φ₁ z.re) ∧ (∀ z ∈ S₂, z.im = φ₂ z.re) ∧
      ¬ IsBSPair {z | 0 < z.re ∧ 0 < z.im} S₁ S₂ := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1
    ((eventually_norm_graphPt_lt hφ₁.toIsFlatAtZero hρ).and
      (eventually_norm_graphPt_lt hφ₂.toIsFlatAtZero hρ))
  set b : ℝ := min (ε / 2) 1
  have hb0 : 0 < b := lt_min (half_pos hε) one_pos
  have hb1 : b ≤ 1 := min_le_right _ _
  have hbI : Ioc 0 b ⊆ Ioc (0 : ℝ) 1 := Ioc_subset_Ioc_right hb1
  have hnorm : ∀ t ∈ Ioc 0 b, ‖graphPt φ₁ t‖ < ρ ∧ ‖graphPt φ₂ t‖ < ρ := by
    intro t ht
    refine hball ⟨?_, Ioc_subset_Icc_self (hbI ht)⟩
    rw [mem_ball, Real.dist_0_eq_abs, abs_of_pos ht.1]
    exact (ht.2.trans (min_le_left _ _)).trans_lt (half_lt_self hε)
  set Ω : Set ℂ := {z | 0 < z.re ∧ 0 < z.im}
  have hΩ : IsOpen Ω := (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt continuous_const Complex.continuous_im)
  have h0Ω : (0 : ℂ) ∉ Ω := fun h ↦ lt_irrefl (0 : ℝ) (by simpa using h.1)
  have hre : ∀ (φ : ℝ → ℝ) t, (graphPt φ t).re = t := fun φ t ↦ by simp [graphPt]
  have him : ∀ (φ : ℝ → ℝ) t, (graphPt φ t).im = φ t := fun φ t ↦ by simp [graphPt]
  have hsub : ∀ φ : ℝ → ℝ, (∀ t ∈ Ioc (0 : ℝ) 1, 0 < φ t) → graphPt φ '' Ioc 0 b ⊆ Ω := by
    rintro φ hφ _ ⟨t, ht, rfl⟩
    exact ⟨(hre φ t).symm ▸ ht.1, (him φ t).symm ▸ hφ t (hbI ht)⟩
  have hpos₂ : ∀ t ∈ Ioc (0 : ℝ) 1, 0 < φ₂ t := fun t ht ↦ (hpos t ht).trans (hlt t ht)
  have hS₁ := hsub φ₁ hpos
  have hS₂ := hsub φ₂ hpos₂
  have himg : ∀ φ : ℝ → ℝ, ∀ z ∈ graphPt φ '' Ioc 0 b, z.im = φ z.re := by
    rintro φ _ ⟨t, -, rfl⟩
    rw [him, hre]
  have hball₂ : ∀ φ : ℝ → ℝ, (∀ t ∈ Ioc 0 b, ‖graphPt φ t‖ < ρ) →
      graphPt φ '' Ioc 0 b ⊆ closedBall 0 ρ := by
    rintro φ h _ ⟨t, ht, rfl⟩
    exact mem_closedBall_zero_iff.2 (h t ht).le
  refine ⟨_, _, isRelClosed_graph (hφ₁.toIsFlatAtZero.mono hb0 hb1) h0Ω hS₁,
    isRelClosed_graph (hφ₂.toIsFlatAtZero.mono hb0 hb1) h0Ω hS₂,
    hball₂ φ₁ fun t ht ↦ (hnorm t ht).1, hball₂ φ₂ fun t ht ↦ (hnorm t ht).2,
    himg φ₁, himg φ₂, ?_⟩
  exact theorem6 (k := 1) (R := 1) hΩ h0Ω hb0 (hφ₁.mono hb0 hb1) (hφ₂.mono hb0 hb1)
    (fun t ht ↦ hpos t (hbI ht)) (fun t ht ↦ hlt t (hbI ht))
    (EReal.tendsto_coe.2 hlim).liminf_eq one_pos one_pos (fun z hz ↦ ⟨hz.1.1, hz.1.2.1⟩) hS₁ hS₂

/-- **Tangent arcs, negative case, corner form** (`G₁ ∪ G₂` has a corner at `0`, as in the example
printed at the end of Section 3.2). Let `0 < φ₁ < φ₂` on `(0, 1]`, `H > 0`, `φ_j ∈ C^{1+ε}([0, 1])`,
`φ_j(0) = φ_j'(0) = 0` and `lim_{x → 0} (φ₂ - φ₁) / φ₁ = 0`. Then not all functions of `H^∞(G₁ ∩
G₂)` split, for `G₁ = {0 < x < 1, 0 < y < φ₂(x)}` and `G₂ = {0 < x < 1, φ₁(x) < y < H}`. (The paper
assumes `φ_j ∈ C¹` here, but refers to Theorem 7, which needs `C^{1+ε}`.) -/
theorem section3_2_not_splits_tangent {φ₁ φ₂ : ℝ → ℝ} {H : ℝ} (hφ₁ : IsHolderFlatAtZero φ₁ 1)
    (hφ₂ : IsHolderFlatAtZero φ₂ 1) (hpos : ∀ t ∈ Ioc (0 : ℝ) 1, 0 < φ₁ t)
    (hlt : ∀ t ∈ Ioc (0 : ℝ) 1, φ₁ t < φ₂ t) (hH : 0 < H)
    (hlim : Tendsto (fun t ↦ (φ₂ t - φ₁ t) / φ₁ t) (𝓝[>] 0) (𝓝 0)) :
    ¬ SplitsBoundedly {z | z.re ∈ Ioo 0 1 ∧ 0 < z.im ∧ z.im < φ₂ z.re}
      {z | z.re ∈ Ioo 0 1 ∧ φ₁ z.re < z.im ∧ z.im < H} := by
  set R : ℝ := min 1 H
  have hR0 : 0 < R := lt_min one_pos hH
  -- the graphs near the origin, in the disc of radius `R / 2`
  obtain ⟨S₁, S₂, hrc₁, hrc₂, hb₁, hb₂, g₁, g₂, hbs⟩ :=
    exists_not_isBSPair_graphs hφ₁ hφ₂ hpos hlt hlim (half_pos hR0)
  have hΩ : IsOpen {z : ℂ | 0 < z.re ∧ 0 < z.im} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_const Complex.continuous_im)
  have hc₁ := hφ₁.contDiffOn.continuousOn
  have hc₂ := hφ₂.contDiffOn.continuousOn
  refine not_splitsBoundedly_of_not_isBSPair hΩ
    (isOpen_between (α := fun _ ↦ 0) continuousOn_const hc₂)
    (isOpen_between (β := fun _ ↦ H) hc₁ continuousOn_const)
    (fun z hz ↦ ⟨hz.1.1, hz.2.1⟩)
    (fun z hz ↦ ⟨hz.1.1, (hpos _ (Ioo_subset_Ioc_self hz.1)).trans hz.2.1⟩)
    hrc₂ hrc₁ (r := R / 2) (R := R) (half_lt_self hR0) hb₂ hb₁
    (fun z hz ↦ ?_) ?_ ?_ fun h ↦ hbs h.symm
  · obtain ⟨hz, hzR⟩ := hz
    rw [mem_ball_zero_iff] at hzR
    have h1 : z.re < 1 := (re_le_norm z).trans_lt (hzR.trans_le (min_le_left _ _))
    have h2 : z.im < H := (im_le_norm z).trans_lt (hzR.trans_le (min_le_right _ _))
    have hzI : z.re ∈ Ioo 0 1 := ⟨hz.1, h1⟩
    rcases lt_or_ge z.im (φ₂ z.re) with h | h
    · exact Or.inl ⟨hzI, hz.2, h⟩
    · exact Or.inr ⟨hzI, (hlt _ (Ioo_subset_Ioc_self hzI)).trans_le h, h2⟩
  · exact disjoint_left.2 fun z hz h ↦ h.2.2.ne (g₂ z hz)
  · exact disjoint_left.2 fun z hz h ↦ h.2.1.ne' (g₁ z hz)

/-- The polynomials `p x² + q x³` satisfy condition (17). -/
private theorem isHolderFlatAtZero_poly (p q : ℝ) {φ : ℝ → ℝ}
    (hφ : ∀ x, φ x = p * x ^ 2 + q * x ^ 3) : IsHolderFlatAtZero φ 1 := by
  have e : φ = fun x ↦ p * x ^ 2 + q * x ^ 3 := funext hφ
  have hd : ∀ t : ℝ, HasDerivAt φ (2 * p * t + 3 * q * t ^ 2) t := fun t ↦ by
    have h : HasDerivAt (fun x : ℝ ↦ p * x ^ 2 + q * x ^ 3)
        (p * ((2 : ℕ) * t ^ (2 - 1)) + q * ((3 : ℕ) * t ^ (3 - 1))) t :=
      ((hasDerivAt_pow 2 t).const_mul p).add ((hasDerivAt_pow 3 t).const_mul q)
    rw [e]
    exact h.congr_deriv (by push_cast; ring)
  refine isHolderFlatAtZero_of_hasDerivAt (H := 2 * |p| + 6 * |q|) hd (by fun_prop) (by simp [hφ])
    (by ring) fun s hs t ht ↦ ?_
  rw [show 2 * p * s + 3 * q * s ^ 2 - (2 * p * t + 3 * q * t ^ 2) =
    (2 * p + 3 * q * (s + t)) * (s - t) by ring, abs_mul]
  refine mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans ?_) (abs_nonneg _)
  have h1 : |s + t| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
  rw [abs_mul, abs_mul, abs_mul, abs_two, abs_of_pos (three_pos (α := ℝ))]
  linarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg three_pos.le (abs_nonneg q))]

/-- **An example of the negative case with tangent arcs**: `φ₁(x) = x²`, `φ₂(x) = x² + x³`,
`G₁ = {0 < x < 1, 0 < y < φ₂(x)}`, `G₂ = {0 < x < 1, φ₁(x) < y < 3}`. -/
theorem section3_2_example_tangent :
    let G₁ : Set ℂ := {z | z.re ∈ Ioo 0 1 ∧ 0 < z.im ∧ z.im < z.re ^ 2 + z.re ^ 3}
    let G₂ : Set ℂ := {z | z.re ∈ Ioo 0 1 ∧ z.re ^ 2 < z.im ∧ z.im < 3}
    IsJordanDomain G₁ ∧ IsJordanDomain G₂ ∧ IsJordanDomain (G₁ ∩ G₂) ∧
      ¬ SplitsBoundedly G₁ G₂ := by
  intro G₁ G₂
  set φ₁ : ℝ → ℝ := fun x ↦ x ^ 2 with hφ₁
  set φ₂ : ℝ → ℝ := fun x ↦ x ^ 2 + x ^ 3 with hφ₂
  have hf₁ : IsHolderFlatAtZero φ₁ 1 := isHolderFlatAtZero_poly 1 0 fun x ↦ by simp [hφ₁]
  have hf₂ : IsHolderFlatAtZero φ₂ 1 := isHolderFlatAtZero_poly 1 1 fun x ↦ by simp [hφ₂]
  have hpos : ∀ t ∈ Ioc (0 : ℝ) 1, 0 < φ₁ t := fun t ht ↦ pow_pos ht.1 2
  have hlt : ∀ t ∈ Ioc (0 : ℝ) 1, φ₁ t < φ₂ t := fun t ht ↦
    lt_add_of_pos_right _ (pow_pos ht.1 3)
  have h3 : ∀ t ∈ Ioc (0 : ℝ) 1, φ₂ t < 3 := fun t ht ↦ by
    have h2 : t ^ 2 ≤ 1 := pow_le_one₀ ht.1.le ht.2
    have h3 : t ^ 3 ≤ 1 := pow_le_one₀ ht.1.le ht.2
    simp only [hφ₂]
    linarith
  have hc₁ := hf₁.contDiffOn.continuousOn
  have hc₂ := hf₂.contDiffOn.continuousOn
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact isJordanDomain_between (α := fun _ ↦ 0) continuousOn_const hc₂ (by simp [hφ₂])
      fun t ht ↦ (hpos t ht).trans (hlt t ht)
  · exact isJordanDomain_between (β := fun _ ↦ 3) hc₁ continuousOn_const (by simp [hφ₁])
      fun t ht ↦ (hlt t ht).trans (h3 t ht)
  · have e : G₁ ∩ G₂ = {z : ℂ | z.re ∈ Ioo 0 1 ∧ φ₁ z.re < z.im ∧ z.im < φ₂ z.re} := by
      ext z
      constructor
      · rintro ⟨⟨h, -, h1⟩, -, h2, -⟩
        exact ⟨h, h2, h1⟩
      · rintro ⟨h, h2, h1⟩
        exact ⟨⟨h, (hpos _ (Ioo_subset_Ioc_self h)).trans h2, h1⟩, h, h2,
          h1.trans (h3 _ (Ioo_subset_Ioc_self h))⟩
    rw [e]
    exact isJordanDomain_between hc₁ hc₂ (by simp [hφ₁, hφ₂]) hlt
  · refine section3_2_not_splits_tangent hf₁ hf₂ hpos hlt three_pos ?_
    have h : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [hφ₁, hφ₂]
    field_simp
    ring

/-- **Tangent arcs, positive case, corner form** (as in the example printed at the end of Section
3.2). Let `0 < φ₁ < φ₂` on `(0, 1]`, `φ₂ < H` on `(0, 1)`, `φ_j(0) = φ_j'(0) = 0` and `liminf_{x →
0} (φ₂ - φ₁) / φ₁ > 0`. Then for the domains `G₁ = {0 < x < 1, 0 < y < φ₂(x)}` and `G₂ = {0 < x < 1,
φ₁(x) < y < H}` every function of `H^∞(G₁ ∩ G₂)` splits. -/
theorem section3_2_splits {φ₁ φ₂ : ℝ → ℝ} {H : ℝ} (hφ₁ : IsFlatAtZero φ₁ 1)
    (hφ₂ : IsFlatAtZero φ₂ 1) (hpos : ∀ t ∈ Ioc (0 : ℝ) 1, 0 < φ₁ t)
    (hlt : ∀ t ∈ Ioc (0 : ℝ) 1, φ₁ t < φ₂ t) (hH : ∀ t ∈ Ioo (0 : ℝ) 1, φ₂ t < H)
    (hlim : 0 < liminf (fun t ↦ (((φ₂ t - φ₁ t) / φ₁ t : ℝ) : EReal)) (𝓝[>] 0)) :
    SplitsBoundedly {z | z.re ∈ Ioo 0 1 ∧ 0 < z.im ∧ z.im < φ₂ z.re}
      {z | z.re ∈ Ioo 0 1 ∧ φ₁ z.re < z.im ∧ z.im < H} := by
  set G₁ : Set ℂ := {z | z.re ∈ Ioo 0 1 ∧ 0 < z.im ∧ z.im < φ₂ z.re}
  set G₂ : Set ℂ := {z | z.re ∈ Ioo 0 1 ∧ φ₁ z.re < z.im ∧ z.im < H}
  set O : Set ℂ := {z | z.re ∈ Ioo 0 1 ∧ 0 < z.im ∧ z.im < H}
  have hc₁ := hφ₁.contDiffOn.continuousOn
  have hc₂ := hφ₂.contDiffOn.continuousOn
  have hG₁ : IsOpen G₁ := isOpen_between (α := fun _ ↦ 0) continuousOn_const hc₂
  have hG₂ : IsOpen G₂ := isOpen_between (β := fun _ ↦ H) hc₁ continuousOn_const
  have hO : IsOpen O :=
    isOpen_between (α := fun _ ↦ 0) (β := fun _ ↦ H) continuousOn_const continuousOn_const
  have h₁O : G₁ ⊆ O := fun z hz ↦ ⟨hz.1, hz.2.1, hz.2.2.trans (hH _ hz.1)⟩
  have h₂O : G₂ ⊆ O := fun z hz ↦
    ⟨hz.1, (hpos _ (Ioo_subset_Ioc_self hz.1)).trans hz.2.1, hz.2.2⟩
  have hbO : Bornology.IsBounded O := by
    refine ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).reProdIm
      (isCompact_Icc (a := (0 : ℝ)) (b := H))).isBounded.subset
      fun z hz ↦ ?_
    exact ⟨Ioo_subset_Icc_self hz.1, hz.2.1.le, hz.2.2.le⟩
  suffices IsBSPair O (O \ G₂) (O \ G₁) by
    rw [isBSPair_iff_splitsBoundedly, Set.sdiff_sdiff_cancel_left h₂O,
      Set.sdiff_sdiff_cancel_left h₁O] at this
    exact this.symm
  obtain ⟨l, hl, hle⟩ := exists_mul_le_on_Ioc one_pos hc₁ hc₂ hpos hlt hlim
  obtain ⟨L, hL₁, hL₂⟩ := exists_lipschitzOnWith_two hφ₁.contDiffOn hφ₂.contDiffOn
  refine isBSPair_of_graphs hO (fun z hz ↦ hz.2.1) (isRelClosed_sdiff_of_isOpen hG₂)
    (isRelClosed_sdiff_of_isOpen hG₁) (hbO.subset sdiff_subset) (hbO.subset sdiff_subset) one_pos
    hL₁ hL₂ hφ₁.map_zero hφ₂.map_zero hpos hl hle (fun z hz ↦ ?_) (fun z hz ↦ ?_)
  · exact ⟨Ioo_subset_Ioc_self hz.1.1, not_lt.1 fun h ↦ hz.2 ⟨hz.1.1, h, hz.1.2.2⟩⟩
  · exact Or.inr ⟨hz.1.1.2.le, not_lt.1 fun h ↦ hz.2 ⟨hz.1.1, hz.1.2.1, h⟩⟩

/-- The example printed at the end of Section 3.2: `G₁ = {0 < x < 1, 0 < y < 2x²}` and
`G₂ = {0 < x < 1, x² < y < 2}`. -/
theorem section3_2_example_splits :
    SplitsBoundedly {z | z.re ∈ Ioo 0 1 ∧ 0 < z.im ∧ z.im < 2 * z.re ^ 2}
      {z | z.re ∈ Ioo 0 1 ∧ z.re ^ 2 < z.im ∧ z.im < 2} := by
  have hf₁ : IsHolderFlatAtZero (fun x : ℝ ↦ x ^ 2) 1 :=
    isHolderFlatAtZero_poly 1 0 fun x ↦ by simp
  have hf₂ : IsHolderFlatAtZero (fun x : ℝ ↦ 2 * x ^ 2) 1 :=
    isHolderFlatAtZero_poly 2 0 fun x ↦ by simp
  refine section3_2_splits hf₁.toIsFlatAtZero hf₂.toIsFlatAtZero (fun t ht ↦ pow_pos ht.1 2)
    (fun t ht ↦ by linarith [pow_pos ht.1 2])
    (fun t ht ↦ by linarith [pow_lt_one₀ ht.1.le ht.2 two_ne_zero]) ?_
  have h : Tendsto (fun t : ℝ ↦ (((2 * t ^ 2 - t ^ 2) / t ^ 2 : ℝ) : EReal)) (𝓝[>] 0)
      (𝓝 ((1 : ℝ) : EReal)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    congr 1
    field_simp
    ring
  rw [h.liminf_eq]
  exact EReal.coe_pos.2 one_pos

end SepSing
