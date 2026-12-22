/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import SeparationOfSingularities.Defs

/-!
# Carleson measures in the upper half-plane

Elementary properties of `SepSing.IsCarlesonHalfPlane`, and the Poisson type bound
`∫_{0 < Im w ≤ Im z} Im z / |w - z̄|² dν(w) ≤ K`, which is what the formula of Jones uses.
-/

public section

open Complex Set MeasureTheory Metric Filter Topology UpperHalfPlane
open scoped ENNReal ComplexConjugate Real

namespace SepSing

variable {ν ν' : Measure ℂ}

/-- A measure below a Carleson measure is a Carleson measure. -/
theorem IsCarlesonHalfPlane.mono (h : IsCarlesonHalfPlane ν) (hle : ν' ≤ ν) :
    IsCarlesonHalfPlane ν' := sorry

/-- The sum of two Carleson measures. -/
theorem IsCarlesonHalfPlane.add (h : IsCarlesonHalfPlane ν) (h' : IsCarlesonHalfPlane ν') :
    IsCarlesonHalfPlane (ν + ν') := sorry

/-- A multiple of a Carleson measure. -/
theorem IsCarlesonHalfPlane.smul (h : IsCarlesonHalfPlane ν) {c : ℝ≥0∞} (hc : c ≠ ∞) :
    IsCarlesonHalfPlane (c • ν) := sorry

/-- A bounded density that vanishes above some height gives a Carleson measure. -/
theorem isCarlesonHalfPlane_withDensity_of_le {w : ℂ → ℝ≥0∞} {M R : ℝ}
    (hM : ∀ᵐ z ∂volume.restrict upperHalfPlaneSet, w z ≤ ENNReal.ofReal M)
    (hR : ∀ᵐ z ∂volume.restrict upperHalfPlaneSet, R < z.im → w z = 0) :
    IsCarlesonHalfPlane ((volume.restrict upperHalfPlaneSet).withDensity w) := sorry

/-- A Carleson measure is finite on the bounded subsets of the half-plane. -/
theorem IsCarlesonHalfPlane.measure_inter_ball_lt_top (h : IsCarlesonHalfPlane ν) (R : ℝ) :
    ν (upperHalfPlaneSet ∩ ball 0 R) < ∞ := sorry

/-- **Poisson type bound.** For a Carleson measure `ν`, the integrals
`∫_{0 < Im w ≤ Im z} Im z / |w - z̄|² dν(w)` are bounded uniformly in `z`. -/
theorem IsCarlesonHalfPlane.exists_lintegral_le (h : IsCarlesonHalfPlane ν) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z : ℂ, 0 < z.im →
      ∫⁻ w in {w : ℂ | 0 < w.im ∧ w.im ≤ z.im}, ENNReal.ofReal (z.im / ‖w - conj z‖ ^ 2) ∂ν ≤
        ENNReal.ofReal K := sorry

end SepSing
