# M04 Carleson, Jones (Theorem 2, Section 1.5)
## Carleson
`mono`, `add`, `smul`: clear (`C ≥ 0` may be assumed, replacing `C` by `max C 0`).
**isCarlesonHalfPlane_withDensity_of_le**: the measure of a box of side `s = b - a` is `≤ M · s · min(s, R⁺) ≤ M R⁺ s`: the density vanishes a.e. for `Im z > R`.
**measure_inter_ball_lt_top**: `ℂ⁺ ∩ ball 0 R ⊆ (-R, R) × (0, 2R)`, a box (`R > 0`).
**exists_lintegral_le.** `x = Re z`, `η = Im z`. For `n ∈ ℤ` let `Q_n = {w : x + nη ≤ Re w < x + (n+1)η, 0 < Im w ≤ η}`. It is contained in the box with `a = x + nη - η/2`, `b = a + 2η`, so `ν(Q_n) ≤ 2Cη`. On `Q_n`,
`|w - z̄|² ≥ η² + (Re w - x)² ≥ η²(1 + m²)` with `m = min(|n|, |n+1|)`, as `Im(w - z̄) = Im w + η ≥ η`. So the integral is `≤ ∑_n η · 2Cη / (η²(1 + m_n²)) = 2C ∑ 1/(1+m_n²)`, a convergent series.

Shorter: `|w−z̄|² ≥ |w−Re z|² + (Im z)²` for `Im w > 0`, and the toolkit lemma `AnalysisToolkit.IsCarlesonWith.lintegral_poisson_le_two_mul` (`AnalysisToolkit.Sequences.CarlesonLine`) for `ν.restrict ℂ⁺`, constant `2C`: a half-disc lies in the box `(x−r, x+r) × (0, 2r)`.

## Jones
**lintegral_exp_neg_measure_Iic_le_one.** (The paper has a density `f(t)dt` and the substitution `∫_0^{R_0} e^{-t}dt`.) `e^{-s} = ∫_0^∞ 1_{s < L} e^{-L} dL`. By Tonelli the integral is `∫_0^∞ e^{-L} m{t : m(-∞,t] < L} dL`. The set `E_L = {t : m(-∞,t] < L}` is a lower
set, a union of an increasing sequence of `(-∞, t_n]` with `t_n ∈ E_L` (or empty), so `m(E_L) ≤ L`; and `∫_0^∞ L e^{-L} dL = 1`.

Notation: `z, ζ ∈ ℂ⁺`, `P(ζ) = {0 < Im w ≤ Im ζ}`, `E(z, ζ) = jonesExponent σ z ζ`. All integrals of `σ` are over `ℂ⁺`, where `σ` is integrable.
* `|−i/(z−w̄) + i/(ζ−w̄)| = |z−ζ|/(|z−w̄||ζ−w̄|) ≤ |z−ζ|/(Im z · Im ζ)`: the exponent converges absolutely. `E(·, ζ)` is holomorphic in `ℂ⁺` (`TauCeti.hasDerivAt_integral_of_dominated_of_differentiableOn`, `TauCeti.Analysis.Complex.ParametricIntegralHolomorphy`, or `hasDerivAt_integral_of_dominated_loc_of_deriv_le`), `E(ζ, ζ) = 0`.
* `Re(−i/(z−w̄)) = −(Im z + Im w)/|z−w̄|²`; `Re(i/(ζ−w̄)) = (Im ζ + Im w)/|ζ−w̄|² ≤ 2 Im ζ/|ζ−w̄|²` on `P(ζ)`. With `K` from `exists_lintegral_le` for `ν = σ dA` on `ℂ⁺`:
  `Re E(z, ζ) ≤ 2K − ∫_{P(ζ)} (Im w + Im z)/|z−w̄|² σ(w) dA(w)`.
**isWeakDbarSol_jonesSolution.** `K(z, ζ) = (1/π) H_ζ(z)/(z−ζ)`, `H_ζ(z) = 2i Im ζ/(z−ζ̄) · exp(αE(z,ζ))` holomorphic in `ℂ⁺`, `H_ζ(ζ) = 1`; `|H_ζ(z)| ≤ 2e^{2αK}`, since `Im ζ ≤ |z−ζ̄|`. Measurability of `(z,ζ) ↦ K(z,ζ)` : parametric integrals
(`AEStronglyMeasurable.integral_prod_right'`, `σ` is only a.e. measurable; `σ ≥ 0` a.e. by `hρσ`). For a test function `a` supported in `ℂ⁺`: `∫|K(z,ζ)||∂̄a(z)|dA(z) ≤ C` uniformly in `ζ`, `ρ` integrable, so Fubini holds and `u` is locally integrable. Toolkit `cauchyTransform_mul_dbar`:
`∫ K(z,ζ) ∂̄a(z) dA(z) = −a(ζ)`. So `∫ u ∂̄a = −∫ ρ a`. (`ρ` integrable from `hρ`, `hρσ`, `hσ`.)
For `α < 0`: `Re(αE) ≤ |α|∫(Im z+Im w)/|z−w̄|² σ ≤ |α|‖σ‖₁/Im z`, bounded on the support of `a`, instead of `|H_ζ| ≤ 2e^{2αK}`.
**exists_norm_jonesSolution_le.** If `σ ≥ 0` a.e. fails there is no such `ρ`. `|u(z)| ≤ (2/π)e^{2αK}(I₁ + I₂)`, where the integrand is `|z−ζ|⁻¹ Im ζ |z−ζ̄|⁻¹ exp(−α∫_{P(ζ)} (Im w + Im z)/|z−w̄|² σ) σ(ζ)`, over `2|z−ζ| ≥ Im z` and over `2|z−ζ| < Im z`.
* `I₁`: `|z−ζ̄| ≤ 2 Im z + |z−ζ| ≤ 5|z−ζ|`. So `I₁ ≤ 5∫ (Im ζ/|z−ζ̄|²) exp(−α∫_{P(ζ)} (Im w/|z−w̄|²)σ) σ(ζ)`. Let `m` be the image under `Im` of the measure `α (Im w/|z−w̄|²) σ dA` on `ℂ⁺`; it is finite, as `Im w ≤ |z−w̄|` and `|z−w̄| ≥ Im z`. The
  integral is `α⁻¹∫ exp(−m(−∞,t]) dm(t) ≤ α⁻¹`.
* `I₂`: `Im z/2 ≤ Im ζ ≤ (3/2) Im z`, `|z−ζ̄| ≥ Im z`, `σ(ζ) ≤ 2C/Im z` a.e.: `I₂ ≤ (3/2)(2C/Im z)∫_{|z−ζ|<Im z/2} dA/|z−ζ| = 3πC`.
Work with `∫⁻` and `ENNReal.ofReal`. The bound does not depend on `ρ`. If `ρ` is not measurable the Bochner integral is `0` or is bounded in the same way (`norm_integral_le_lintegral_norm`).
**theorem2**: `σ = ‖ρ‖`, any `α` (say `1`; the paper takes `α⁻¹ = sup_ζ ∫_{P(ζ)} 2Im ζ/|w−ζ̄|² |ρ|`).

## Implementation notes
* `exists_lintegral_le` uses the toolkit lemma (the "Shorter" route), with `K = 4 max(C, 0)`.
* `I₂`: it is enough to bound `Im ζ σ(ζ) ≤ C` and `|z−ζ̄| ≥ Im z` directly; this gives `I₂ ≤ πC`, without the two-sided bound on `Im ζ`.
* Measurability: `σ` is replaced by a measurable function equal to it a.e., which does not change the exponent anywhere; then `StronglyMeasurable.integral_prod_right'` applies.
* Weak equation: one bound `|K(z,ζ)| ≤ (2/π) exp(|α|(2K + ‖σ‖₁/δ)) / |z−ζ|` for `Im z ≥ δ` serves all real `α`.
* The estimate `m {t : m(-∞,t] < L} ≤ L` is the private lemma `measure_setOf_measure_Iic_toReal_lt_le`.
