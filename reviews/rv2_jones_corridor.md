# Review rv2: M04 (Carleson, Jones), M05 (Corridor, SeparatedByGraphs), M06 (CorridorSolution)
Checked against the PDF (Sections 1.1-1.5, 1.7). Scratch: `scratch/rv2/num17.py`, `num17b.py` (numerics), `T.lean` (elaborates without errors).

## Verdicts
| Module | Statements | Proof | Verdict |
|---|---|---|---|
| Defs (part used) | correct | - | accept |
| M04 | all true, faithful | correct, complete | accept; minors 1-4 |
| M05 | all true, faithful | correct, one step to repair (5) | accept; minors 5-9 |
| M06 | all true; the correction of the paper is right | correct, every case rechecked | accept; minors 10-14 |

**No blockers, no majors.** Findings 1, 2, 5, 6, 7, 10 change statements, so decide on them before the statements are frozen.

## The claim about Section 1.7 (independent derivation)
The PDF (p. 76) and the TeX both print `μ/(2πi)`. On `η = t g(ξ)`: `∂_ξ χ₀ = -t g'/(μ g)`, `∂_η χ₀ = 1/(μ g)`, so `∂̄χ₀ = (i/(2μg))(1 + i t g')`, and with `dA = g dξ dt`
`(1/π)∫ f ∂̄χ₀/(ζ-z) dA = (i/(2πμ)) ∫_1^{1+μ} F_t dt = -(1/2πi) · (mean of F_t over [1, 1+μ])`.
The mean has no factor `μ`. For `f = 1`, `F_t = log ζ + O(1)` and `W = log ζ + O(1)`, so only `c = 1` cancels; with `c = μ` the rest is `((μ-1)/2πi) log ζ`. **The printed formula is wrong for `μ ≠ 1`; `1/(2πi)` is correct.**

Numerics. `g = x²`, `b = 1`; area integral by quadrature with `∂̄χ₀` from finite differences of the cutoff, so without the formula above; `V` = area integral.
`f = 1`, `μ = 3`, `ζ = i10^{-k}`:

| k | abs V | c = 1 | c = μ (printed) |
|---|---|---|---|
| 2 | 0.984 | 0.3228 | 1.484 |
| 4 | 1.675 | 0.3227 | 2.946 |
| 6 | 2.390 | 0.3227 | 4.412 |
| 7 | 2.751 | 0.3227 | 5.145 |

The growth for `c = μ` is 0.733 per decade, `= (μ-1) ln 10/(2π)`.
* `μ = 0.5`: `c = 1` stays at 0.268, `c = μ` grows. `μ = 1`: the two agree, both bounded.
* Points `x + iy` just above the corridor, high, and below it (`x = 10^{-k}`, `k ≤ 7`): `c = 1` is at most 0.74 for `f = 1`.
* `f = z^i`: `c = 1` is at most 1.13. `f = exp(-i/z)`: tested only for `k ≤ 2`, bounded.
* `f = 1`, exact logarithms on a grid of `ℂ⁺` with `|x| ≤ 10`, `10^{-16} ≤ y ≤ 10`: sup for `c = 1` is 0.75, 0.70, 0.73 for `μ = 0.1, 3, 30`; for `c = μ` it is 2.4, 5.3, 76.5, and it grows with the grid.
* The third point of `num17.py` for `f = 1, z^i` has quadrature errors for `k ≥ 4` (near-singular); `num17b.py` repeats such points with a graded mesh and replaces it.

## Proof of M06, step by step (all correct)
* `exists_abs_deriv_le`: `0 ≤ g - ps + H s^{1+ε}`, `s = (p/2H)^{1/ε}` gives `ps/2 ≤ g`. At `g(t) = 0`: `p = 0`, and `0^{ε/(1+ε)} = 0`. For `ε > 1` the profile cannot exist (vacuous).
* Case A: distance `≥ 3b/4 - b/2 = b/4` for `ξ < b/2`; the rest has bounded density. Correct.
* Case B, distance: for `|ξ-x| ≤ y/M`, `t g(ξ) ≤ (1+μ)(1+L) y/M = y/4`. Correct, also for `g(x) = 0`.
* Case B1: `∂_t(G(Z_t)Z_t') = ∂_ξ(G(Z_t) i g)` holds; the boundary term at `b` is `≤ 4M₀g(b)/b`, total `≤ 4μM₀g(b)/b`. `g ∈ C¹` is enough.
* Case B2: the numerator is `2i[g'(ξ)(ζ-ξ) + g(ξ)]`. The three groups are bounded: `∫|ξ-x|^{ε-1}`, `2g(x)/y ≤ 2/M`, `4|g'(x)| log(1+b/y)`; the last one uses `s^{ε/(1+ε)} log(1+b/(Ms))` bounded for bounded `s`.
* Case C: `ζ'` satisfies Case B with equality. Near zone `r · r⁻¹ · r⁻¹ · r`, far zone `r ∫_{cr}^∞ s⁻² ds`. Correct.
* Printed formula: `W = Log ζ - Log(ζ - Z̄₁(b))`, both arguments in `ℂ⁺`; the second term stays finite because `g(b) > 0`. Correct.

## Findings
### M04
All estimates recomputed: `2Cη` per `Q_n`; `|z-ζ̄| ≤ 5|z-ζ|`; `I₁ ≤ 5/α`; `I₂ ≤ 3πC`; `H_ζ(ζ) = 1`; `|H| ≤ 2e^{2αK}`; sign in `∫K ∂̄a = -a(ζ)`. `IsFiniteMeasure m` is needed (Lebesgue measure is a counterexample because `∞.toReal = 0`).
1. `isWeakDbarSol_jonesSolution`, `exists_norm_jonesSolution_le`: **minor**, redundant hypothesis `hσ₀`. `σ ≥ 0` a.e. on `ℂ⁺` follows from `‖ρ‖ ≤ σ` a.e. (in the second theorem, without it there is no such `ρ` and the claim is empty), and only a.e. values on `ℂ⁺` matter. Fix: delete `hσ₀` in both; in the second one split on `∀ᵐ z, 0 ≤ σ z`.
2. `isWeakDbarSol_jonesSolution`: **minor**, `hα : 0 ≤ α` is not needed, and the paper says that `α` is any real number. For `α < 0`: `Re(αE) ≤ |α| ∫(Im z+Im w)/|z-w̄|² σ ≤ |α| ‖σ‖₁/Im z`, locally bounded in `z`, which suffices on the support of the test function. Fix: delete `hα` and add this case.
3. `IsCarlesonHalfPlane.exists_lintegral_le`: **minor**, duplicate of the toolkit. `|w-z̄|² ≥ |w-Re z|² + (Im z)²` for `Im w > 0`, so `AnalysisToolkit.IsCarlesonWith.lintegral_poisson_le_two_mul` (`AnalysisToolkit.Sequences.CarlesonLine`) applied to `ν.restrict upperHalfPlaneSet` (constant `2C`, a half-disc lies in the box `(x-r, x+r) × (0, 2r)`) gives the bound. Fix: use it in the proof. The written proof is also correct.
4. Jones, measurability: **minor**. `σ` is only a.e. measurable, so `StronglyMeasurable.integral_prod_right` does not apply directly. Fix: cite `AEStronglyMeasurable.integral_prod_right'`. The Tau Ceti lemma meant is `TauCeti.hasDerivAt_integral_of_dominated_of_differentiableOn`; it needs `import TauCeti.Analysis.Complex.ParametricIntegralHolomorphy`.

### M05
5. `theorem4`, proof of `hb` of `theorem3`: **minor**, gap. `hb` is asked at every point, but the product rule for `χ₀χ₁` needs `χ₀` differentiable. Fix (preferred): in `theorem3` write
   `(hb : ∃ C : ℝ, ∀ᵐ z ∂volume.restrict upperHalfPlaneSet, ‖fderiv ℝ χ z‖ ≤ C / z.im)`; the proof uses only this, and the paper's estimate is also "for almost all ξ". Otherwise add: if `χ₁ z ≠ 0` and `χ` is differentiable at `z`, so is `χ₀ = χ/χ₁`; if `χ₁ z = 0`, then `∇χ₁ z = 0` (minimum) and `∇χ z = 0` because `χ₀` is bounded.
6. `fderiv_corridorCutoff_eq_zero`: **minor**, `hz : 0 < z.im` is not used (proved without it in `T.lean`). Fix: delete `hz`.
7. `example1`: **minor**, `0 < z.re` in `hS₁` follows from `0 < z.im < k * z.re`. Fix: `(hS₁ : ∀ z ∈ S₁, z.im < k * z.re)`.
8. `exists_norm_fderiv_corridorCutoff_le`: **minor**, the docstring says that `K` depends only on `μ` and `L`; the statement does not. Fix: reword the docstring (`theorem4` and M06 do not need the uniformity), or state `K = 2/μ * (1 + 4*(1+μ)*L)`, which is what the written proof gives.
9. `theorem3`, truncation: **minor**, simplification. `‖∇χ'‖ ≤ ‖∇χ‖` holds at every point where `χ` is continuous (at a value `≤ 0` or `≥ 1` the truncation has a local extremum); short proof in `T.lean`. No Rademacher theorem is needed for this step.

Tried without finding a counterexample: `S_j` empty, `O` empty, `R < 0`, `g = 0`, `G = ℝ` and `G` unbounded in Example 2 (`infDist` to `∅` is 0), points with `g(ξ) = 0`, `S_j` closed only in `O`.

### M06
10. `IsCorridorProfile.holder`: **minor**, narrower than needed. The Hölder condition is global with one exponent, which excludes for example `g(x) = x^{3/2} + x²` for `x > 0` (exponent `≤ 1/2` near 0, `≥ 1` at infinity), although only bounded sets matter. Fix:
    `holder : ∀ B : ℝ, ∃ H : ℝ, ∀ s ∈ Icc (-B) B, ∀ t ∈ Icc (-B) B, |deriv g s - deriv g t| ≤ H * |s - t| ^ ε`, and `exists_abs_deriv_le (B : ℝ) : ∃ C : ℝ, ∀ t ≤ B, |deriv g t| ≤ C * g t ^ (ε / (1 + ε))`. In its proof take `H ≥ sup |g'|/2` on the larger interval, so that `s ≤ 1`.
11. Product rule for `ρ`: **minor**. The text says "at points of differentiability" without a lemma, and `Reduction` (Rademacher) is not in the dependencies of M06. Fix: say that `χ₀` is `C¹` off the graphs of `g` and `(1+μ)g` over `ξ > 0`, which are null sets; or import `SeparationOfSingularities.Reduction`.
12. `corridorSolution_printed_unbounded`, proof: **minor**, "composed with a rotation" is confusing. Fix: "principal `Log`; `ζ - Z̄₁(ξ) ∈ ℂ⁺ ⊆ slitPlane`, so `-Log(ζ - Z̄₁(ξ))` is a primitive of the integrand on `[0, b]`".
13. Module docstring: **minor**. "The paper prints `c = μ`, for which the function is not bounded, unless `μ = 1`" is not true for every `f` (`f = 0`). Fix: "is in general not bounded (for example for `f = 1`)".
14. Last sentence of Section 1.7 (a linear operator `f ↦ (f₁, f₂)`): **minor**, not stated anywhere. Fix: add a corollary, or list it in README section 1 as not formalized.

## Library names
All the cited names exist (Mathlib, Tau Ceti, toolkit). `exists_norm_cauchyTransform_le` is `SepSing.exists_norm_cauchyTransform_le` of M02, not a toolkit lemma; M06 imports it.

## NOTEBOOK candidates of these sections (checked against the PDF)
* 1.7, coefficient `μ/(2πi)`: confirmed.
* Theorem 3, `χ` not assumed bounded while 1.1 needs it: confirmed. A cut-off `log(1/|z|)` satisfies (a) and (b) and is unbounded.
* Theorem 4, `∇χ = 0` on `U₁ ∪ U₂` and `χ = 1` on `U₂`: false where `χ₁` varies; harmless. Confirmed.
* Introduction: `χ` is 1 near `S₁` and 0 near `S₂`, against (3); "the splittings of 1.5 are linear", although `|ρ|` is in the exponent. Confirmed.
* New, trivial: in 1.5 the choice `α⁻¹ = sup …` needs `ρ ≠ 0`.
