# M06 CorridorSolution (Section 1.7)
The paper gives the formula and refers to [HO06] for the proof. The proof below is ours. The printed coefficient `μ/(2πi)` must be `1/(2πi)`.
Write `Z_t(ξ) = ξ + itg(ξ)`, `1 ≤ t ≤ 1+μ`; `C` denotes constants that do not depend on `ζ = x + iy ∈ ℂ⁺`; `‖f‖ ≤ M₀`.

**exists_abs_deriv_le.** `g ≥ 0` on the line; `t ∈ [−1, B]` (`g = 0` on `(−∞,0]`), `H` the Hölder constant on `[−B−2, B+2]`, enlarged so that `H ≥ sup |g'|/2` there and then `s ≤ 1` below. If `p = |g'(t)| > 0`, move from `t` a distance `s > 0` in the direction where `g` decreases: `0 ≤ g(t) − ps + H s^{1+ε}` (`H ≥ 1` the Hölder constant). With `s = (p/2H)^{1/ε}`: `ps/2 ≤ g(t)`, so `p^{1+1/ε} ≤ C g(t)`.

**Reductions.** `g` is only locally Lipschitz; `χ₁` has support in `|z| ≤ B`; there `g` may be replaced by `g ∘ clamp_{[−B−1,B+1]}`, which is Lipschitz, so the lemmas of `Corridor` apply.
`ρ = f χ₁ ∂̄χ₀ + f χ₀ ∂̄χ₁` (a.e.: `χ₀` is `C¹` off the graphs of `g` and `(1+μ)g`, or Rademacher as in M05). The second term is bounded with bounded support. In the first, `∂̄χ₀ = 0` off the closed corridor and `|∂̄χ₀| ≤ K/g(ξ)` in it; the part over `ξ ≥ b/2` is bounded with bounded support. So (`exists_norm_cauchyTransform_le`)
the Cauchy transform of `1_{ℂ⁺}ρ` is `V + O(1)`, `V = C[ρ₀]`, where `ρ₀ = f ∂̄χ₀` on `R = {0 < ξ < b, g < η < (1+μ)g}` (`χ₁ = 1` near the points of `R`).
**isWeakDbarSol_corridorSolution**: `ρ` is integrable on `ℂ⁺` (bounded support and `∫_{R}K/g = Kμb`), toolkit `isWeakDbarSol_cauchyTransform`, `.mono`, `.congr`; the contour integral is holomorphic in `ℂ⁺`, as the path lies in `Im ≤ 0`.

**The integral over the corridor.** On `Z_t`: `∂̄χ₀ = ½(∂_ξ + i∂_η)((η−g)/(μg)) = (i/(2μg))(1 + itg'(ξ))`. With `η = tg(ξ)`, `dA = g dξ dt`:
`V(ζ) = −(1/(2πiμ)) ∫_1^{1+μ} F_t(ζ) dt`, `F_t(ζ) = ∫_0^b f(Z_t(ξ)) Z_t'(ξ)/(ζ − Z_t(ξ)) dξ`, for `ζ ∉ closure R` (then everything converges absolutely). Put `W = reflectedIntegral f g b`.

**exists_norm_corridorSolution_le (c = 1).** We bound `u₀ = V + W/(2πi)`.
*Case A: `|x − b| < b/4`.* Split `V` and `W` at `ξ = b/2`. For `ξ < b/2` the kernels are `≤ 4/b`; for `ξ ≥ b/2` the density `ρ₀` is bounded, and the reflected path is at a distance `≥ min_{[b/2,b]} g > 0` of `ℂ⁺`.
Let `M = 4(1+μ)(1+L)`, `L` a Lipschitz constant of `g` on the relevant interval.
*Case B (high points): `y ≥ M g(x)`, `|x − b| ≥ b/4`.* Then `|ζ − Z_t(ξ)| ≥ c(|x−ξ| + y)` for `1 ≤ t ≤ 1+μ`: if `|ξ−x| ≤ y/M` then `tg(ξ) ≤ (1+μ)(g(x) + Ly/M) ≤ y/2`; otherwise use the real part. The same for `ζ − conj Z_1(ξ)`.
 1. `|F_t − F_1| ≤ C`. For `G(z) = f(z)/(ζ − z)`, holomorphic near the closed corridor over `(0, b]` (the closed corridor does not meet `S₁ ∪ S₂`, and `ζ` is above it): `∂_t(G(Z_t)Z_t') = ∂_ξ(G(Z_t)·ig)`, because `∂_tZ_t = ig` and `∂_t Z_t' = ig' = ∂_ξ(ig)`.
    So `F_t − F_1 = ∫_1^t [ i g(ξ) G(Z_s(ξ)) ]_{ξ=0}^{b} ds`; at `ξ → 0` the term is `O(g(ξ)/y) → 0`, at `b` it is `≤ M₀ g(b)/(b/4)`. (Prove it on `[δ, b]` and let `δ → 0`. Only `C¹` regularity of `g` is needed: integrate over `[δ,b]×[1,t]` with Cauchy's theorem in the form of the
    derivative under the integral, or approximate; `G(Z_t)Z_t'` is `C¹` in `t` and `G(Z_t)ig` is `C¹` in `ξ`.)
 2. `|F_1 − W| ≤ C`. The difference of the integrands is `f(Z_1)·[(1+ig')(ζ−Z̄_1) − (1−ig')(ζ−Z_1)]/((ζ−Z_1)(ζ−Z̄_1)) = f(Z_1)·2i[g'(ξ)(ζ−ξ) + g(ξ)]/(…)`. So it is at most `C∫_0^b [|g'(ξ)|/(|x−ξ|+y) + g(ξ)/(|x−ξ|+y)²] dξ`. Use
    `|g'(ξ)| ≤ |g'(x)| + H|ξ−x|^ε`, `g(ξ) ≤ g(x) + |g'(x)||ξ−x| + H|ξ−x|^{1+ε}`. The terms with `H` give `∫_0^b |ξ−x|^{ε−1} ≤ C`; `∫ g(x)/(|x−ξ|+y)² ≤ 2g(x)/y ≤ C`; the rest is `≤ 4|g'(x)| log(1 + b/y)`, and if `g(x) > 0` this is
    `≤ C g(x)^{ε/(1+ε)} log(1 + b/(Mg(x))) ≤ C`; if `g(x) = 0` then `g'(x) = 0`. (For `x` large, `|x| ≥ 2b`, use directly that the kernels are `≤ 2/|x|`; so `x` stays in a compact set in the other estimates.)
 So `|u₀| = |(1/2πi)(W − μ⁻¹∫_1^{1+μ}F_t dt)| ≤ C`.
*Case C (low points): `0 < y < M g(x)`, `|x − b| ≥ b/4`* (so `x > 0`; for `x ≥ 5b/4` everything is trivially bounded). Compare with `ζ' = x + iMg(x)`, a high point. `r = g(x)`, `|ζ − ζ'| ≤ Mr`.
 * `|W(ζ) − W(ζ')| ≤ C r ∫ dξ/(|x−ξ|+r)² ≤ C`: `|ζ − Z̄_1(ξ)| ≥ c(|x−ξ| + r)`, since `g(ξ) ≥ r/2` for `|ξ−x| ≤ r/(2(1+L))`.
 * `|V(ζ) − V(ζ')| ≤ C r ∫_R |ρ₀(z)|/(|ζ−z||ζ'−z|) dA`, `|ζ'−z| ≥ c(|x−ξ|+r)`. For `|ξ−x| ≤ r/(2(1+L))`: `|ρ₀| ≤ 2KM₀/r`, the points `z` lie in a disc of centre `ζ` and radius `Cr`, `∫ dA/|ζ−z| ≤ Cr`; total `C r·r⁻¹·r⁻¹·r = C`.
   For the other `ξ`: `|ζ−z| ≥ |x−ξ|`, `∫|ρ₀|dη ≤ KM₀μ`; total `≤ C r∫_{|ξ−x| ≥ cr} dξ/|x−ξ|² ≤ C`.

**corridorSolution_printed_unbounded.** `u_μ = u_1 + ((μ−1)/(2πi)) W`, `u_1` bounded. For `f = 1`, `W(ζ) = ∫ dz/(ζ−z) = log ζ − log(ζ − Z̄_1(b))` with the principal `Log`: `ζ − Z̄_1(ξ) ∈ ℂ⁺ ⊆ slitPlane`, so `−Log(ζ − Z̄_1(ξ))` is a primitive of the integrand on `[0,b]`, unbounded for `ζ = iy`, `y → 0`.

**Uniformity.** All the constants above are products of `M₀ = sup|f|` and of numbers that depend only on `g, ε, μ, b, χ₁`. For the quantifiers: if no `CorridorData` exists for `μ, b, χ₁` the claim is empty; otherwise take one to get `0 < μ`, `0 < b`, … and fix `K`.

**exists_linearMap_splitting** (last sentence of 1.7, with 1.1). `b = 1`; `S₁ ∪ S₂` and the corridor over `(0,1)` lie in `ball 0 R`; `χ₁` smooth with compact support, `0 ≤ χ₁ ≤ 1`, `χ₁ = 1` on `ball 0 R`; `χ = χ₀χ₁`. For `f ∈ H^∞(ℂ⁺\S)` let `f̃ = f` on `ℂ⁺\S` and `0` elsewhere, `u = corridorSolution 1 f̃ (f̃ ∂̄χ) g 1`,
`T₁f = 1_{ℂ⁺}(f̃(1−χ) + u)`, `T₂f = 1_{ℂ⁺}(f̃χ − u)`. Linear: for `ζ ∈ ℂ⁺` both integrands are integrable (`ρ` is bounded near `ζ` and integrable; the path lies in `Im ≤ 0`). Bounds: the uniform theorem, `K+1`.
`u` is continuous in `ℂ⁺`: near `ζ₀` split `ρ = ρ1_{ball ζ₀ r} + rest`; the first has compact support and is bounded (`|∂̄χ₀| ≤ C/η`): `continuous_cauchyTransform_of_norm_le`; the second is holomorphic in the ball. So `T₁f`, `T₂f` are continuous weak solutions of `∂̄ = 0` in `ℂ⁺\S₁`, `ℂ⁺\S₂` (as in M03: `χ = 0` near `S₁`,
`χ = 1` near `S₂`; there is a set `U₁`, `U₂` as in `theorem4`), hence holomorphic (toolkit `IsWeakDbarSol.differentiableOn`).

## Implementation notes
Files: `CorridorSolution.lean` (public theorems, splitting) and `CorridorSolution/{Defs,Density,Slices,Estimates}.lean`.
Small technical changes to the argument above:
* **Reductions.** `ρ₀` is written with the explicit formula of `∂̄χ₀`; its bound `K/g` is read off this formula, so no lemma of
  `Corridor` and no clamping of `g` is needed for the estimates. The error `1_{ℂ⁺}ρ − ρ₀` is bounded a.e. (off the two graphs and
  the line `re z = b`). The clamped profile is only used for the local Lipschitz property of `χ₀` in the splitting.
* **Cases.** Case A is used for all `x ∉ (−b/4, 3b/4)`, which includes the points far from `[0, b]`; Cases B and C are needed
  only for `x ∈ [−b/4, 3b/4]`.
* **B1.** `∫_δ^b (H_t − H_1) = ∫_1^t (K_s(b) − K_s(δ)) ds` by the fundamental theorem of calculus and Fubini, then `δ → 0`.
* **Splitting.** `T₁f = F + u` and `T₂f = F' − u` are treated by one lemma: `F = f̃(p + qχ)` is locally Lipschitz where
  `p + qχ` vanishes near the points of the singular set, and `F − qu` is a continuous weak solution of `∂̄ = 0`.
  It uses `corridorCutoff_mem_Icc` and `locallyLipschitzOn_corridorCutoff` (M05).
* **Shared facts.** `IsCorridorProfile.nonneg`, `IsCorridorProfile.hasDerivAt` are in `Defs`; the bound `‖z‖ ≤ b + (1+μ)Lb` on the
  corridor is `norm_le_of_mem_corridorSet` (`Density`), used in Case A and for the cutoff of the splitting.
* **`exists_abs_deriv_le`** uses the private inequality `abs_deriv_mul_le_two_mul`: `|g'(t)| s ≤ 2 g(t)` if `g ≥ 0` and `g'`
  moves by at most `|g'(t)|/2` within `s` of `t`.

