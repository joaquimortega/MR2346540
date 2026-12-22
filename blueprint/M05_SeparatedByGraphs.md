# M05 Corridor, SeparatedByGraphs (Sections 1.3, 1.4; Theorems 3, 4)
## Corridor
**pseudoHyperbolic_corridor**: numerator `μη`, denominator `(2+μ)η`.
**corridorCutoff_mem_Icc**: three cases; in the middle one `η ≥ g`; if `g(ξ) = 0` the quotient is `x/0 = 0`.
**locallyLipschitzOn_corridorCutoff.** Near `z₀ = ξ₀ + iη₀`, `η₀ > 0`. If `g(ξ₀) = 0`: by continuity `(1+μ)g(ξ) < η` near `z₀`, so `χ₀ = 1` there. If `g(ξ₀) > 0`: in a ball `g ≥ g(ξ₀)/2 > 0` and there `χ₀ = max 0 (min 1 ((η−g)/(μg)))`; `1/g` is Lipschitz where `g ≥ c > 0`,
products of bounded Lipschitz functions are Lipschitz, `max`, `min` keep it.
**fderiv_corridorCutoff_eq_zero**: `χ₀` is constant (`0` or `1`) near `z` (`corridorCutoff_eventuallyEq_zero`, `corridorCutoff_eventuallyEq_one`).
**exists_norm_fderiv_corridorCutoff_le.** By the previous lemma only `g ≤ η ≤ (1+μ)g` matters. In the ball `B(z, r)`, `r` small, `g ≥ g(ξ)/2`, `η' ≤ 2(1+μ)g(ξ)` and `χ₀` is a clamp of `(1/μ)(η/g − 1)`; `|η/g − η'/g'| ≤ |η−η'|/g + η'|g−g'|/(gg') ≤ (2/g(ξ))(1 + 4(1+μ)L)|z'−z''|` or similar. So
`χ₀` is `K/g(ξ)`-Lipschitz near `z` and `norm_fderiv_le_of_lipschitzOn`. (Paper: `|∇χ₀| ≤ (1/μg)(η|g'|/g + 1)`.)
**exists_norm_fderiv_corridorCutoff_mul_im_le**: in the corridor `η ≤ (1+μ)g`, so `C = K(1+μ)`.
**isCarlesonHalfPlane_corridorCutoff** (paper): `∫_B |∇χ₀| ≤ ∫_a^b ∫_{g(ξ)}^{(1+μ)g(ξ)} C/η dη dξ = C log(1+μ)(b−a)`, with `C` from the previous lemma; where `g(ξ) = 0` the inner integral is `0`. Fubini in `ℂ ≃ ℝ × ℝ` (`Complex.volume_preserving_equiv_real_prod`, `measurableEquivRealProd`).

## SeparatedByGraphs
**theorem3.** Truncate: `χ' = max 0 (min 1 χ)`; it satisfies (3), it is bounded and locally Lipschitz, and `|∇χ'| ≤ |∇χ|` at every point of continuity of `χ` (local extremum where `χ ≤ 0` or `χ ≥ 1`). (The paper does not say that `χ` is bounded, which 1.1 needs.)
Let `f ∈ H^∞(O \ S)`, `f̃` its extension by `0`, `ρ = f̃ dbar(cplx χ')`; `|ρ| ≤ ‖f‖|∇χ|/2` a.e. (`two_mul_norm_dbar_cplx`). `ρ ∈ L¹(ℂ⁺)`: `χ' = 0` for `|z| > R` in `ℂ⁺`, so `∇χ' = 0` there, and a Carleson measure is finite on bounded sets. (a), (b) hold for `ρ`. `theorem2` gives a bounded solution in `ℂ⁺`, so in `O`
(`IsWeakDbarSol.mono`); `isBSPair_of_exists_bounded_solution`. In its hypothesis the right side is `f · dbar(cplx χ')` with the given `f`; it agrees with `ρ` on `O` because `dbar(cplx χ') = 0` near `S`.
**theorem4.** `χ₀ = corridorCutoff g μ`, `χ₁` smooth, real, `0 ≤ χ₁ ≤ 1`, compact support, `χ₁ = 1` on `|z| < R`, `S₁ ∪ S₂ ⊆ ball 0 R`. `χ = χ₀χ₁`. Take `U₁ = {η < g(ξ)}`, `U₂ = {η > (1+μ)g(ξ)} ∩ ball 0 R` (the paper writes `U₂` without the ball: there `χ` need not be `1`). `|∇χ| ≤ |∇χ₀| + ‖∇χ₁‖_∞ 1_{supp χ₁}` a.e. (Rademacher: `LocallyLipschitzOn.ae_differentiableAt_of_mem`, `TauCeti.Analysis.Calculus.Rademacher`):
the second term is a bounded density with bounded support (`isCarlesonHalfPlane_withDensity_of_le`), and `Im z` is bounded on `supp χ₁`. `theorem3`.
**isBSPair_of_graphs**: `g = ((φ₁+φ₂)/2) ∘ clamp_{[0,b]}`, Lipschitz, `≥ 0`, `0` for `ξ ≤ 0`; `μ = l'/4`, `l' = min l 1`. Below: `η ≤ φ₁ < g`. Above, `0 < ξ ≤ b`: `(1+μ)(φ₁+φ₂) < 2φ₂ ⟺ μ(2φ₁ + (φ₂−φ₁)) < φ₂−φ₁`, true since `2φ₁ ≤ (2/l')(φ₂−φ₁)`; `ξ ≤ 0`: `g = 0 < η`. `theorem4`.
**example1**: `g(ξ) = k max(ξ,0)`, Lipschitz. `S₂`: if `Re z ≤ 0`, `(1+μ)g = 0 < Im z`. **example2**: `infDist · Gᶜ` is 1-Lipschitz and `≥ 0` (for `G = ℝ` it is `0`, and then `S₁ = ∅`). **example3**: `S₁ ∪ S₂ ⊆ ball 0 R`; replace `g` by
`g ∘ clamp_{[−R,R]}`, Lipschitz because `g'` is bounded on `[−R, R]`; on `S_j` nothing changes.

## Implementation notes
* The values of `χ₀` outside the corridor are public lemmas of `Corridor` (`corridorCutoff_eq_zero`, `corridorCutoff_eq_one`,
  `corridorCutoff_eventuallyEq_zero`, `corridorCutoff_eventuallyEq_one`), used also in Section 1.7.
* Fubini over `ℂ` is `lintegral_complex_eq_lintegral_lintegral` (`Corridor`).
* The conditions (a), (b) for `χ₀χ₁` in Theorem 4 are one private lemma, `isCarlesonHalfPlane_and_bound_corridorCutoff_mul`.
