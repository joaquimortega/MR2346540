# M07 SectorSolution, Transversal (Section 1.6; [HN01])
`s` is the reflected point (`s(z) = z̄` in the paper), `|s(z)| = |z|`.
**The identity.** `1/(ζ−z) − (s/z)/(ζ−s) = ζ(z − s)/(z(ζ−z)(ζ−s))` for `z ≠ 0`. For `s = z̄` it is `2iζ Im z/(z(ζ−z)(ζ−z̄))`, the formula before (10).
**exists_lintegral_sector_kernel_le** (the paper's I, II, III; `q = 1/2`). Write the kernel as `1/(|z||ζ−z||ζ−z*|)` with `|ζ − z*|` replaced by its lower bound `|ζ|+|z|`.
* I, `|z−ζ| < |ζ|/2`: `|z| ≥ |ζ|/2`, so `I ≤ (2/|ζ|)(1/|ζ|)∫_{|z−ζ|<|ζ|/2} dA/|ζ−z| = 2π/|ζ|` ((11)).
* II, `|z−ζ| ≥ |ζ|/2`, `|z| ≥ |ζ|/2`: `|ζ|+|z| ≥ |z−ζ|`, Hölder with `p = 3`, `q = 3/2` ((12)): `II ≤ (∫_{|z|≥|ζ|/2}|z|⁻³)^{1/3} (∫_{|z−ζ|≥|ζ|/2}|z−ζ|⁻³)^{2/3} = 4π/|ζ|` (`ENNReal.lintegral_mul_le_Lp_mul_Lq`; `∫_{|z| ≥ r}|z|⁻³ dA = 2π/r`, toolkit `lintegral_comp_norm_sub`).
* III, `|z| < |ζ|/2`: `|z−ζ| ≥ |ζ|/2`: `III ≤ (2/|ζ|²)∫_{|z|<|ζ|/2} dA/|z| = 2π/|ζ|` ((13)).
**isWeakDbarSol_sectorSolution.** `C[ρ]` solves the equation (toolkit). `sectorCorrection` is holomorphic in `O`: near `ζ₀ ∈ O`, `ζ₀ ≠ 0`, `|ζ − s(z)| ≥ c|ζ₀|/2` a.e. where `ρ ≠ 0`, `|s(z)/z| ≤ 1`, `ρ ∈ L¹`: holomorphic parametric integral. The a.e. set of `h` depends on `ζ`: take a countable dense set of `ζ`'s in
`O` and use that the inequality is closed in `ζ`.
**exists_norm_sectorSolution_le.** By the identity, `|u(ζ)| ≤ (1/π)∫ |ζ||z−s||ρ|/(|z||ζ−z||ζ−s|) ≤ (2C|ζ|/(πc))∫ dA/(|z||ζ−z|(|ζ|+|z|)) ≤ 2CK/(πc)` ((10)). Both integrals converge for a.e. `ζ`, but the bound is for every `ζ`: if `z ↦ ρ(z)/(ζ−z)` is not integrable its Bochner integral is `0`; it is integrable since
`|ρ(z)| ≤ C/|z| ≤ 2C/|ζ|` near `ζ ≠ 0` and `ρ ∈ L¹`.
If `0 ∈ O`: `u(0) = 0`, since `(s/z)ρ/(0−s) = −ρ/z` is the integrand of `C[ρ](0)`.
**sectorSolution_spec** (Section 1.6). `ρ = f∂̄χ` on `ℂ⁺`. `|∂̄χ₀| ≤ C/Im z` in the closed corridor `T_∞ = {ξ ≥ 0, kξ ≤ η ≤ (1+μ)kξ}`, `0` off it, `|z| ≃ Im z` there. Write `ρ = ρ₁ + ρ₂` a.e. in `ℂ⁺`, `ρ₁ = f χ₁ ∂̄χ₀`, `ρ₂ = f χ₀ ∂̄χ₁`, extended by `0` (as in M06). `ρ₁` is supported in the sector `T_∞`, `|ρ₁| ≤ C/|z|`, bounded support; there `Im z ≥ κ|z|`, `κ = k/√(1+k²)`, and
`|ζ − z̄| ≥ c(|ζ|+|z|)` for `ζ ∈ ℂ⁺`: indeed `|ζ−z̄| ≥ Im ζ + Im z ≥ κ|z|`, and `|ζ| ≤ |ζ−z̄| + |z|`. So the general bound applies. `ρ₂` is bounded with bounded support, `C[ρ₂]` is bounded and `|sectorCorrection conj ρ₂ (ζ)| ≤ (1/π)∫|ρ₂|/|ζ−z̄|` is bounded by the same lemma
(change `z ↦ z̄`). The equation: apply `isWeakDbarSol_sectorSolution` to `ρ₁` and `ρ₂` (for `ρ₂` only `|ζ − z̄| ≥ Im ζ` is available: prove holomorphy of the correction directly, from `|ζ−z̄| ≥ Im ζ`).

## Transversal
**isBSPair_of_isTransversalAt.** Let `k = Clos S₁ ∩ Clos S₂`. It is compact and discrete, so finite: if `p, q ∈ k`, `0 < |q−p| < δ_p`, let `z ∈ S₁`, `w ∈ S₂` tend to `q`: `c|q−p| ≤ 0` (proved: `finite_of_angle` in `scratch/rv1/Red2.lean`). `k ∩ O = ∅`, since `S_j` is relatively closed and `S₁ ∩ S₂ = ∅`.
*Reduction to one point.* Choose disjoint closed discs `D_p = closedBall p r_p`, `p ∈ k`, `r_p < δ_p/8`. By `isBSPair_inter_iff` with `v = ⋃ D_p` it is enough to treat `(S₁ ∩ v, S₂ ∩ v)`. Induction on the finite set `k`: for `f ∈ H^∞(O \ ((S₁∪S₂) ∩ v))` take `κ` smooth, `κ = 1` near `D_p`, with support off the other discs;
the preseparation gives `f = T + r`, `T` with singularities in `S ∩ D_p`, `r` in `S ∩ ⋃_{q≠p}D_q`. (If `k = ∅`: `isBSPair_of_dist_pos`.)
*One point*, `p = 0` after a translation (`isBSPair_image_iff` with `φ(z) = z − p`), `S_j ⊆ closedBall 0 (δ/8)`, `c ≤ 1`. If `S₁ = ∅` it is trivial. For `w ∈ S₂`, `z ∈ S₁`: `|w| ≤ |z| + |z−w| ≤ (1+1/c)|z−w|`, so `infDist w S₁ ≥ c'|w|`, `c' = c/(1+c)`.
Let `q(z) = infDist z S₁/|z|` and `χ₀ = max 0 (min 1 (3q/c' − 1))` on `z ≠ 0`. `χ₀ = 0` where `q < c'/3`, an open set that contains `S₁`; `χ₀ = 1` where `q > 2c'/3`, an open set that contains `S₂`. `infDist · S₁` is 1-Lipschitz and `≤ |z|` (`0 ∈ Clos S₁`), so on `ball z (|z|/2)` one has `|q(a) − q(b)| ≤ 2|a−b|/|a| ≤ 4|a−b|/|z|` and `χ₀` is `12/(c'|z|)`-Lipschitz there: `χ₀` is locally Lipschitz off `0` and `|∇χ₀| ≤ 12/(c'|z|)`.
Replace `c` by `min c 1` in both conditions. After the reduction `0 ∈ Clos S₁` still holds (this gives `infDist z S₁ ≤ |z|` and `S₁ ≠ ∅`).
Let `χ₁` be smooth with support in `ball 0 (δ/2)`, `χ₁ = 1` on `ball 0 (δ/4)`, `χ = χ₀χ₁`. For `f ∈ H^∞(O\S)` let `ρ = 1_O f̃ ∂̄χ`: `|ρ| ≤ C/|z|`, support in `|z| ≤ δ/2`, integrable. Take `s(z) = |z|e`. For `ζ ∈ O`, `|z| ≤ δ/2`: if `|ζ| < δ` the cone condition gives `|ζ − |z|e| ≥ c|z|`, so `|ζ| ≤ (1+1/c)|ζ−|z|e|` and
`|ζ−|z|e| ≥ c''(|ζ|+|z|)`; if `|ζ| ≥ δ` then `|ζ−|z|e| ≥ |ζ|/2`. So `sectorSolution s ρ` is a bounded solution in `O`, and `isBSPair_of_exists_bounded_solution` applies. (The set `{χ₀χ₁ = 1}` near `S₂`: intersect with `ball 0 (δ/4)`.)
**splitsBoundedly_of_isTransversalAt.** `O = G₁ ∪ G₂`, `S₁ = O \ G₁ = G₂ \ G₁`, `S₂ = G₁ \ G₂`, relatively closed (`isRelClosed_iff`), disjoint, `S₁ ⊆ G₂` bounded; `O \ S_j = G_j`; `isBSPair_iff_splitsBoundedly`.
**polyakov_splitsBoundedly.** `G₂\G₁ = {|z|<1, x>0, y≤0}`, `G₁\G₂ = {|z|<1, y>0, x≤0}`. Their closures meet only at `0`: `x ≥ 0, y ≤ 0, x ≤ 0, y ≥ 0`. Angle: for `z = (x,y)`, `w = (u,v)`, `x>0≥y`, `v>0≥u`: `|z−w|² = (x−u)²+(y−v)² ≥ x²+y²`. Exterior cone: `e = −(1+i)/√2`; for `ζ ∈ G₁∪G₂`, `max(ξ,η) > 0`, so `|ζ − te| ≥ t/√2`.
**splitsBoundedly_discs.** `D_± = ball(±1, √2)`. `D_+\D_-` and `D_-\D_+`: a common point of the closures satisfies `|z+1| = |z−1| = √2`, so `z = ±i`. At `p = i` (the other by symmetry): `e = i`: for `ζ ∈ D_+ ∪ D_-`, `ζ = i + (a,b)`, `|ζ ∓ 1|² < 2` gives `a² + b² + 2b < 2|a|`; if `|ζ − i − it| < ct` with `c = 1/10` then `b > 0.9t`,
`|a| < t/10`, contradiction. Angle: `z = i+(a,b) ∈ D_+ \ D_-`: `a²+b²+2b < 2a` and `a²+b²+2b ≥ −2a`, so `a > 0` and `|b| ≤ 2a` near `i`; for `w ∈ D_- \ D_+` the first coordinate is `< 0`; so `|z−w| ≥ a ≥ |z−i|/3` for `δ` small.

## Implementation notes
* `integrable_of_norm_le_div_norm` (`|ρ| ≤ A/|z|` with bounded support is integrable) is used for `ρ₁` and in the transversal case.
* Parts I and III of the kernel estimate are one private lemma, `setLIntegral_le_of_le_div_norm_sub`; `isWeakDbarSol_sectorSolution_of_differentiableOn` gives the equation once the correction is holomorphic.
* One transversal point: `zero_notMem_of_cone` (`0 ∉ O`) and `exists_nhds_angleCutoff` (the neighbourhoods of `S₁`, `S₂` where `χ` is `0`, `1`).
* `sectorSolution_spec`: the constant of the sector is `κ = k/(1+k)` (from `|z| ≤ ξ + η`) instead of `k/√(1+k²)`. The correction of `ρ₂` is bounded with `‖ζ − z̄‖ = ‖z − ζ̄‖` and `TauCeti.setLIntegral_enorm_sub_inv_le`.
* `exists_norm_sectorSolution_le`: `u(0) = 0` holds for every `ρ`, so no case `0 ∈ O` is needed.
* One transversal point: `|∇χ| ≤ M/|z|` follows from a Lipschitz constant of `χ₀χ₁` on `ball z (|z|/2)`, so the product lemma of `Reduction` is not used.
* Several points: one radius `r` with `5r ≤ |p − q|`, the cutoffs are `ContDiffBump`s, and the induction starts at `k = ∅` with `S_j ∩ ∅ = ∅` (`isBSPair_of_dist_pos` is not needed). `finite_of_angle` is the proof of review rv1.
