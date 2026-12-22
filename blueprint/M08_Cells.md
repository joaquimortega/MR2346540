# M08 Cells, NoSplitting (Sections 2.1–2.3)
## Cells
**Length and Hausdorff measure** (library). A preconnected set containing `p`, `q` has `edist p q ≤ μH[1]` (Mathlib, `IsPreconnected.edist_le_hausdorffMeasure`). A continuous curve on `[a, b]` injective on `(a, b)` has variation equal to the `μH[1]` of its trace (Tau Ceti,
`ContinuousOn.eVariationOn_eq_hausdorffMeasure_image`, `TauCeti.Topology.EMetricSpace.CurveLength`).
**exists_conformal_map.** Tau Ceti `exists_homeomorph_closedBall_closure_of_isJordanCurve_frontier` (`TauCeti.Analysis.Complex.Conformal.Jordan.Approach`; `TauCeti.isJordanCurve_iff`): `Φ` continuous on the closed disc, holomorphic and bijective `𝔻 → g`, and the restriction to the closed disc is a homeomorphism
onto `closure g`; so the unit circle goes bijectively onto `closure g \ g = frontier g`. Let `ℓ = l(∂g)`.
(i) For `0 = θ_0 < … < θ_n = 2π` and `|z| = 1`: `S(z) = ∑_j |Φ(ze^{iθ_j}) − Φ(ze^{iθ_{j−1}})| ≤ ℓ`, by the length lemma for `γ(θ) = Φ(ze^{iθ})`. (ii) The same for `|z| < 1`: choose `|c_j| = 1` with `c_j(Φ(ze^{iθ_j}) − Φ(ze^{iθ_{j−1}})) ≥ 0`; `G(w) = ∑ c_j(Φ(we^{iθ_j}) − Φ(we^{iθ_{j−1}}))` is
holomorphic in `𝔻`, continuous on the closure, `|G| ≤ ℓ` on the circle, so `S(z) = G(z) ≤ ℓ` (`Complex.norm_le_of_forall_mem_frontier_norm_le`). (iii) `β(θ) = Φ(re^{iθ})`, `C¹`, `2π`-periodic. With `h = 2π/n`, `∫_0^{2π} |β(θ+h)−β(θ)|/h dθ = h⁻¹∫_0^h ∑_{j<n}|β(θ+(j+1)h) − β(θ+jh)|dθ ≤ ℓ`; as `n → ∞` the
integrand tends to `|β'(θ)|` uniformly (bounded by `sup|β'|`): dominated convergence. `|β'(θ)| = r|Φ'(re^{iθ})|`.
**Cauchy formulas on `Φ(|z| = r)`** (private lemmas). For `w ∈ Φ(ball 0 r)`, `w = Φ(z_w)`, and `h` holomorphic in `g`: `(1/2πi)∮_{|z|=r} h(Φ(z))Φ'(z)/(Φ(z)−w) dz = h(w)`: the quotient `(z − z_w)Φ'(z)/(Φ(z) − w)` extends holomorphically with value `1` at `z_w` (`Φ' ≠ 0`: `TauCeti.deriv_ne_zero_of_injOn`, `TauCeti.Analysis.Complex.Conformal.LocalDegree`; `Φ` injective; `dslope`), Cauchy's formula in the disc.
**length_pos**: the diameter bound for the frontier, or `1 = |(1/2πi)∮Φ'/(Φ−A)| ≤ ℓ/(2πdist)`. **rotundity_pos**: `infDist > 0` (`∂g` closed nonempty, `A ∈ g` open), `length > 0`: `1 = |(1/2πi)∮Φ'/(Φ−A)|`. **rotundity_le_one** (the paper's formula `1 = (2πi)⁻¹∮dz/(z−A)`): `1 ≤ ℓ/(2π dist(A, Φ(|z|=r)))`, and `dist(A, Φ(|z|=r)) → dist(A, ∂g)` as `r → 1` by uniform continuity.
**rotundity_eq_one_iff.** ⇐ `frontier = sphere A r`, `infDist = r`, `μH[1](sphere) ≤ 2πr` (Lipschitz image of `[0,2π]`) gives `ρ ≥ 1`, and `rotundity_le_one` the other inequality.
⇒ Let `d = infDist A ∂g`, `ℓ = 2πd`, and suppose `|q₀ − A| > d` for some `q₀ = Φ(e^{iα}) ∈ ∂g`. There are `d'' > d` and an arc `I ∋ α` with `|Φ(re^{iθ}) − A| ≥ d''` for `θ ∈ I`, `r` near `1`, and `∫_I r|Φ'| ≥ |Φ(re^{iθ_1}) − Φ(re^{iθ_2})| ≥ λ > 0` (`Φ` is injective on the circle). So with `d_r = dist(A, Φ(|z|=r)) → d`:
`2π ≤ ∫ r|Φ'|/|Φ−A| ≤ ℓ/d_r − λ(1/d_r − 1/d'') → 2π − λ(1/d − 1/d'') < 2π`. Contradiction. So `∂g ⊆ sphere A d`; `ball A d ⊆ g` (connected, contains `A`, misses `∂g`), and `g ⊆ ball A d`, because `g` is open, bounded, with frontier in the sphere.
**lemma1.** Let `m = sup_{g\K}|φ−h|`; if `m = ∞` there is nothing to prove. Let `p ∈ g \ K`, `r < 1` with `K ∪ {p} ⊆ Φ(ball 0 r)`. *Claim* `∮_{|z|=r} φ(Φ(z))Φ'(z)/(Φ(z)−p) dz = 0` (the paper: `∮_{∂g} φ(q)/(q−p) dq = 0`, because `φ(q)/(q−p) = O(|q|⁻²)` is analytic outside). Proof: let `κ` be smooth, compact support in
`Φ(ball 0 r)`, `κ = 1` near `K`; `(1−κ)φ` is smooth on `ℂ`, tends to `0` at `∞`, and `∂̄((1−κ)φ) = −φ∂̄κ =: ρ`, smooth with compact support; so `(1−κ)φ − C[ρ]` is entire and tends to `0`: `φ = C[ρ]` off `supp κ` (Liouville; `C[ρ] → 0` at `∞`: `HasCompactSupport.tendsto_cauchyTransform_cobounded`, `TauCeti.Analysis.Complex.Pompeiu.Basic`, with `Metric.cobounded_eq_cocompact`). Then Fubini and, for `w ∈ supp κ`, `w ≠ p`:
`∮Φ'/((Φ−w)(Φ−p)) dz = (w−p)⁻¹∮[Φ'/(Φ−w) − Φ'/(Φ−p)] = 0`. Hence `h(p) = (1/2πi)∮(h−φ)(Φ)Φ'/(Φ−p)`, and `|φ(p)| ≤ m + |h(p)| ≤ m(1 + ℓ/(2π dist(p, Φ(|z|=r))))`. Let `r → 1`, then `p → A`: `limsup_A|φ| ≤ m(1 + 1/ρ(g)) ≤ 2m/ρ(g)`.
(If `𝓝[Kᶜ] A = ⊥` the limsup is `0`.)

## NoSplitting
**SplitsBoundedly.exists_norm_le.** For `G` open let `H(G)` be the submodule of `G →ᵇ ℂ` of the functions `F` such that the extension by `0` is `DifferentiableOn` on `G`; it is closed (uniform limits, `TendstoLocallyUniformlyOn.differentiableOn`), so complete. The map `H(G₁) × H(G₂) → H(G₁ ∩ G₂)`, sum of restrictions, is linear, continuous and
surjective by hypothesis. `ContinuousLinearMap.exists_preimage_norm_le`. (`f` with `|f| ≤ M` on `G₁∩G₂`: `‖f‖ ≤ M`.) `N = C` or `C + 1`.
**lemma2** (the paper's proof). Suppose bs-pair, `N` from the open mapping theorem for `G_j = O \ S_j`. Given `M` take the quintuple; `f = φ₁ + φ₂` on `O \ S`, `|f| ≤ C`. Split `f = f₁ + f₂`, `|f_j| ≤ NC`. `h = φ₁ − f₁` on `O \ S₁`, `h = f₂ − φ₂` on `O \ S₂`; they agree on `O \ S`, and `(O\S₁) ∪ (O\S₂) = O` as `S₁ ∩ S₂ = ∅`: `h` is
analytic in `O`. On `g \ K₁`: if `z ∉ S₁`, `φ₁ − h = f₁`, `≤ NC`; if `z ∈ S₁ \ K₁` then `z ∉ S₂`, `φ₁ − h = φ₁ + φ₂ − f₂`, `≤ C + NC`. (This replaces "nowhere dense".) Lemma 1: `(1/2C)·M < (N+1)C`; false for `M = 2C²(N+1)`.
**scheme_2_3_2.** `C` = maximum of the bound in (c) and `1/c`, and `> 0`; for `M` choose `x` with `limsup > ofReal M` (`lt_iSup_iff`). Lemma 2.

## Implementation notes
* The equality of length and variation of a simple curve, first proved here, is in Tau Ceti; the
  quality pass replaced the project proof by the library theorem.
* `exists_conformal_map` (ii): the coefficients are `c_j = |Δ_j(z)|/Δ_j(z)` (`|c_j| ≤ 1`). (iii): partitions with equidistant points suffice.
* `rotundity_eq_one_iff`, `g ⊆ ball A d`: a point of `g` outside the open disc gives the ray `{A + t(x−A) : t ≥ 1}`, which misses `∂g`, so it lies in `g`, which is bounded.
* `lemma1`: the hypothesis `A ∈ K` of the paper is not needed (the estimate at `p` holds for all `p ∈ g \ K`, and `A ∈ g`); it was removed after the review.
