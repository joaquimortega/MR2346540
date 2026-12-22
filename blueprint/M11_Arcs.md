# M11 Arcs (Theorem 7)
**isRelClosed_trajectory, closure_trajectory.** `γ([0,1])` is compact, equal to `S ∪ {0}`, `0 ∉ ℂ⁺`; `0 = lim γ(1/n)`.
**exists_graph.** Let `τ = unitTangent γ`, `β = γ/τ = u + iv`, `β'(0) = |γ'(0)| > 0`: `u'(0) > 0`, `v'(0) = 0`. On `[0, t₀]`, `u' ≥ u'(0)/2`: `u` is a strictly increasing `C¹` bijection onto `[0, b]`, `b = u(t₀)`. `φ = v ∘ u⁻¹`; `φ' = (v'/u')∘u⁻¹`, Hölder: `v'`, `u'` are Hölder, `u'` is bounded below, `u⁻¹` is Lipschitz. `φ(0) = φ'(0) = 0`.
For `δ`: `γ([t₀,1])` is compact and does not contain `0` (injectivity), let `δ` be its distance to `0`; a point of the trajectory in `ball 0 δ` is `γ(t)`, `t < t₀`. (`ContDiffOn` of the inverse on a closed interval: extend `β` to `C¹` on a neighbourhood as in M09, or prove `HasDerivWithinAt` by hand with `HasFDerivWithinAt.of_local_left_inverse`.)

**Germs.** Common to all parts. Take `b_j, δ_j, φ_j` from `exists_graph`. For small `b'` put `v = closedBall 0 δ' ∩ {z : Re(z/τ) ≤ b'}`, a closed neighbourhood of `0`, with `δ' < min δ_j` and `b'` so small that `t + iφ_j(t) ∈ closedBall 0 δ'` for `t ≤ b'`. Then `S_j ∩ v = {τ(t+iφ_j(t)) : 0 < t ≤ b'}` when `τ_j = τ`.
`Clos S₁ ∩ Clos S₂ = {0}` (disjoint trajectories). By `isBSPair_inter_iff` (the localization theorem that the paper uses) only `S_j ∩ v` matters.
**theorem7_I** (the paper: separate by two rays, Theorem 4, Example 1). `τ_j = e^{iθ_j}`, `θ_j ∈ [0, π]`, `θ₂ < θ₁` say (symmetry `IsBSPair.symm`). In `(θ₂, θ₁)` choose `α < β` with `[α, β] ⊂ (0,π/2)` or `⊂ (π/2, π)`. Near `0`, `S₁` lies in `{arg > β}` and `S₂` in `{arg < α}` (`arg z → θ_j` along `S_j`). First case: `g(ξ) = max(ξ,0) tan α`,
`1 + μ = tan β/tan α`: `S₂` is below, `S₁` above. Second case: `g(ξ) = max(−ξ,0)|tan β|`, `1+μ = |tan α|/|tan β|`: `S₁` is below, `S₂` above. `theorem4` in `O = ℂ⁺` for `S_j ∩ closedBall 0 δ'`. To avoid `arg` use linear inequalities: `Im(z e^{−iβ}) > 0` etc.
**theorem7_IIa** (Theorem 5). `φ₁ ≠ φ₂` on `(0,b']`, so by continuity `φ₁ < φ₂` or `φ₂ < φ₁` there; by symmetry the first. Rotate (`isBSPair_image_iff` with `z ↦ z/τ`): `O = τ⁻¹ℂ⁺` is open, `0 ∉ O`, and contains `A_k` for small `k`: `Im(τ(ξ+iη)) = ξ Im τ + η Re τ > 0` if `k < Im τ`. `theorem5`.
**theorem7_IIb.** *First part*: `s = 1`: `exists_graph` for both arcs with a common `b`, after cutting `φ_j` to `[0,b]` and taking `δ ≤ b/2`-small so that both descriptions agree in `ball 0 δ` (points of the graph over `(0,b]` in the ball are in the trajectory by the third clause). `s = −1`: `τ(t + iφ) = −t − iφ`, so replace `φ_j` by `−φ_j`.
*Second part.* `φ_j > 0` on `(0, b₁]` for small `b₁`, since the points are in `ℂ⁺`; `φ₁ ≠ φ₂` there; the sign of `φ₂ − φ₁` is constant. `s = −1`: apply the reflection `z ↦ −z̄` (`isBSPair_neg_conj_image_iff`) to the sets `S_j ∩ v`. So `s = 1`. Let `λ = liminf |φ₁−φ₂|/φ₁ ≥ 0`.
 `λ = 0`: if `φ₁ < φ₂`, `theorem6` for the graphs over `(0,b₁]` with `O = ℂ⁺`. If `φ₂ < φ₁`, `theorem6` with the roles exchanged: `(φ₁−φ₂)/φ₂ = r/(1−r)` with `r = (φ₁−φ₂)/φ₁`, so the liminf is `0` too.
 `λ > 0`: `|φ₁−φ₂| ≥ λ'φ₁` on `(0, b₂]`, `0 < λ' < 1`, real: `isBSPair_of_graphs` for the lower and the upper function (`λ'φ₁ ≥ λ'min(φ₁,φ₂)`), whose proof is the following. Let `m = min(φ₁,φ₂)`, `M = max`; `M − m ≥ λ'm`. The paper: `g = (φ₁+φ₂)/2` and a small `μ` with `(1+μ)(m+M) < 2M`: true if `μ(2m + (M−m)) < M−m`, for example `μ = λ'/4` (`2m ≤ (2/λ')(M−m)`). Extend `g` by `0` for `ξ ≤ 0` and by `g(b₂)` for `ξ ≥ b₂`: Lipschitz. The lower
 graph is in `{η < g}` (`m < g`), the upper one in `{η > (1+μ)g}`. `theorem4` for `S_j ∩ v`, then localization. (The printed proof says that `μ` depends on `lim sup Δ/φ₁`; it is `lim inf`.)
 The description of `S_j ∩ v` as graph over `(0,b₂]`: from the hypothesis in `ball 0 δ`.
`s = ±1` because `|unitTangent| = 1`. Restrictions to smaller intervals: `IsHolderFlatAtZero.mono`.

## Implementation notes
* `exists_graph`: `g(s) = β'(proj_{[0,t₀]} s)` is extended to the line and `u = Re ∫₀ g`, an increasing bijection of the line
  (`exists_graph_primitive`); then `φ = v ∘ u⁻¹` is defined everywhere and no one-sided inverse function theorem is needed.
* General lemmas of the file, also used in `JordanDomains` and `Errata`: `IsRelClosed.inter_isClosed`, `isArc_of_hasDerivAt`,
  `isHolderFlatAtZero_of_hasDerivAt`; `IsFlatAtZero.tendsto_div` (`φ(t)/t → 0`) gives the tangent estimates.
* The lower bound of `Re (γ'/τ)` on `[0, t₀]` and the choice of `δ` in `exists_graph` are private lemmas
  (`IsArc.exists_le_re_derivWithin_div`, `IsArc.exists_pos_le_norm`).
* Germs: with `T_j ⊆ S_j` compact together with `0` and containing `S_j ∩ closedBall 0 r`, `(S₁, S₂)` is a bs-pair iff `(T₁, T₂)`
  is (`isBSPair_germ_iff`): `IsBSPair.inter` with `v = (T₁ ∪ {0}) ∪ (T₂ ∪ {0})` in one direction, the localization theorem with a
  closed disc in the other. No half-plane `Re(z/τ) ≤ b'` is needed.
* Part I: the unit tangents are ordered by their real parts, and `g(ξ) = c max(±ξ, 0)`; no arguments of complex numbers.
* Part II(b), `λ > 0`: `isBSPair_of_graphs` is applied to the lower and the upper function (they do not cross), not to `min`, `max`.
* NOTEBOOK: the printed proof of II(b) says that `μ` depends on `lim sup Δ/φ₁`; it is `lim inf`.
