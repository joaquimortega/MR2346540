# M09 GraphFunctions (Sections 2.4, 2.5)
Notation: `z_j(t) = t + iφ_j(t)`, `z_j' = 1 + iφ_j'`, `f = trapezoid x X h` (`0 ≤ f ≤ 1`, Lipschitz with constant `1/h`, `f(t) ≤ (t−x)/h`, `f(t) ≤ (X−t)/h` on `[x,X]`, `f(x) = f(X) = 0`). `|z_j(t) − z_j(s)| ≥ |t−s|`, `|z_j'| ≤ √5/2 ≤ 3/2`.

**exists_isHolderC1_eqOn.** `p(t) = derivWithin φ [0,b] t`, `p(0) = 0`, `|p(t)| ≤ Ht^ε`. Take `b' ≤ b` with `Hb'^ε ≤ 1/2`, `P = p ∘ clamp_{[0,b']}` (continuous, Hölder, `|P| ≤ 1/2`), `ψ(t) = ∫_0^t P`. `ψ' = P`; `ψ = φ` on `[0,b']` (same derivative on `(0,b')`, continuity, value `0` at `0`).
**isCompact_graphArc**, **differentiableOn_graphCauchy** (parametric integral, `dist(ζ, arc) > 0`), **tendsto_graphCauchy_cocompact** (`|integral| ≤ (3/2)(X−x)/dist(ζ, arc)`).

**The logarithm.** Let `ζ` be off the arc over `[x,X]`, and `Λ(ζ) = ∫_x^X z'(t)/(z(t)−ζ) dt`. If `ξ = Re ζ ∈ [x,X]` and `ζ` is above the graph (`Im ζ > φ(ξ)`), `w(t) = z(t) − ζ` avoids `i[0,∞)`, so `i w(t)` is in the slit plane and `Λ = Log(iw(X)) − Log(iw(x))`; below the graph, use `−i`. If `ξ ∉ [x,X]` both formulas
are valid (`Re w` has constant sign). So `|Im Λ| ≤ 2π` always and `Re Λ = log(|z(X)−ζ|/|z(x)−ζ|)`.
State this formula as a private lemma; it is used three times.
**IsHolderC1.mono**: `|φ'(s)−φ'(t)| ≤ 1` for all `s,t`.
**tendsto_graphCauchy_left** (`A = z(x)`, `f(x) = 0`). Let `ξ' = clamp_{[x,X]}(Re ζ)`. `∫ f z'/(z−ζ) = ∫ (f(t) − f(ξ')) z'/(z−ζ) dt + f(ξ')Λ(ζ)`. First integral: `|f(t)−f(ξ')| ≤ |t−ξ'|/h ≤ |z(t)−ζ|/h`, so the integrand is bounded by `3/(2h)` and dominated convergence applies as `ζ → A`
(pointwise for `t ≠ x`). Second: `f(ξ') ≤ |ζ−A|/h`, `|Λ| ≤ |log|z(x)−ζ|| + C`, and `s|log s| → 0`.
**le_norm_graphCauchy_left** (the paper's I, II, III). `I`: `[x, x+h]`, `|integrand| ≤ ((t−x)/h)(3/2)/(t−x)`, so `|I| ≤ 3/(4π) < 1`. `III`: `[X−h, X]`, `X − t ≤ t − x`: the same. `II`: `(1/2π)|Log ratio| ≥ (1/2π) log(|z(X−h)−A|/|z(x+h)−A|) ≥ (1/2π)log((X−h−x)/((3/2)h)) ≥ (1/2π) log((X−x−2h)/(2h))`;
the integral of `z'/(z−A)` over `[x+h, X−h]` is a difference of `Log(z(t)−A)`, `Re(z(t)−A) > 0`.

**pairKernel_eq** ((22)–(23)). Multiply by `(z₁(t)−z₀)(z₂(t)−z₀)`, `z₀ = z₁(t₀)`; with `τ = t − t₀`: `z₁(t)−z₀ = τ + i(φ₁(t)−φ₁(t₀))`, `z₂(t)−z₀ = τ + i(φ₂(t)−φ₁(t₀))`; the numerator is `z₁'(z₂−z₀) − z₂'(z₁−z₀)`. Expand and use `φ_j(t) = φ_j(t₀) + φ_j'(t)τ + R(φ_j)(t)`. The denominators do not vanish as `Re = τ ≠ 0`. `div_sub_div`, `← add_div`, `congr 1`,
`simp only [taylorRest, hd, graphPt, graphDeriv]` (`hd`: derivative of the difference), `push_cast`, then
`linear_combination (((deriv φ₁ t : ℝ) : ℂ) * (φ₂ t - φ₂ t₀) - ((deriv φ₂ t : ℝ) : ℂ) * (φ₁ t - φ₁ t₀)) * I_sq`.
**exists_norm_truncated_pairKernel_le.** `Δ = φ₂ − φ₁`, `D = |Δ(t₀)| ∈ (0, h]`. All integrals are over `{δ < |t−t₀|}`; the bounds do not depend on `δ`. `C = 6HL^ε/ε + 4 + 24 + (2 log(3/2) + 2π + 1)` is chosen before the functions; `0 ≤ H` (from `holder` at `0, 1`) and `0 < L` are derived inside the proof.
* `K₁`: `|R(φ_j)(t)| ≤ H|t−t₀|^{1+ε}` (mean value), so the numerator is `≤ 3H|t−t₀|^{1+ε}`, the denominator `≥ |t−t₀|²`: `|∫ f K₁| ≤ 3H∫_{x}^{X}|t−t₀|^{ε−1}dt ≤ 6HL^ε/ε` ((24)).
* `K₂` for `|t−t₀| > D`: `≤ 2D∫_{|t−t₀|>D}(t−t₀)⁻² = 4` ((26)).
* `K₂` for `t ∈ a = [x,X] ∩ [t₀−D, t₀+D]`: `F(t) = f(t)/(z₂(t)−z₀)`, `|z₂(t)−z₀| ≥ |φ₂(t)−φ₁(t₀)| ≥ D − |t−t₀|/2 ≥ D/2`. `F(t) = (F(t)−F(t₀)) + F(t₀)`.
  I: `F` is Lipschitz on `a` with constant `(1/h)(2/D) + (3/2)(4/D²)`, so `|I| ≤ D·(3/2)·2D·(2/(hD) + 6/D²) ≤ 24` (`D ≤ h`) ((28), (29); in (29) `z₂(t)−z₁(t)` must be `z₂(t)−z₁(t₀)`).
  II: `D|F(t₀)| ≤ 1`, more exactly `= f(t₀)`, since `|z₂(t₀)−z₀| = D`. So `|II| ≤ f(t₀)|∫_{a, |t−t₀|>δ} z₁'/(z₁−z₀)|`. The integral is (right part) `Log(z₁(β)−z₀) − Log(z₁(t₀+δ)−z₀)` plus (left part) `Log(z₀−z₁(t₀−δ)) − Log(z₀−z₁(α))`, `a = [α, β]`; the imaginary parts are bounded by `2π`; a part is absent if `δ` is
  larger than its length. Real part: with `λ(s) = log(|z₁(t₀+s) − z₀|/|s|) ∈ [0, log(3/2)]`, it is `log((β−t₀)/δ) − log((t₀−α)/δ) + O(1)`.
  Case 1, `α = t₀−D`, `β = t₀+D`: `O(1)`. Case 2, `α = x > t₀−D` (then `β = t₀+D`, because `X − x > 2h ≥ 2D`): `f(t₀) ≤ (t₀−x)/h ≤ (t₀−x)/D`, and `y|log y| ≤ 1` for `y = (t₀−x)/D ∈ [0,1]` ((31)); if `δ > t₀ − x` the left part is absent and the right one is `≤ log(D/δ) + O(1) ≤ log(D/(t₀−x)) + O(1)`: the same
  bound; if `t₀ = x`, `f(t₀) = 0`. The case `β = X` is symmetric.
**limsup_norm_graphCauchy_le** (Sokhotski–Plemelj). Let `z₀ = z(t₀)`, `ζ → z₀` off the arc.
 `t₀ ∈ (x,X)`: `∫fz'/(z−ζ) = ∫(f(t)−f(ξ))z'/(z−ζ) + f(ξ)Λ(ζ)`, `ξ = Re ζ`. As before the first tends to `∫(f(t)−f(t₀))z'/(z−z₀)`. `Λ(ζ) → Log(iw₀(X)) − Log(iw₀(x))` from above (`−i` from below), `w₀(t) = z(t)−z₀`. The principal value `PV = lim_{δ→0}∫_{|t−t₀|>δ}z'/(z−z₀) = Log(w₀(X)) − Log(−w₀(x))`, because `w₀(t₀+δ)/δ` and
 `−w₀(t₀−δ)/δ` have the same limit `z'(t₀)`. For `Re w > 0`: `Log(±iw) = Log w ± iπ/2`; for `Re w < 0`, `Log(±iw) = Log(−w) ∓ iπ/2`. So `Λ(ζ) → PV ± iπ`. Hence every cluster value of `2πi·graphCauchy(ζ) + w(ζ)` is `J ± iπf(t₀)`, with `J = lim_δ(truncated integral) + w(z₀)`, `|J| ≤ C`. The estimate `≤ C + π + η` holds near `z₀` separately on
 the points above and below the graph. `t₀ = x` or `X`: `f(t₀) = 0`, the limit is the value at `z₀` as in `tendsto_graphCauchy_left` (at `X` by symmetry, a private lemma for both ends), and the truncated integrals tend to it.
**norm_le_of_forall_eventually_le.** Let `m = sup_{Kᶜ}|F|`, suppose `m > C`. `F` is bounded near `K` (compactness), near `∞` and on compact subsets of `Kᶜ`, so `m < ∞`. Take `ζ_n` with `|F(ζ_n)| → m`; `ζ_n` is bounded and stays away from `K`, so a subsequence tends to `ζ* ∈ Kᶜ` with `|F(ζ*)| = m`. By the maximum principle `|F| = m` on the
component `V` of `ζ*` in `Kᶜ` (`Complex.norm_eqOn_of_isPreconnected_of_isMaxOn`). `V` is open. If `V` is unbounded, `|F| → 0` at `∞`, contradiction with `m > 0`. If it is bounded it has a boundary point, in `K` (`TauCeti.frontier_connectedComponentIn_subset_compl`), near which `|F| ≤ (C+m)/2 < m`. (`K = ∅`: `V = ℂ`.)
**exists_norm_graphCauchy_sub_le.** `F = 2πi(graphCauchy φ₁ − graphCauchy φ₂)`, `K = arc₁ ∪ arc₂`, disjoint arcs. At `z₀ = z₁(t₀)`: `limsup_norm_graphCauchy_le` for `φ₁` with `w = −2πi graphCauchy φ₂`, continuous at `z₀`; the truncated integral plus `w(z₀)` is the limit of `∫_{|t−t₀|>δ} f·pairKernel`, so it is at most `C₀ + η`
eventually. At `z₀ = z₂(t₀)` exchange `φ₁`, `φ₂` (the previous lemma is symmetric). The maximum principle with `max C₀ 0`: `|F| ≤ max C₀ 0 + π`. A point near `z₀` off `K` is off the arc of `φ₁`, and `𝓝[Kᶜ] ≤ 𝓝[arcᶜ]`.

## Implementation notes
* The module is split: `GraphFunctions/Basic.lean` (definitions, elementary lemmas, the logarithm, the limit at an end point), `GraphFunctions/Kernels.lean` (lower estimate, (22)–(31)), `GraphFunctions.lean` (Sokhotski–Plemelj, maximum principle, upper estimate). The private lemmas are shared by `import all`.
* The end point limit is one lemma for `t₀ = x` and `t₀ = X`; the logarithm lemma is stated for `log (σ (z − ζ))` with any constant `σ`, and is used with `σ = ±i` and `σ = ±1`.
* Part I of `K₂`: `|z₂(t₀) − z₀| = D` exactly, so the Lipschitz constant is `2/(hD) + 3/D²` and `|I| ≤ 15`; the constant `24` is kept. Part II: `iΔ(t₀) F(t₀) = f(t₀)`.
* Maximum principle: the set `E = {ζ ∈ Kᶜ : |F(ζ₁)| ≤ |F(ζ)|}` is compact, so `|F|` attains its maximum over `Kᶜ` on it; the component of the maximum point lies in `E`, hence is closed and open in `ℂ` and bounded, a contradiction. This is the argument above without the limit of a sequence and without `TauCeti`.
* Shared private facts on the truncated set `{δ < |t − t₀|}` are in `Kernels.lean` (`ne_of_le_abs_sub`, `truncated_eq_union`, `continuousOn_graphDeriv_div`); the projection on `[x, X]` is `abs_clamp_sub_clamp_le` in `Basic.lean`.
