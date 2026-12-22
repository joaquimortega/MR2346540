# M10 TangentGraphs (Theorems 5, 6; Sections 2.5.2–2.6)
**exists_cell_of_convex** (private, used by both). A bounded open convex set with a point `A`, boundary length `≤ ℓ` and at distance `≥ d` from `A` is a cell of rotundity `≥ 2πd/ℓ`.
**exists_sector_cell.** `g = A_k ∩ {Re < 3x}` is the open triangle with vertices `0`, `3x(1 ± ik)`: open, convex, bounded, so a Jordan domain (`TauCeti.isJordanCurve_frontier_of_convex`, `TauCeti.isJordanCurve_iff`). Its frontier is contained in three segments of total length `ℓ = 3x(2k + 2√(1+k²))` (`hausdorffMeasure_segment`), so
`μH[1] ≤ ℓ`. `dist(A, ∂g) ≥ c_kx`: distance to `Re = 3x` is `2x`; to the lines `Im = ±k Re`: `|kx ∓ Im A|/√(1+k²) ≥ kx/(2√(1+k²))`. So `ρ ≥ c`. (By scaling one can take `x = 1`.)
**exists_square_cell.** Length `≤ 8r`, distance `r`: `ρ ≥ π/4`.
**isRelClosed_graph.** `O \ graph` is open: the compact set `graphPt φ '' [0,b]` is the graph plus the point `0 ∉ O`.

**theorem5.** `ψ_j`, `b'` from `exists_isHolderC1_eqOn` for `φ_j` (a common `b'`, `ε`, `H`: `IsHolderC1.mono`). `E = (0, x₀)`, `x₀` small. For `x ∈ E` (2.5.2): `ε(x) = sup{(|φ₁(t)| + |φ₂(t)|)/t : 0 < t ≤ 2x}`, `→ 0` because `φ_j(0) = φ_j'(0) = 0`, and `> 0` as `φ₁ < φ₂`;
`X = 2x`, `h = 2xε(x)`. `x₀` is such that `2x ≤ b'`, `4ε(x) < 1` (so `2h < X − x`), `3x√(1+k²) < R`, `|φ₁(t)| ≤ kt/2` for `t ≤ 2x`. (30): `|φ₂−φ₁| ≤ ε(x)t ≤ h` on `[x,2x]`. `K_j = graphArc φ_j x X ⊆ S_j`, `g` from `exists_sector_cell` with centre `A = x + iφ₁(x)`; `K₁ ⊆ g ⊆ A_k ∩ ball 0 R ⊆ O`.
`φ₁ˣ = graphCauchy ψ₁ x X h`, `φ₂ˣ = −graphCauchy ψ₂ x X h`. (a) as `φ₁ < φ₂`; (b), (c) from M09 (`L = b'`); (d): the limit at `A` is `≥ (1/2π)log((x−2h)/(2h)) − 2 → ∞` as `h/x → 0`, and `𝓝[K₁ᶜ] A ≠ ⊥` (points below the graph); (e) from the cell lemma. `scheme_2_3_2`, `isRelClosed_graph`.
**theorem6** (2.6). `ψ_j`, `b'` as before, and `b'` so small that `|φ_j'| ≤ 1/2` and `φ₁(t) ≤ min(t,k t)/4`. `Δ = φ₂−φ₁`. By `hlim`, for each `n` there are arbitrarily small `x` with `Δ(x)/φ₁(x) < 1/n` (`Filter.frequently_lt_of_liminf_lt`). For such `x`: `X = x + φ₁(x)/2`, `ε(x) = Δ(x)/φ₁(x) + sup_{[0,X]}|Δ'|`, `h = 2φ₁(x)ε(x) > 0`,
`h/(X−x) = 4ε(x)` (the paper prints `ε(x)`). On `[x,X]`: `Δ(t) ≤ Δ(x) + ε(x)(t−x) ≤ 2ε(x)φ₁(x) = h`: (30). Cell: the square with centre `A = x + iφ₁(x)` and `r = φ₁(x)`: `(x−φ₁(x), x+φ₁(x)) × (0, 2φ₁(x))`; contained in `A_k⁺ ∩ ball 0 R`, since `2φ₁(x) < k(x−φ₁(x))`; `K₁ ⊆ g` as `|φ₁(t)−φ₁(x)| ≤ (t−x)/2 < φ₁(x)`.
The index set `E` is the set of the small `x` with `ε(x) < 1/8`; `ε` has infimum `0` on it. `scheme_2_3_2`.

## Implementation notes
* Instead of the supremum `ε(x)`, the index set consists of all the data `(x, X, h, g)` of admissible quintuples (`ArcCell`); `ε`
  appears only as a number that can be taken arbitrarily small. The two theorems share the end of the proof
  (`not_isBSPair_of_arcs`): it is enough that `h / (X − x)` can be made arbitrarily small.
* Theorem 5: `|φ_j(t)| ≤ e t` for each `j` separately, `h = 4xe`, `e ≤ min (η/4) (1/16)`.
* Theorem 6: `|φ_j'| ≤ e/4` on `[x, X]` and `Δ(x)/φ₁(x) < e/2`, `h = 2 φ₁(x) e`, so `h/(X−x) = 4e`.
* NOTEBOOK: in 2.6 the paper prints `h/(X−x) = ε(x)`; it is `4ε(x)`.
* Theorem 6: the choice of `x` from `hlim` is the private lemma `exists_lt_of_liminf_eq_zero`.
