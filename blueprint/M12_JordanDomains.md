# M12 JordanDomains (Section 3.2)
**isJordanDomain_between.** Let `U` be the set. Open: `α`, `β` are continuous on `[0,1]` (extend with `clamp`). Connected: the image of the convex set `(0,1)²` under `(x,s) ↦ x + i((1−s)α(x) + sβ(x))`. Bounded. Frontier: the image of `[0,1]²`'s boundary under the same continuous map `H : [0,1]² → closure U`. If `α(0) < β(0)`, `H` is injective, a homeomorphism onto
`closure U`, and the frontier is the image of `∂[0,1]²`, a Jordan curve (`TauCeti.isJordanCurve_frontier_of_convex`, `IsJordanCurve.image`). If `α(0) = β(0)`, use the triangle `T = {0 ≤ x ≤ 1, 0 ≤ y ≤ x}` instead of the square: `(x, y) ↦ x + i(α(x) + (y/x)(β(x)−α(x)))`, value `α(0)` at `0`, continuous since `β−α → 0`,
injective. (The triangle works with `y/x` also if `α(0) < β(0)`? No: then it is not continuous at `0`; so two cases.) The interior points of the square or triangle go to `U`, and the boundary points are not in `U`.
**isJordanDomain_between'**: image of the previous one under `x + iy ↦ y + ix` (`z ↦ I·conj z`), a homeomorphism.

**not_splitsBoundedly_of_not_isBSPair** (the paper's proof with (35), (36)). Suppose that every function of `H^∞(G₁∩G₂)` splits; we show that `(S₁,S₂)` is a bs-pair in `Ω`. Let `F ∈ H^∞(Ω \ (S₁∪S₂))`, `f = F` on `G₁∩G₂ ⊆ Ω \ S`, `f = f₁+f₂`, `H = G₁∪G₂`.
1. Continuation: `f₁` extends to `H \ S₁ = G₁ ∪ (G₂ \ S₁)`: `f₁` on `G₁`, `F − f₂` on `G₂ \ S₁` (`G₂ ∩ S₂ = ∅`, so `F` is defined there); they agree on `G₁∩G₂`. Bounded. In the same way `f₂` extends to `H \ S₂`. `F = f₁ + f₂` on `H \ S`.
2. Preseparation: let `κ` be smooth, `κ = 1` near `closedBall 0 r`, support in `ball 0 R`. `exists_preseparation` in `O = H` with the set `S_j ∩ H`: `f_j = φ_j + r_j`, `φ_j ∈ H^∞((supp κ)ᶜ ∪ (H\S_j))`, which contains `Ω \ S_j` because `Ω ∩ supp κ ⊆ Ω ∩ ball 0 R ⊆ H`; `r_j ∈ H^∞(H)` because `S_j ⊆ closedBall 0 r ⊆ interior{κ=1}`.
   (`S_j ∩ H` is relatively closed in `H`: `H ⊆ Ω`.)
3. `F − φ₁ − φ₂ = r₁ + r₂` on `H \ S` ((36)). Put `h = F − φ₁ − φ₂` on `Ω \ S`, `h = r₁ + r₂` on `H`. `Ω = (Ω\S) ∪ H`, as `S_j ⊆ Ω ∩ ball 0 R ⊆ H`. So `h ∈ H^∞(Ω)`, `F = φ₁ + (φ₂ + h)` with `φ₁ ∈ H^∞(Ω\S₁)`, `φ₂ + h ∈ H^∞(Ω\S₂)`.
**section3_2_not_splits_of_not_isBSPair.** Let `0 < r < R`, `v = closedBall 0 r`. By `isBSPair_inter_iff` (the closures meet only at `0`) `(S₁∩v, S₂∩v)` is not a bs-pair in `ℂ⁺`; apply the previous theorem with `Ω = ℂ⁺`. **section3_2_not_splits**: this and `theorem7_IIa`.
**section3_2_splits_of_tangent.** `O = G₁∪G₂`, `S₁ = O\G₁ = G₂\G₁`, `S₂ = G₁\G₂`: disjoint, bounded, relatively closed in `O`. `liminf > 0`: `φ₂−φ₁ ≥ lφ₁` on `(0,b₂]`. `v = closedBall 0 r`, `r < min(R, b₂)`: `isBSPair_inter_iff` (by `hcl`), then `isBSPair_of_graphs` on `[0,b₂]` (`C¹` functions on a compact interval are
Lipschitz) for `S_j∩v`; `isBSPair_iff_splitsBoundedly`.
**section3_2_example.** `G₁`: `isJordanDomain_between'` with `α = −1`, `β = y²`; `G₂`: `−y²`, `1`; `G₁∩G₂`: `−y²`, `y²`. Arcs: `γ₁(t) = t²/4 + it/2`, `γ₂(t) = −t²/4 + it/2`: `τ = i`; `γ₁(t) ∉ G₁` (`x = y²`), `γ₂(t) ∉ G₂`. `ℂ⁺ ∩ ball 0 1 ⊆ G₁∪G₂`: `0<y<1`, `|x|<1`, and `x < y²` or `x > −y²`.
**section3_2_not_splits_tangent.** Here `G₁∪G₂ = {0<x<1, 0<y<H}` has a corner at `0`; take `Ω = {Re z > 0, Im z > 0}`, `S₁ =` graph of `φ₂` over `(0,b]` (disjoint from `G₁`), `S₂ =` graph of `φ₁` (disjoint from `G₂`), `b` small, `r < R = min(1,H)`. `Ω ∩ ball 0 R ⊆ G₁∪G₂` since `φ₁ < φ₂`. `theorem6` in `Ω ⊇ A_1⁺` (`liminf = lim = 0`), and symmetry.
**section3_2_example_tangent.** `φ₁ = x²`, `φ₂ = x²+x³`, `H = 3`; quotient `x → 0`. `isJordanDomain_between` for `(0, φ₂)`, `(φ₁, 3)`, `(φ₁, φ₂)`.
**section3_2_splits.** `O = G₁∪G₂ = {0<x<1, 0<y<H}` , `S₁ = O\G₁ = {y ≥ φ₂}`, `S₂ = O\G₂ = {y ≤ φ₁}`; relatively closed, bounded. `liminf > 0` gives `φ₂−φ₁ ≥ λφ₁` on `(0,b]`, and on `[b,1]` by compactness with another `λ`. `isBSPair_of_graphs` for `(S₂, S₁)` in `O ⊆ ℂ⁺`, `b = 1`; `isBSPair_iff_splitsBoundedly`, `symm`.
**section3_2_example_splits**: `φ₁ = x²`, `φ₂ = 2x²`, `H = 2`; the quotient is `1`.

## Implementation notes
* Jordan domains: the square and the triangle are one parameter set `{0 ≤ x ≤ 1, 0 ≤ y ≤ c + (1−c)x}`, `c = 1` if `α(0) < β(0)` and `c = 0` if `α(0) = β(0)`, with the map `x + i(α(x) + y/(c+(1−c)x)·(β(x)−α(x)))`
  (`paramMap`; `image_paramMap_interior` computes the image of the interior).
* The parabolas of the first example and the polynomials of the second use `isArc_of_hasDerivAt` and
  `isHolderFlatAtZero_of_hasDerivAt` of `Arcs`.
* The general argument does not need `S₁`, `S₂` disjoint. If `max(r,0) < R` fails, then `S₁ = S₂ = ∅`, treated separately.
* `section3_2_splits_of_tangent`: the hypothesis `φ₁ < φ₂` of the paper follows near `0` from `liminf > 0` and `φ₁ > 0`, which is enough; it was removed after the review.
