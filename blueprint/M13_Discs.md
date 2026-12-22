# M13 Discs (Section 3.3, Theorem 8)
`Π = {Re z > 0}`, `ζ_n = ξ_n + ig(ξ_n)`, `B_n = closedBall ζ_n r_n`, `B_n'` its reflection. `r_n < ξ_n/2` (from `r_n < (ξ_n−ξ_{n+1})/2`).
**isRelClosed.** `B_n ⊆ {ξ_n − r_n ≤ Re z ≤ ξ_n + r_n}`; near a point with `Re z > 0` only finitely many discs matter (`ξ_n + r_n → 0`): locally finite union of closed sets in `Π` (`LocallyFinite.isClosed_iUnion` in the subtype, or `S₊ ∪ {0}` is closed). The reflection for `S₋`.
**pseudoHyperbolic_conj**: `|2iy|/|2(x+iy)|`.
**exists_singular_part.** `r < s < R`: for `|z−c| > r` define `p(z) = −(1/2πi)∮_{|w−c|=s} f(w)/(w−z) dw`, any `s ∈ (r, |z−c|)`, `s < R` (independent of `s`); `q(z) = (1/2πi)∮_{|w−c|=s} f(w)/(w−z)dw`, `s ∈ (|z−c|, R)`. In Tau Ceti: `DifferentiableOn.hasLaurentSeriesOnAnnulus` (`Laurent/Expansion.lean`), `laurentNegPart`, `laurentPosPart` (`Laurent/Series.lean`), only if these modules are compiled; otherwise with circle
integrals, as here. Bound: `|p(z)| ≤ Ms/(|z−c|−s)`, `s → r`.
**eq_integral_verticalLine.** Mathlib has the rectangle theorem `Complex.integral_boundary_rect_eq_zero_of_differentiableOn`, not the formula. Let `s = Re ζ − e > 0`, `a = 2e − conj ζ` (`Re a < e`), `G(z) = (k(z) − k(ζ)(ζ−a)/(z−a))/(z−ζ)` (value at `ζ` by `dslope`). `G` is analytic near `{Re z ≥ e}` and `O(|z|⁻²)`; rectangles
`[e, e+T] × [−T, T]`, `T → ∞`, give `∫ G(e+iy) dy = 0`. On the line `(z−a)(z−ζ) = −(s² + (y−η)²)` and `ζ−a = 2s`, so `∫ k i dy/(z−ζ) = −2s i k(ζ)∫dy/(s²+(y−η)²) = −2πi k(ζ)` (`integral_univ_inv_one_add_sq`).
**integral_verticalLine_eq_zero.** If `e' > Re ζ` first decrease `e'` to a value in `(e, Re ζ)`. The integrand is analytic in `Re z ≤ e` and `O(|z|⁻²)`: rectangles `[e−T, e] × [−T, T]`.
**exists_pseudoHyperbolic_bounds.** `2(g−r_n) ≤ |z−w| ≤ 2(g+r_n) ≤ 4g`; `g − r_n ≥ c₀g`, `c₀ > 0`, as `r_n/g(ξ_n) → 0` and each quotient is `< 1`; `ξ_n ≤ 2(ξ_n−r_n) ≤ |z+w̄| ≤ 2√2ξ_n + 2r_n ≤ (2√2+1)ξ_n`. `C = 4`, `c = 2c₀/(2√2+1)`.
**exists_norm_integral_verticalLine_le** ((42)). `ζ = ξ+iη`, `s = ξ−e > 0`, `|η| ≤ R`. `|1+e+iy| ≥ (1+|y|)/√2`, `|e+iy−ζ| ≥ max(s, |y−η|)`. The part `|y−η| < 1` gives `≤ √2(2 + 2 log⁺(1/s))`, the part `|y−η| ≥ 1`: `≤ √2∫ dy/((1+|y|)max(1,|y−η|)) ≤ C_R`.
**norm_le_of_log_growth_sector** (weak Phragmén–Lindelöf). Let `Q` be the truncated sector, `δ > 0`, `G(ζ) = (ζ/R)^δ F(ζ)` (principal branch; `Re ζ > 0`): `|ζ/R|^δ ≤ 1`, so `|G| ≤ M` on `∂Q \ {0}`, and `|G(ζ)| ≤ (|ζ|/R)^δ(A + B|log|ζ||) → 0` at `0`. So `G` (value `0` at `0`) is continuous on the closure: `|G| ≤ max(M,0)` by the maximum principle
(`Complex.norm_le_of_forall_mem_frontier_norm_le`). `M ≥ 0` since the frontier has points off `0`. `δ → 0`.

**theorem8** (the proof of the paper; the contours are lines between the discs instead of `iR` and `∂B_n`, so no boundary values are needed). Let `f ∈ H^∞(Π\S)`, `|f| ≤ M`, `k(z) = f(z)/(1+z)`, `|1+z| ≥ 1` on `Π`.
*The representation (38).* The discs are disjoint and each `B_n` has an annulus around it in `Π\S`. Let `p_n`, `p_n'` be the singular parts of `k` at `B_n`, `B_n'` (`exists_singular_part`): `|p_n(ζ)| ≤ Mr_n/dist(ζ,B_n)` ((40)), analytic off `B_n`. `f₊ = (1+z)∑p_n`, `f₋ = (1+z)∑p_n'`: `∑r_n < ∞` (`r_n ≤ b·r_n/g(ξ_n)`), so the series converge locally
uniformly off `S₊ ∪ {0}`, `S₋ ∪ {0}`. `f₂ = f₊+f₋`, `f₁ = f − f₂`; `f₁` extends analytically to `Π` (near `B_n`: `k − p_n = q_n` and the other terms are analytic there). `f₂ = O(1)` at `∞` (`|p_n(z)| ≤ 2Mr_n/|z|` for `|z| ≥ 4b+4`), so `f₁` is bounded for `|z| ≥ R₀`.
*Growth of `f₁` ((42)).* Let `e_n ∈ (ξ_{n+1}+r_{n+1}, ξ_n−r_n)`, a gap (nonempty by the two conditions on `r`); the line `Re z = e_n` does not meet `S`. `g_n = k − ∑_{m≤n}(p_m+p_m')` is analytic in `Re z > e_n'` for some `e_n' < e_n` and `O(1/|z|)`. By `eq_integral_verticalLine`, `g_n(ζ) = −(1/2πi)∫_{Re=e_n} g_n(z)dz/(z−ζ)`, `Re ζ > e_n`; and
`∫_{Re=e_n} p_m(z)dz/(z−ζ) = 0`, by `integral_verticalLine_eq_zero`: `p_m` is analytic in `Re z < e_n''`, `e_n'' > e_n`, and `O(1/|z|)`. So `g_n(ζ) = −(1/2πi)∫_{Re=e_n}k(z)dz/(z−ζ)`, `|g_n(ζ)| ≤ CM(1+|log(Re ζ−e_n)|)` for `|ζ| ≤ R₀`. Let `n → ∞`:
`|f₁(ζ)| ≤ C'(1 + |log Re ζ|)`, and `Re ζ ≥ |ζ|/√(1+k²)` in the sector `A_k`.
*(a)* Let `k = 3`. `B_n ⊆ A_k⁺`: `g(ξ_n) ≤ ξ_n`, `r_n < g(ξ_n)`, `r_n < ξ_n/2`: for `ζ ∈ B_n`, `Im ζ > 0`, and `3 Re ζ − Im ζ ≥ 3ξ_n − g(ξ_n) − √10 r_n > 2ξ_n − 1.6ξ_n > 0`. (The paper claims `S₊ ⊂ A₂`, false in general.) So `B_n` is at a positive distance from the closed set `ℂ \ A_3⁺`; and for `ζ ∉ A_3⁺`:
`dist(ζ, B_n) ≥ |ζ−ζ_n| − r_n ≥ c g(ξ_n) − r_n`, `c > 0` (distance of `ζ_n` to the three boundary lines: `g(ξ_n)` to `ℝ`, `≥ 2ξ_n/√10` to `Im = 3Re`). As `r_n/g(ξ_n) → 0`, `dist(ζ,B_n) ≥ c' g(ξ_n)` for all `n` ((41); finitely many `n` are treated by positivity of the distance). So `∑|p_n(ζ)| ≤ (M/c')∑r_n/g(ξ_n)`: `f₊` is bounded on
bounded parts of `ℂ \ A_3⁺`, and at `∞`. The same for `f₋` off the reflected sector. Hence `f₂` is bounded on `Π \ (S ∪ A_3)` , on the boundary half-lines of `A_3`, and `f₁ = f − f₂` is bounded there (by continuity on the half-lines, where `Re ζ > 0`), and for `|ζ| ≥ R₀`. `norm_le_of_log_growth_sector` in `A_3 ∩ ball 0 R₀`: `f₁` is bounded in `Π`.
*(b)* On `A_3⁺ \ S₊`: `f₊ = f − f₁ − f₋`, and `f₋` is bounded on `ℂ⁺ ⊆ ℂ \ (reflected A_3⁺)`: bounded. So `f₊ ∈ H^∞(Π\S₊)`; then `f₋ = f − f₁ − f₊` is bounded in `Π \ S`; on `S₊ ⊆ A_3⁺` `f₋` is bounded by (a). Splitting: `f = (f₁+f₊) + f₋` (the paper prints a wrong sign).
*Details.* Annulus of `B_n`: `R_n = min(g(ξ_n), ½(ξ_n−ξ_{n+1}), ½(ξ_{n−1}−ξ_n)) > r_n`; `ball ζ_n R_n ⊆ ℂ⁺ ∩ Π` misses the other discs. `f₁` and `g_n` must be *defined* on `S` through the `q_m` (`S` is not in the closure of `Π\S`); the formula for `g_n` and the growth bound then hold also at points of the discs.
`|g_n| ≤ M'/(1+|z|)` near the discs: `g_n` is continuous on the compact set `{e_n' ≤ Re z, |z| ≤ R₀}`, `e_n'` in the gap. `y ↦ k(e_n+iy)` satisfies the hypothesis of the (42)-lemma with the same `M`. `dist(ζ_n, ℂ\A₃⁺) ≥ (2/√10) g(ξ_n)`.

## Implementation notes
* The file is split: `Discs/Basic.lean` (data, `isRelClosed`, the pseudo-hyperbolic distances), `Discs/Cauchy.lean` (singular part, vertical lines, (42), Phragmén–Lindelöf), `Discs.lean` (Theorem 8).
* The singular parts are circle integrals; `p`, `q` are defined with a radius that depends on the point.
* The discs `B_n` and `B̄_n` are one family indexed by `ℕ ⊕ ℕ`; `DiscData.antitone_add_r`, `antitone_sub_r` say that
  their ends decrease, `DiscData.summable_bound` that `∑ M r_i/δ` converges, `SingularParts.differentiableOn_side` that the
  two sums `f₊`, `f₋` are analytic off their discs.
* In `A_3` the boundary half-lines lie outside the discs, so `f₁` is bounded there directly; no continuity argument is needed.
* (41) is obtained from `ball ζ_n (min (g ξ_n) (ξ_n/2)) ⊆ A_3⁺`, so `dist(ζ, B_n) ≥ min(g ξ_n, ξ_n/2) − r_n` for `ζ ∉ A_3⁺`.
* In the bounds of the pseudo-hyperbolic distance the constant is `c = c₀/3` (`|z + w̄| ≤ 5ξ_n`).
