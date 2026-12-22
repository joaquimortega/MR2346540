# M14 Poincare, Errata
**exists_eq_const_of_norm_le_log.** `z²h(z) → 0`, even `z·h(z) → 0` at `0`: removable singularity (`Complex.differentiableOn_update_limUnder_of_isLittleO`), `h = H` off `0`, `H` entire. For `|z| = T`, Cauchy's estimate for `H'(w)`, `|w| ≤ T/2`: `≤ (A + B log T)·C/T → 0`. So `H' = 0`.
**poincare_not_isBSPair.** `f = 1` for `Im z > 0`, `−1` for `Im z < 0`. Suppose `f = f₁+f₂`. `a(z) = Log z/(πi)` on `ℂ\S₁` (slit plane), `c(z) = Log(−z)/(πi)` on `ℂ\S₂`. For `Im z > 0`, `Log z − Log(−z) = πi`; for `Im z < 0`, `−πi`. So `f = a − c` off `ℝ`. `h = f₁ − a` on `ℂ\S₁`, `h = −c − f₂` on `ℂ\S₂`: they agree off `ℝ`,
`(ℂ\S₁)∪(ℂ\S₂) = ℂ\{0}`. `|h| ≤ M + (|log|z|| + π)/π`: constant. So `f₁ = a + const` is bounded on `(0,∞)`, contradiction with `log x → ∞`.
**theorem7_I_printed_false.** `γ₁'(t) = i(1+2t)`; `γ₂ = x(t) + 2ti`, `x(t) = 2t(2t−1)²`, `γ₂'(0) = 2+2i`: `τ₁ = i ≠ τ₂ = (1+i)/√2`. Polynomials: `C¹`, Hölder with `ε = 1`. `γ₁(t) = γ₂(t)`, `t > 0`: `x(t) = 0`, `t = 1/2`, `γ₁(1/2) = 3i/4 ≠ i`.
Not a bs-pair: `S₁ = {is : 0 < s ≤ 2}`, `S₂ = {x + iy : x = y(y−1)², 0 < y ≤ 2}`, `S₁ ∩ S₂ = {i}`. By `isBSPair_diff_inter_iff` consider `O = ℂ⁺ \ {i}`, `S_j' = S_j \ {i}`, disjoint. If they were a bs-pair, so would be `S_j' ∩ v`, `v = {Im z ≥ 1}` closed, by `IsBSPair.inter`. `S₁'∩v = {i + it : 0 < t ≤ 1}`, `S₂'∩v = {i + it + (1+t)t² : 0 < t ≤ 1}`.
With `z = i + iw`, `w = t + iφ`: `iw = it − φ`; so `φ = 0` and `φ = −(1+t)t²`. `isBSPair_image_iff` with this affine map, `O' = {w : i+iw ∈ ℂ⁺, w ≠ 0} = {Re w > −1} \ {0} ⊇ A_1`. `theorem5` with `φ₁ = −(1+t)t² < φ₂ = 0`. Contradiction.
**section3_3_condition_printed_false**: `ξ_{n+1} − ξ_n < 0`, so the minimum is negative.
**section3_3_inclusion_printed_false**: `g = id`, `b = 1`, `ξ_n = 100⁻ⁿ`, `r_n = (49/100)·200⁻ⁿ`: `r_n/g(ξ_n) = 0.49·2⁻ⁿ`; `r_n ≤ 0.49·100⁻ⁿ < 0.495·100⁻ⁿ = (ξ_n−ξ_{n+1})/2`, and `r_{n+1}` is smaller. The point `z = 1 + i + (49/100)(−4/5 + (3/5)i) = 0.608 + 1.294i` of `B_0` has `Im z ≥ 2 Re z = 1.216`.

## Implementation notes
The proofs follow the text. The criteria for arcs and for condition (17) are those of `Arcs`. `theorem7_I_printed_false` also imports `Localization` (for `IsBSPair.inter`).
