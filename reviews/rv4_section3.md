# rv4: Section 3 (M11 Arcs, M12 JordanDomains, M13 Discs, M14 Poincare/Errata, Defs as far as used)

Checked against the PDF pp. 86-91 (Figures 6-9 looked at) by hand. Numerics: `scratch/rv4/num.py`. Lean: `scratch/rv4/Check.lean` (compiles): it *proves* the redundancies of findings 1, 5, 8 and type-checks the
proposed statements of findings 2, 5, 6 (with `sorry`, so their truth rests on the hand proofs below).

| Module | Verdict |
|---|---|
| Defs (used part) | accept |
| M11 Arcs | accept; statements true, proof complete; minors 8, 9, 10 |
| M12 JordanDomains | statements true; change before the freeze: 1 (unused hypothesis), 2 (Figure 8 is not covered) |
| M13 Discs | statements true, proof of Theorem 8 correct; change: 3 (proof gap), 5 (unused hypothesis, missing note); minors 4, 7 |
| M14 Poincare, Errata | true, proofs correct; change: 6 (statement too weak for its claim) |

**No blocker. No false statement found.**

## Majors
1. **`not_splitsBoundedly_of_not_isBSPair`: `hd : Disjoint S₁ S₂` is unused** (the proof in M12 never uses it) and follows from the rest: `S_j ⊆ Ω ∩ ball 0 R ⊆ G₁ ∪ G₂` and `S_j ∩ G_j = ∅`. Proved in Check.lean.
   *Fix:* delete `(hd : Disjoint S₁ S₂)` and "disjoint" in the docstring.
2. **Figure 8 is not formalized; two docstrings say that it is.** In Figure 8 the origin is an *interior* point of the side `AB` (`H = G₁ ∪ G₂` is `ℂ⁺` near `0`), `G₁` lies above/left of the lower arc `oD`, `G₂` below/right of the upper arc `oE`.
   `section3_2_not_splits_tangent` and `section3_2_splits` treat only corner domains `{0<x<1, …}` as in the printed example (with `G₁`, `G₂` exchanged with respect to the figure), and `section3_2_not_splits` needs `Im τ > 0`. The general
   lemma contains the negative case, but no statement says so; the printed claim "(34) holds for any `f ∈ H^∞(G)`" for Figure 8 has no counterpart. *Fix:* call the present theorems "the corner form, as in the printed example" and add
   ```lean
   /-- Section 3.2, Figures 7 and 8, negative case, as in the paper: the pair of arcs is not a bs-pair (see Theorem 7). -/
   theorem section3_2_not_splits_of_not_isBSPair (hG₁ : IsOpen G₁) (hG₂ : IsOpen G₂)
       (hG₁C : G₁ ⊆ upperHalfPlaneSet) (hG₂C : G₂ ⊆ upperHalfPlaneSet) {γ₁ γ₂ : ℝ → ℂ}
       (hγ₁ : IsArc γ₁) (hγ₂ : IsArc γ₂) (hd : Disjoint (trajectory γ₁) (trajectory γ₂))
       (hbs : ¬ IsBSPair upperHalfPlaneSet (trajectory γ₁) (trajectory γ₂)) {R : ℝ} (hR : 0 < R)
       (hU : upperHalfPlaneSet ∩ ball 0 R ⊆ G₁ ∪ G₂) (h₁ : Disjoint (trajectory γ₁) G₁)
       (h₂ : Disjoint (trajectory γ₂) G₂) : ¬ SplitsBoundedly G₁ G₂
   /-- Figure 8, positive case. -/
   theorem section3_2_splits_of_tangent (hG₁ : IsOpen G₁) (hG₂ : IsOpen G₂)
       (hG₁C : G₁ ⊆ upperHalfPlaneSet) (hG₂C : G₂ ⊆ upperHalfPlaneSet)
       (hb₁ : Bornology.IsBounded G₁) (hb₂ : Bornology.IsBounded G₂) {φ₁ φ₂ : ℝ → ℝ} {b R : ℝ}
       (hb : 0 < b) (hR : 0 < R) (hφ₁ : IsFlatAtZero φ₁ b) (hφ₂ : IsFlatAtZero φ₂ b)
       (hpos : ∀ t ∈ Ioc 0 b, 0 < φ₁ t) (hlt : ∀ t ∈ Ioc 0 b, φ₁ t < φ₂ t)
       (hcl : closure (G₂ \ G₁) ∩ closure (G₁ \ G₂) ⊆ {0})
       (h₁ : ∀ z ∈ (G₂ \ G₁) ∩ ball 0 R, 0 < z.re ∧ z.im ≤ φ₁ z.re)
       (h₂ : ∀ z ∈ (G₁ \ G₂) ∩ ball 0 R, 0 < z.re → φ₂ z.re ≤ z.im)
       (hlim : 0 < liminf (fun t ↦ (((φ₂ t - φ₁ t) / φ₁ t : ℝ) : EReal)) (𝓝[>] 0)) :
       SplitsBoundedly G₁ G₂
   ```
   *Proofs.* First: the M12 proof of `section3_2_not_splits` without its first line; that theorem becomes a corollary by `theorem7_IIa`, and Figure 8 one by `theorem7_IIb`. Second: `O = G₁ ∪ G₂`, `S₁ = O \ G₁ = G₂ \ G₁`, `S₂ = G₁ \ G₂`: disjoint, bounded, relatively closed;
   `v = closedBall 0 r`, `r < min(R, b₂)`, `isBSPair_inter_iff` (by `hcl`), then `theorem4` with `g = ((φ₁+φ₂)/2) ∘ clamp_[0,b₂]`, `μ = λ'/4`; for `z ∈ S₂` with `Re z ≤ 0`, `g = 0 < Im z`. `section3_2_splits` is the case with `φ`-roles `(G₂, G₁)` (then `symm`).
3. **`eq_integral_verticalLine`: the written proof does not go through literally.** Mathlib has no Cauchy *formula* for rectangles or half-discs, only `Complex.integral_boundary_rect_eq_zero_of_differentiableOn`, and `dslope k ζ` alone decays only like `1/|z|`. *Fix (replace the paragraph):*
   let `s = Re ζ − e > 0`, `a = 2e − conj ζ` (`Re a < e`), `G(z) = (k(z) − k(ζ)(ζ−a)/(z−a))/(z−ζ)` (value at `ζ` by `dslope`). `G` is analytic near `{Re z ≥ e}` and `O(|z|⁻²)`; rectangles `[e, e+T] × [−T, T]`, `T → ∞`, give `∫ G(e+iy) dy = 0`. On the line `(z−a)(z−ζ) = −(s² + (y−η)²)` and `ζ − a = 2s`, so
   `∫ k i dy/(z−ζ) = −2s i k(ζ) ∫ dy/(s²+(y−η)²) = −2πi k(ζ)` (`integral_univ_inv_one_add_sq`). The second statement (`ζ` on the other side, integral `0`) should be written out:
   *`p` analytic in `Re z < e''`, `|p| ≤ M/(1+|z|)` there, `e < e''`, `e < Re ζ` ⇒ `∫ p(e+iy) i/((e+iy)−ζ) dy = 0`*; if `e'' > Re ζ` first decrease `e''` to a value in `(e, Re ζ)`; the integrand is analytic in `Re z ≤ e` and `O(|z|⁻²)`: rectangles `[e−T, e] × [−T, T]` directly.
5. **`pseudoHyperbolic_conj`: `hx` is unused and `0 ≤ y` is enough** (proved in Check.lean; for `x = y = 0` both sides are `0/0 = 0`). *Fix:* drop `(hx : 0 < x)`, use `(hy : 0 ≤ y)`.
   Also the printed note ("the hyperbolic distance between ξ_n and ξ̄_n **(and B_n and B̄_n)** in Π is comparable with g(ξ_n)/ξ_n") and the claim of the module docstring that this distance may tend to `0` are not proved. *Fix:* add
   ```lean
   theorem DiscData.exists_pseudoHyperbolic_bounds (h : DiscData g b ξ r) :
       ∃ c C : ℝ, 0 < c ∧ ∀ n, ∀ z ∈ closedBall (graphPt g (ξ n)) (r n),
         ∀ w ∈ closedBall (conj (graphPt g (ξ n))) (r n),
         c * (g (ξ n) / ξ n) ≤ ‖z - w‖ / ‖z + conj w‖ ∧ ‖z - w‖ / ‖z + conj w‖ ≤ C * (g (ξ n) / ξ n)
   ```
   *Proof:* `2(g−r_n) ≤ |z−w| ≤ 2(g+r_n) ≤ 4g`, `g − r_n ≥ c₀ g` with `c₀ > 0` as `r_n/g(ξ_n) → 0` and each quotient is `< 1`; `ξ_n ≤ 2(ξ_n−r_n) ≤ |z + w̄| ≤ 2√2 ξ_n + 2r_n ≤ (2√2+1)ξ_n`. So `C = 4`, `c = 2c₀/(2√2+1)`.
6. **`section3_3_inclusion_printed_false` does not prove what the module says** ("the inclusion `S₊ ⊆ A₂` does not hold in general"): it is about one disc, not about a sequence that satisfies the hypotheses. *Fix:*
   ```lean
   theorem section3_3_inclusion_printed_false :
       ∃ (g : ℝ → ℝ) (b : ℝ) (ξ r : ℕ → ℝ), DiscData g b ξ r ∧ ¬ discsAbove g ξ r ⊆ sector 2
   ```
   with `g = id`, `b = 1`, `ξ_n = 100⁻ⁿ`, `r_n = (49/100)·200⁻ⁿ`: `r_n/g(ξ_n) = 0.49·2⁻ⁿ`; `r_n ≤ 0.49·100⁻ⁿ < 0.495·100⁻ⁿ = (ξ_n−ξ_{n+1})/2`; `r_{n+1}` smaller still. The point `0.608 + 1.294i` of `B_0` is as in M14. `Errata.lean` must import `Discs`.

## Minors
4. **M13, details for a literal implementer.** (a) Annulus of `B_n`: `R_n = min(g(ξ_n), ½(ξ_n−ξ_{n+1}), ½(ξ_{n−1}−ξ_n)) > r_n`; `ball ζ_n R_n` lies in `ℂ⁺ ∩ Π` and misses the other discs. (b) `f₁` and `g_n` must be *defined* on `S` by the `q_m`, since `S` is not in the closure of `Π \ S`; the formula for `g_n` then holds at
   points of the discs, and so does the growth bound. (c) `|g_n| ≤ M'/(1+|z|)` near the discs: `g_n` is continuous on the compact set `{e_n' ≤ Re z, |z| ≤ R₀}` for `e_n'` inside the gap. (d) `k(e_n+iy)` satisfies the hypothesis of the (42)-lemma with the same `M`.
7. **`exists_singular_part`, library route.** The names in M13 are vague. Use `DifferentiableOn.hasLaurentSeriesOnAnnulus` (`Laurent/Expansion.lean`), `p = laurentNegPart a c`, `q = laurentPosPart a c`, `HasLaurentSeriesOnAnnulus.eq_laurentPosPart_add_laurentNegPart`, `….differentiableOn_laurentNegPart` (`Laurent/Series.lean`). Bound: `‖a_{−(n+1)}‖ ≤ M s^{n+1}`
   (`norm_circleLaurentCoeff_le`), geometric series `= M s/(|z−c|−s)`, `s → r`. Only `Laurent/Basic` is compiled in the store now; `Series` and `Expansion` must be built (with the lock), or prove the lemma with circle integrals.
8. **`theorem7_IIb`: `hs` is redundant** (`|unitTangent γ₁| = 1`, so `hτ₁` gives `s = ±1`; proved in Check.lean). Delete it, or keep it for readability and say so.
9. **M11, `exists_graph`: `HasDerivWithinAt.of_local_left_inverse` does not exist.** Existing: `HasFDerivWithinAt.of_local_left_inverse`, `HasDerivAt.of_local_left_inverse`, `HasStrictDerivAt.of_local_left_inverse`.
10. **Missing interface lemmas**, used in M11 and M12: `IsHolderFlatAtZero.mono`/`IsFlatAtZero.mono` (restriction to `[0,b']`, `0 < b' ≤ b`); and one common lemma for `theorem7_IIb` (λ > 0), `section3_2_splits` and finding 2: sets separated by two graphs with `φ₂−φ₁ ≥ λφ₁` form a bs-pair in `O ⊆ ℂ⁺`.
11. **`section3_2_splits`** does not use `φ_j(0) = φ_j'(0) = 0` (the proof needs only that `(φ₁+φ₂)/2` is Lipschitz on `[0,1]`). Optional: replace `IsFlatAtZero φ_j 1` by `ContDiffOn ℝ 1 φ_j (Icc 0 1)`; or note that it is kept as in the paper.

## The claims that printed statements are false: all confirmed
* **Theorem 7 I** with `γ₁(t) ≠ γ₂(t)`: `γ₁ = γ₂` needs `2t(2t−1)² = 0`, so `t = 1/2`, where the values are `3i/4` and `i`. Both arcs are regular and simple with `Im > 0`; tangents `i` and `(1+i)/√2`. The trajectories are `{is: 0<s≤2}`, `{y(y−1)² + iy: 0<y≤2}` and touch at `i`. With `w = −i(z−i)` the parts above `i` are the graphs of `0` and `−(1+t)t²` in
  `{Re w > −1} \ {0}`: `theorem5` applies. The chain `isBSPair_diff_inter_iff`, `IsBSPair.inter`, `isBSPair_image_iff`, `theorem5` is correct.
* **Radii of 3.3**: both differences are negative for a decreasing `ξ`. Confirmed.
* **`S₊ ⊂ A₂`**: false; the largest possible slope is `tan(π/4 + arcsin(1/(2√2))) ≈ 2.215` (numerics: 2.2104). So `k = 3` works and `3Re − Im ≥ (2−√10/2)ξ_n > 0.41 ξ_n`; `dist(ζ_n, ℂ \ A₃⁺) ≥ (2/√10) g(ξ_n)`.

## Recomputed and correct
* M11: `μ = λ'/4` gives `(1+μ)(m+M) < 2M` (`μ(m+M) ≤ (1/2+λ'/4)(M−m)`); the exchange of roles `r/(1−r)`; both ray cases of Part I, also `θ = 0, π`; `EReal` liminf (it is `≤ 1` if `φ₂ < φ₁`, may be `⊤` if `φ₁ < φ₂`: harmless). `τ⁻¹ℂ⁺ ⊇ A_k` for `k ≤ Im τ`.
* M12: the two Jordan-domain lemmas, also `α(0) = β(0)`; (35)/(36) with general `Ω`; degenerate `r < 0`, `R ≤ 0` (then `S_j = ∅`); `φ₂ > H` allowed in the negative tangent case; the three examples.
* M13: sign of the line formula (numerics agree to 1e-15); (42): observed supremum of the quotient for `R = 3` is 2.7; the Phragmén–Lindelöf lemma (also `B < 0`; `M ≥ 0` is automatic); steps (a), (b) and the final sign `f = (f₁+f₊)+f₋`.
* M14: `Log z − Log(−z) = ±πi`, the gluing on `ℂ \ {0}`, Liouville with logarithmic growth.
* Library names: all others that M11-M14 cite exist, except finding 9.

## NOTEBOOK candidates (checked in the PDF)
* **New.** 3.2, proof: "`f_j` extends analytically from `G_j` to `H \ oM_j`" has the indices exchanged for Figure 7: `∂G₁ = AoDEFA` contains `oM₂`, so `f₁` extends to `H \ oM₂`, `f₂` to `H \ oM₁`. (It is right for Figure 8, where `oM₁ ⊂ ∂G₁`.) Lean uses `S_j ∩ G_j = ∅`, which avoids this.
* **New.** The printed example at the end of 3.2 has `G₁`, `G₂` exchanged with respect to Figure 8, and a corner at `0`.
* **New.** With the printed hypothesis on `γ₁, γ₂` the "if" part of Theorem 7 II(b) fails too (contact at another point).
* Confirmed: `oFDCBo` for `oEDCBo`; `oM₂, oM₂`; `lim sup` for `lim inf`; `f = (f₁+f₊) − f₋`; `ξ_n, ξ̄_n` for `ζ_n, ζ̄_n`; "φ is the sector"; (42) `log|ζ|` for `|log|ζ||`; (41) printed for `ζ ∈ ℂ⁺ \ A_k⁺`, used in `ℂ \ A_k⁺`.
