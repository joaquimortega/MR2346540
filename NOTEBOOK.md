# Notebook: V. P. Havin, A. H. Nersessian, J. Ortega-Cerdà, *Uniform estimates in the Poincaré–Aronszajn theorem on the separation of singularities of analytic functions* (J. Anal. Math. 101 (2007), 65–93)

Mistakes, clarifications and simplifications found while formalizing the paper. Status: **[Lean]** the claim is a theorem of the project; **[hand]** checked only by hand. Page numbers of the printed paper.
Entries without a mark in Sections 1 and 2 were checked by hand; the formalized statements and proofs use the corrected form.

## 1. Mistakes that change a statement or a formula
1. **Section 1.7 (p. 76), the coefficient of the contour integral.** The formula has `μ/(2πi)`; it must be `1/(2πi)`. On the curve `γ_t = {ξ + itg(ξ)}` one has `∂̄χ₀ dA = (i/(2μ)) dz dt`, so the area integral is `−(1/(2πiμ))∫_1^{1+μ} dt ∫_{γ_t} f dz/(ζ−z)`, an average over `t` that is balanced by
   the contour integral with the coefficient `1/(2πi)`. With the printed one and `f = 1` the function is unbounded at the origin if `μ ≠ 1`. `corridorSolution_printed_unbounded`, `exists_norm_corridorSolution_le`. [Lean]
2. **Theorem 7 (p. 86), the hypothesis `γ₁(t) ≠ γ₂(t)`.** It does not exclude that the arcs meet at different values of the parameters. For `γ₁(t) = i(t+t²)`, `γ₂(t) = 2t(2t−1)² + 2it` the tangents at `0` are different, but the arcs are tangent at `i` and are not a bs-pair, against part I. The "if" part of II(b) fails for the same reason [hand]. The trajectories must be
   disjoint. `theorem7_I_printed_false`. [Lean]
3. **Section 3.3 (p. 89), the condition on the radii.** `r_n < ½ min(ξ_n − ξ_{n−1}, ξ_{n+1} − ξ_n)`: the differences are negative since `ξ_n` decreases. It must be `½ min(ξ_{n−1} − ξ_n, ξ_n − ξ_{n+1})`. `section3_3_condition_printed_false`. [Lean]
4. **Section 3.3 (p. 91), `S₊ ⊂ A₂`.** False in general (`ζ_n = ξ_n(1+i)`, `r_n` near `ξ_n/2`: slopes up to about 2.2). `S₊ ⊂ A₃` holds and the proof works with any `k` for which the discs are in a smaller sector. `section3_3_inclusion_printed_false`. [Lean]
5. **Theorem 5 (p. 85), "any domain `O ⊃ A_k ∩ RD`".** `S₁`, `S₂` must be relatively closed in `O`, which means `0 ∉ O`.
6. **Section 1.6 (p. 75), sign.** `C^ρ = −(1/π) ρ ⋆ (1/z)` must have the sign `+`; the formulas that follow use `+`.
7. **Section 3.3 (p. 90), sign.** The final splitting is `f = (f₁ + f₊) + f₋`, not `(f₁ + f₊) − f₋`.
8. **Section 3.2 (p. 89), Figure 8.** `φ_j ∈ C¹([0,b])` is assumed, but Theorem 7 is used, which needs `C^{1+ε}` (see also simplification 1).

## 2. Clarifications and misprints
1. Introduction: "`χ ≡ 1` near `S₁` and `≡ 0` near `S₂`" (p. 68) is the opposite of (3). The rays (p. 67) "`η = kζ`, `η = k₁ζ`, `0 < arg k < arg k₁ < π`" should be `{kt : t > 0}`, `{k₁t : t > 0}`.
2. Introduction (p. 68): "the splittings of 1.5, 1.7 are linear in `f`". The one of 1.5 is not, because of `|ρ|` in the exponent; those of 1.6 and 1.7 are. If `|ρ|` in the exponent is replaced by a fixed majorant `σ ≥ |ρ|`, for example `σ = |∂̄χ|` for `|f| ≤ 1`, the formula of 1.5 is linear too. This is the form that we formalize (`exists_norm_jonesSolution_le`; for 1.7, `exists_linearMap_splitting`). [Lean]
3. Introduction (p. 66): "there is no linear operator `f → (f₁, f₂)`" means no continuous linear operator.
4. Theorem 3: `χ` is not assumed to be bounded, but Section 1.1 needs it. Replace `χ` by `max(0, min(1, χ))`; `theorem3` does not assume it. [Lean]
5. Theorem 4, proof: `χ = χ₀χ₁` is `1` only on `U₂ ∩ {|ζ| < R}`, and `∇χ ≠ 0` also where `χ₁` varies in `U₂`; that part is bounded with bounded support. The same in 1.6, where the support of `∂̄χ` is not contained in `T`.
6. Section 1.5: the sentence before the proof introduces `α` as arbitrary and later chooses it; any `α > 0` gives a bounded solution (`exists_norm_jonesSolution_le`). [Lean]
7. Section 2 (p. 77): "`φ_j ∈ H^∞(O \ K)`" should be `H^∞(O \ K_j)`.
8. Lemma 2: "nowhere dense" is not needed: on `S₁ \ K₁` write `φ₁ − h = φ₁ + φ₂ − f₂` (`lemma2`). [Lean]
9. (21): the denominator is `X(x) − x`. In 2.5 (p. 82), `t₀ ∈ [0,b]` should be `t₀ ∈ [x,X]`.
10. (29): the last denominator is `|z₂(t) − z₁(t₀)|²`, and the first one `|z₂(t) − z₁(t₀)|`. Case 2 (p. 84): `Δ(t)` should be `Δ(t₀)`.
11. Section 2.6: `h(x)/(X − x) = 4ε(x)`, not `ε(x)`. Theorem 6: a stray `;` in `A_k⁺ ∩ RD`.
12. Theorem 7 II(b): `S_j ∩ {Re ζ < b}` need not be a graph, since the arc may come back; it is a graph in a small disc around `0`. In the proof `μ` depends on `lim inf Δ/φ₁`, not on the `lim sup`.
13. Section 3.2, proof: "`f_j` extends analytically from `G_j` to `H \ oM_j`" has the indices exchanged for Figure 7, where `oM₂ ⊂ ∂G₁`; it is right for Figure 8. The example at the end of 3.2 has `G₁`, `G₂` exchanged with respect to Figure 8, and a corner at `0`. "`oFDCBo`" should be `oEDCBo`; "`oM₂, oM₂`" (p. 89) should be `oM₁, oM₂`.
14. Section 3.3: in the note after Theorem 8, `ξ_n`, `ξ̄_n` should be `ζ_n`, `ζ̄_n`; "`φ` is the sector" means the angle of the sector; (42) means `O(log(1/|ζ|))`; in (41) finitely many `n`, for which `r_n` may be close to `g(ξ_n) sin φ`, are treated with the positive distance from `B_n` to the sector's sides.
15. The hypothesis "`ρ` vanishes for `|z| > R`" in Theorem 2 is not needed (`theorem2`). [Lean]
16. Section 3.2, proof (p. 88): "`f − f₂` is the analytic continuation of `f₁`" should be `F − f₂`, since `f` is defined only in `G`.
17. Misprints without mathematical content, corrected in the fixed version: Theorem 2 (a) `|ρ| dA`; (13) `q(|ζ|`; Lemma 1 "Then if"; `dq` missing (p. 78); the restriction and a parenthesis in the operator of Lemma 2; `K_j φ_j`; (20) `K_j` for `K_j^x`; `lim_{A_x}`;
    2.5.2 "for any `R > 0`" (it is `k`); `ε(x)` written in two ways, one of them the letter of the Hölder exponent; `φ'(c)` for `φ₁'(c)` (p. 86); "in `Π`" for "in `Π \ S`" (p. 90); `S⁺` for `S₊`; parentheses on pp. 66, 84, 88.
18. Section 3.3 (p. 91): (40) is stated for `C^f`, but (38) has `(1+ζ)C^{f/(1+z)}`. Since `(1+ζ)/((1+z)(z−ζ)) = 1/(z−ζ) − 1/(1+z)`, the terms differ by constants of modulus at most `‖f‖ r_n`, whose sum converges. In (38) the factor `1+z` is taken at the point `ζ`.
19. Lemma 1: the hypothesis that the centre `A` belongs to `K` (or to `∂K`) is not needed (`lemma1`). Section 3.2, Figure 8: when `lim inf (φ₂ − φ₁)/φ₁ > 0` and `φ₁ > 0`, the hypothesis `φ₁ < φ₂` is only needed near `0`, where it follows (`section3_2_splits_of_tangent`). [Lean]

## 3. Simplifications (not used in the formalization, which follows the paper)
All of them were only checked by hand.
1. **Sections 2.4–2.5 without singular integrals, for `C¹` functions.** Integrate by parts: `∫ f z_j'/(z_j−ζ) dt = −∫ f' L_j dt`, where `L_j` is the branch of `log(∓i(z_j − ζ)) ± iπ/2` for the side of the graph on which `ζ` lies. `f' = ±1/h` on two intervals of length `h`, `Im L_j` is bounded and
   `|log|z₁(t)−ζ| − log|z₂(t)−ζ|| ≤ log(1 + h/|t−ξ|)` if `|φ₁−φ₂| ≤ h`. So `|φ₁ˣ + φ₂ˣ|` is bounded by an absolute constant, without the Sokhotski–Plemelj formulas, the kernels `K₁`, `K₂` or the maximum principle. It follows that Theorems 5, 6 and 7 hold for `C¹` functions and arcs.
2. **Lemma 2 with discs.** If the cell is a disc, Lemma 1 can be replaced by the mean value property at the centre. Discs are enough in Theorems 5 and 6.
3. **Lemma 1 for star-shaped cells** follows by dilating the contour, without boundary values. The formalized proof for all Jordan cells integrates over the images of circles under the Riemann map, also without boundary values.
4. **Theorem 7 without the localization theorem**: Theorem 4 holds if the corridor separates the sets only near `0` and the closures have no other common point, by gluing cutoff functions.
5. **Section 3.2 without preseparation**: the scheme of 2.3 can be applied directly to two open sets `G₁`, `G₂` and compact sets `K_j` disjoint from `G_j`.
6. **Section 1.6**: `|ζ − z̄| ≥ c(|ζ| + |z|)` for `z` in the sector gives the bound of `J(ζ)` by scaling, `J(ζ) = J(ζ/|ζ|)/|ζ|`.
7. **Theorem 8 by reflection.** Let `p_m` be the singular parts of `f` at the discs to the right of a line `Re z = e` that passes between two discs, and `R_m(z) = conj(p_m(2e − z̄))`, analytic for `Re z > e`. On the line `p_m + R_m` is real and `p_m − R_m` is imaginary. So `F₊ = f − ∑(p_m − R_m)` has
   `Re F₊ = Re f` and `F₋ = f − ∑(p_m + R_m)` has `Im F₋ = Im f` on the line, and the maximum principle for harmonic functions bounds both in `Re z > e`. By step (a) of the paper `∑R_m` is bounded, because `2e − z̄` is to the left of the line. So `f − ∑p_m` is bounded uniformly in `e`. This replaces (38), (42) and the
   Phragmén–Lindelöf theorem.
8. **The transversal pairs of [HN01]** follow from the computation of Section 1.6 with the reflected point `|z|e`, where `e` is the axis of an exterior cone of `O` at the common point.

## 4. Changes in the formalized proofs
The proofs follow the paper; these are the differences.
1. **Lemma 1**: images of circles under the Riemann map instead of angular boundary values on `∂g`. Their lengths are at most `l(∂g)`, by Carathéodory's theorem (Tau Ceti).
2. **Theorem 8**: contours on vertical lines between the discs instead of `iR` and `∂B_n`, so no boundary values are needed. The rest is the proof of the paper: (38)–(42) and the Phragmén–Lindelöf theorem in a sector.
3. **Section 1.7**: the proof of the bound is ours; the paper refers to [HO06].
4. **Results of [HN01]** (localization, preseparation, transversal pairs): the proofs were written for this project. The transversality is stated with cones instead of tangents of arcs.
5. **Section 2.5, maximum principle**: the set where `|F| ≥ |F(ζ₁)|` is compact and open, a contradiction; no sequence of points is chosen.
6. **Theorems 5 and 6**: instead of a function `ε(x)` with limit `0`, all the admissible quintuples are taken together and `h/(X − x)` is shown to be arbitrarily small among them.
7. **Theorem 7**: the arcs are replaced by graphs near `0` with the localization theorem, in discs instead of half-planes.
