# M03 Reduction (Section 1.1)
Rademacher: `LocallyLipschitzOn.ae_differentiableAt_of_mem` (`TauCeti.Analysis.Calculus.Rademacher`, compiled): use it here, in M05 and in M07.
**locallyLipschitzOn_mul_real.** Near `x ∈ S` both functions are Lipschitz and bounded on `S ∩ U`: `|uv(a) − uv(b)| ≤ |u(a)||v(a)−v(b)| + |v(b)||u(a)−u(b)|`. (`LocallyLipschitzOn.mul` of Mathlib is about the group operation.)

**isWeakDbarSol_dbar_of_locallyLipschitzOn.** Local integrability: `u` is continuous on `O`; `‖fderiv ℝ u‖ ≤ K` on a ball where `u` is `K`-Lipschitz (`norm_fderiv_le_of_lipschitzOn`), measurability of `dbar u`: `measurable_fderiv_apply_const`
(holds for every function). For a test function `α` with compact support `Q ⊆ O` we need `∫ u ∂̄α = -∫ dbar u · α`. Take `Q' = cthickening r Q ⊆ O` compact (`IsCompact.exists_cthickening_subset_open`); `u` is Lipschitz on `Q'` (`LocallyLipschitzOn.exists_lipschitzOnWith_of_compact`, Mathlib);
extend `Re u`, `Im u` from `Q'` to `ℂ` by `LipschitzOnWith.extend_real`. The extensions agree with `u` near every point of `Q`, so the derivatives agree there. Mathlib `LipschitzWith.integral_lineDeriv_mul_eq` gives `∫ (∂_e v) α = -∫ v ∂_e α` for
`e = 1, i`; combine with `½(∂_x + i∂_y)`; `lineDeriv` is `fderiv` applied to `e` at points of differentiability, that is a.e.

**two_mul_norm_dbar_cplx**: `dbar(cplx χ) = ½(∂_x χ + i ∂_y χ)` for all `z` (`fderiv_cplx`), and `‖L‖ = |(L 1, L i)|` for `L : ℂ →L[ℝ] ℝ`.

**isBSPair_of_exists_bounded_solution.** Let `f ∈ H^∞(O \ S)`, `u` the bounded solution. Off `O \ S` the values of `f` are arbitrary, but `∂̄χ = 0` on the open sets `O ∩ U_j`, so `f ∂̄χ` is supported off `S`; put `f̃ = f` on `O \ S`, `0` elsewhere;
`f ∂̄χ = f̃ ∂̄χ` on `O`. `f₂ = f̃ χ - u`, `f₁ = f̃ (1 - χ) + u`.
On `O \ S`: `∂̄(fχ) = f ∂̄χ` weakly: `isWeakDbarSol_dbar_of_locallyLipschitzOn` for `cplx χ`, then toolkit `IsWeakDbarSol.mul_of_differentiableOn` with `H = f`, so `∂̄f₂ = 0` weakly there. On `O ∩ U₁` (open, contains `S₁`): `f̃χ = 0`, `∂̄χ = 0`, so `f₂ = -u`, `∂̄u = 0`.
Hence `∂̄f₂ = 0` on `O \ S₂ = (O \ S) ∪ ((O ∩ U₁) \ S₂)` — glue two weak equations on open sets with a partition of unity of the test function, or apply Weyl's lemma on both sets and glue the holomorphic representatives:
they agree a.e. on the overlap, so everywhere by continuity. In the same way `∂̄f₁ = 0` on `O \ S₁`, using `1 - χ = 0` on `U₂`. Weyl's lemma (`IsWeakDbarSol.exists_differentiableOn_ae_eq`) gives holomorphic `F_j = f_j` a.e. on `O \ S_j`, bounded a.e.,
so bounded (`isHInf_of_ae_bound`); `F₁ + F₂ = f` a.e. on `O \ S`, so everywhere by continuity. (The paper has `u` continuous; with Weyl's lemma this is not needed.)

## Implementation notes
* `measurable_dbar` (`∂̄u` is measurable for every `u`) is public, used in M07.
* `locallyLipschitzOn_mul_real` is proved by composing `(u, v)` with multiplication (locally Lipschitz because it is `C¹`), through `locallyLipschitzOn_iff_restrict`; the estimate above is the same argument.
* The equation for `f₁` is obtained on `O \ S` as `∂̄f - ∂̄f₂ = 0`, since `f₁ = f̃ - f₂`.
* The two equations are glued through the holomorphic representatives of Weyl's lemma (private `exists_differentiableOn_ae_eq_union`).
* The identity `f ∂̄χ = f̃ ∂̄χ` on `O` is not needed: the equation for `fχ` is written on `O \ S`, and near `S₁`, `S₂` one only uses `∂̄χ = 0`.
