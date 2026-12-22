# M03 Reduction (Section 1.1)
**ae_differentiableAt_of_locallyLipschitzOn.** Cover `O` by countably many balls `B` with `u` Lipschitz on `B` (`LocallyLipschitzOn` on an open set gives a ball; second countable: Lindelöf). On each ball
`LipschitzOnWith.ae_differentiableWithinAt_of_mem` (Mathlib, Rademacher), and `differentiableWithinAt` on an open set is `differentiableAt`.

**isWeakDbarSol_dbar_of_locallyLipschitzOn.** Local integrability: `u` is continuous on `O`; `‖fderiv ℝ u‖ ≤ K` on a ball where `u` is `K`-Lipschitz (`norm_fderiv_le_of_lipschitzOn`), measurability of `dbar u`: `measurable_fderiv_apply_const`
(holds for every function). For a test function `α` with compact support `Q ⊆ O` we need `∫ u ∂̄α = -∫ dbar u · α`. Take a smooth cutoff `θ` with compact support in `O`, `θ = 1` near `Q`; `v = θ u` (zero off `O`) is Lipschitz on
`ℂ` with compact support, it equals `u` near `Q`. Mathlib `LipschitzWith.integral_lineDeriv_mul_eq` gives `∫ (∂_e v) α = -∫ v ∂_e α` for real functions and `e = 1, i`; apply it to real and imaginary parts, combine with `½(∂_x + i∂_y)`;
`lineDeriv` is `fderiv` applied to `e` at points of differentiability, that is a.e. (For the Lipschitz constant of `θu`: a locally Lipschitz function with compact support is Lipschitz; or cover `Q` by finitely many balls with a
smooth partition of unity, `α = ∑ θ_i α`, and extend `u` from each ball by `LipschitzOnWith.extend_real`.)

**two_mul_norm_dbar_cplx**: `dbar(cplx χ) = ½(∂_x χ + i ∂_y χ)` for all `z` (`fderiv_cplx`), and `‖L‖ = |(L 1, L i)|` for `L : ℂ →L[ℝ] ℝ`.

**isBSPair_of_exists_bounded_solution.** Let `f ∈ H^∞(O \ S)`, `u` the bounded solution. Off `O \ S` the values of `f` are arbitrary, but `∂̄χ = 0` on the open sets `O ∩ U_j`, so `f ∂̄χ` is supported off `S`; put `f̃ = f` on `O \ S`, `0` elsewhere;
`f ∂̄χ = f̃ ∂̄χ` on `O`. `f₂ = f̃ χ - u`, `f₁ = f̃ (1 - χ) + u`.
On `O \ S`: `f χ` is locally Lipschitz, `∂̄(fχ) = f ∂̄χ` a.e. (`isWeakDbarSol_dbar_of_locallyLipschitzOn`, `dbar_mul` at points of differentiability), so `∂̄f₂ = 0` weakly there. On `O ∩ U₁` (open, contains `S₁`): `f̃χ = 0`, `∂̄χ = 0`, so `f₂ = -u`, `∂̄u = 0`.
Hence `∂̄f₂ = 0` on `O \ S₂ = (O \ S) ∪ ((O ∩ U₁) \ S₂)` — glue two weak equations on open sets with a partition of unity of the test function, or apply Weyl's lemma on both sets and glue the holomorphic representatives:
they agree a.e. on the overlap, so everywhere by continuity. In the same way `∂̄f₁ = 0` on `O \ S₁`, using `1 - χ = 0` on `U₂`. Weyl's lemma (`IsWeakDbarSol.exists_differentiableOn_ae_eq`) gives holomorphic `F_j = f_j` a.e. on `O \ S_j`, bounded a.e.,
so bounded (`isHInf_of_ae_bound`); `F₁ + F₂ = f` a.e. on `O \ S`, so everywhere by continuity. (The paper has `u` continuous; with Weyl's lemma this is not needed.)
