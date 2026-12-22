# M01 Basic, Aronszajn
**IsHInf**: `mono`, `congr` (`DifferentiableOn.congr`), `add`, `sub` clear. **isHInf_of_ae_bound**: if `‖f z₀‖ > M`, by continuity it is so on a ball in `U`, of positive measure.
**IsFlatAtZero.mono, IsHolderFlatAtZero.mono**: `derivWithin_subset` with `uniqueDiffOn_Icc`: `derivWithin φ [0,b'] = derivWithin φ [0,b]` on `[0,b']`.
**Relatively closed**: `S = O ∩ F` gives `O \ S = O ∩ Fᶜ`. Conversely if `S ⊆ O`, `O \ S` open, take `F = (O \ S)ᶜ`. (`hO` is used in the direction ⇒.)
**isBSPair_iff_splitsBoundedly**: `(O \ S₁) ∩ (O \ S₂) = O \ (S₁ ∪ S₂)`. **symm**: exchange `f₁`, `f₂`.
**isBSPair_diff_inter_iff**: with `s = S₁ ∩ S₂`: `(O \ s) \ ((S₁ \ s) ∪ (S₂ \ s)) = O \ (S₁ ∪ S₂)` and `(O \ s) \ (S_j \ s) = O \ S_j`. Rewrite the sets.
**isBSPair_image_iff**: `φ(S_j) ⊆ O'`, and `φ` maps `O \ T` onto `O' \ φ(T)` for `T ⊆ O` (injective). If `f ∈ H^∞(O \ S)` then `f ∘ ψ ∈ H^∞(O' \ φ(S))`; split and compose with `φ`. The other direction is the same with
`(ψ, φ)`, `S_j = ψ(φ(S_j))`: prove one implication as a private lemma and use it twice. No openness is needed (composition of `DifferentiableOn`).
**isBSPair_neg_conj_image_iff**: put `c z = -z̄`, an involution. For `f` on `O`, `f*(z) = conj (f (c z))` is holomorphic on `c(U)` for `U` open (`DifferentiableOn` on open sets, `DifferentiableAt.conj_conj` or
the analogous lemma of Mathlib composed with `z ↦ -z`). No openness is needed: for any set `U`, if `f` is `DifferentiableOn ℂ` on `U`, then `f*` is so on `c(U)` (proved: `reflect` in `scratch/rv1/Red2.lean`). Split `f*` and transform back. One implication as a private lemma for all `O`, then apply it to the images.

**theorem1** (Aronszajn). Tau Ceti has the additive Cousin problem: `TauCeti.exists_differentiableOn_sub_eq_of_cocycle` (`TauCeti.Analysis.Complex.Cousin`). Cover `W = (O \ S₁) ∪ (O \ S₂)` by the two open sets `U_1 = O \ S₁`,
`U_2 = O \ S₂` (index `Bool` or `Fin 2`), with the cocycle `g₁₂ = f`, `g₂₁ = -f`, `g_jj = 0` on `U₁ ∩ U₂ = O \ (S₁ ∪ S₂)`. The theorem gives `h_j` holomorphic on `U_j` with `h₁ - h₂ = ± f` on the intersection; `f₁ = ±h₁`, `f₂ = ∓h₂`.

## Implementation notes
`Aronszajn.lean` imports `Basic.lean` (non-public) for `IsRelClosed.isOpen_diff`. The reflection lemma is the private `differentiableOn_reflect`.
`Basic.lean` also has the closure properties of relatively closed sets used in M02 and M07: `IsRelClosed.union`, `IsRelClosed.inter` (with a closed set), `IsRelClosed.diff` (of an open set).
