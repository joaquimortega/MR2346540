# M02 Localization (results of [HN01] used by the paper)
Write `C[ρ] = TauCeti.cauchyTransform ρ`. It solves `∂̄ C[ρ] = ρ` weakly for integrable `ρ` (toolkit `isWeakDbarSol_cauchyTransform`) and is continuous for bounded `ρ` with bounded support
(`TauCeti.continuous_cauchyTransform_of_norm_le`).

**exists_norm_cauchyTransform_le.** For a.e. bounds change `ρ` on a null set (the integral does not see it). `|C[ρ](w)| ≤ (M/π) ∫_{|z| ≤ R} dA/|w - z|`. For `|w| ≤ 2R` the toolkit bound
`norm_cauchyTransform_le_of_support_subset` gives `2M(R + 2R)`; for `|w| > 2R`, `|w - z| ≥ R` and the integral is `≤ πR²/R`. (If `R ≤ 0` the support is a null set and `C[ρ] = 0`.) Alternatively
`TauCeti.setLIntegral_enorm_sub_inv_le`.

**exists_preseparation (Vitushkin operator).** Put `f̃ = f` on `O \ S` and `0` elsewhere (a bounded measurable function: `f` is continuous on the open set `O \ S`), `ρ = f̃ · dbar(cplx κ)`, bounded with compact support, and
`T = κ f̃ - C[ρ]`, `r = (1 - κ) f̃ + C[ρ]`. Clearly `T + r = f̃`, both are bounded.
* On `O \ S`: `κ f` solves `∂̄(κf) = f ∂̄κ` (`κ f` is `C¹` there, `isWeakDbarSol_of_contDiffOn`, `dbar_mul`), so `T` and `r` are weak solutions of `∂̄ = 0`, and continuous: holomorphic by
  `IsWeakDbarSol.differentiableOn`.
* On the open set `(tsupport κ)ᶜ`: `T = -C[ρ]` and `ρ = 0` there: holomorphic by the same lemma (`.congr`). The union of two open sets: `DifferentiableOn` on a union of open sets is local.
* On `O ∩ interior {κ = 1}`: `r = C[ρ]`, `ρ = 0` there (`κ` is locally constant, `dbar_const`/`dbar_congr`): holomorphic.
  Finally `O \ (S \ interior {κ=1}) = (O \ S) ∪ (O ∩ interior {κ = 1})`; `O \ S` is open by `IsRelClosed.isOpen_diff`.

**isBSPair_of_dist_pos.** `S₁` bounded, so `Clos S₁` is compact and disjoint from the closed set `{z : infDist z S₁ ≥ d/2}`; `IsCompact.exists_contDiff_cutoff`
(`TauCeti.Analysis.Calculus.BumpFunction.Cutoff`): there is a smooth `κ` with compact support, `κ = 1` near `Clos S₁` and `tsupport κ ⊆ {infDist · S₁ < d/2}`, which does not meet `S₂`. (`S₁ = ∅`: `f = 0 + f`.) Preseparation for `S = S₁ ∪ S₂`:
`T ∈ H^∞(O \ (S ∩ tsupport κ))`, and `S ∩ tsupport κ ⊆ S₁`, so `T ∈ H^∞(O \ S₁)`; `S \ interior{κ=1} ⊆ S₂`, so `r ∈ H^∞(O \ S₂)`. The union of two relatively closed sets is relatively closed.
Useful private form: *if `κ` is smooth with compact support, `S₁ ⊆ interior {κ = 1}`, `tsupport κ ∩ S₂ = ∅`, then bs-pair*.

**isBSPair_of_isCompact**: disjoint compact sets are at a positive distance (`Disjoint.exists_thickenings`); `O = univ`.

**IsBSPair.inter.** Let `f ∈ H^∞(O \ ((S₁ ∪ S₂) ∩ v))`. Restrict to `O \ (S₁ ∪ S₂)` and split: `f = f₁ + f₂`, `f_j ∈ H^∞(O \ S_j)`. Define `F₁ = f₁` on `O \ S₁` and `F₁ = f - f₂` on `S₁ \ v`. On the open set
`W₁ = (O \ ((S₁ ∪ S₂) ∩ v)) \ S₂ ⊇ S₁ \ v` (as `S₁ ∩ S₂ = ∅`) the function `f - f₂` is holomorphic and bounded, and it agrees with `f₁` on `W₁ \ S₁ = O \ (S₁ ∪ S₂)`. So `F₁ ∈ H^∞(O \ (S₁ ∩ v))`. In the same way
`F₂ = f₂` on `O \ S₂`, `f - f₁` on `S₂ \ v`. The sum is `f` on `O \ ((S₁∪S₂)∩v)`: check on `O \ S`, on `S₁ \ v` (`F₂ = f₂` there) and on `S₂ \ v`.

**isBSPair_inter_iff.** ⇐ is `inter`. ⇒: `k = Clos S₁ ∩ Clos S₂` is compact (`Clos S₁` is). Take `κ` (`IsCompact.exists_contDiff_cutoff`) smooth with compact support, `κ = 1` near `k`, `tsupport κ ⊆ interior v`. Preseparation: `f = T + r`.
`T ∈ H^∞(O \ (S ∩ tsupport κ)) ⊆ H^∞(O \ ((S₁ ∩ v) ∪ (S₂ ∩ v)))`: split by hypothesis, the parts are in `H^∞(O \ (S_j ∩ v)) ⊆ H^∞(O \ S_j)`.
`r ∈ H^∞(O \ (S₁' ∪ S₂'))`, `S_j' = S_j \ interior{κ = 1}`: relatively closed, `Clos S₁' ∩ Clos S₂' ⊆ k \ interior{κ=1} = ∅`, `Clos S₁'` is compact and `Clos S₂'` closed, so the distance is positive: `isBSPair_of_dist_pos`. Add the splittings.

## Implementation notes
* `exists_norm_cauchyTransform_le`: `R` is replaced by `max R 1`, so the case `R ≤ 0` needs no separate argument.
* `exists_preseparation`: on `O \ S` only `T` is treated by the weak equation; `r = f - T` there is then holomorphic.
* Private helpers in `Localization.lean`: `cauchyTransform_data` (continuity, bound, weak equation and holomorphy of `C[ρ]` where `ρ = 0`), `isBSPair_of_cutoff` (the private form above), `isHInf_piecewise` (one summand of `IsBSPair.inter`), `exists_pos_forall_le_dist` (positive distance).
