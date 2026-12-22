# rv3: referee report on Section 2 (Defs, M08, M09, M10)
Checked against `literature/2007JAnalyse.pdf`, pp. 77–86 (pages 82 and 83 also as images). Every estimate was recomputed by hand. Numerics: `scratch/rv3/num.py`. Lean checks: `scratch/rv3/T.lean` (compiles without errors).

## Verdicts
| Module | Statements | Proofs | Verdict |
|---|---|---|---|
| Defs (as far as used) | correct | – | accept |
| M08 Cells, NoSplitting | all true, faithful | correct, complete up to small additions | accept, minor changes |
| M09 GraphFunctions | all true, faithful; three superfluous hypotheses | correct; one tactic hint is wrong | accept, minor changes |
| M10 TangentGraphs | all true, faithful | correct; one auxiliary lemma missing | accept, minor changes |

**No blockers and no majors.** I found no counterexample to any statement.

## Findings (all minor)
### M09
1. `limsup_norm_graphCauchy_le`: `hε` is not used, and of `IsHolderC1 φ ε H` only `C¹` and `|φ'| ≤ 1/2` are used (the principal value comes from `Log(w₀(X)) − Log(−w₀(x))`, no Hölder condition). `hx` is only used as `x < X`.
   Fix: replace `(hφ : IsHolderC1 φ ε H) (hε : 0 < ε) (hh : 0 < h) (hx : 2 * h < X - x)` by `(hφ : ContDiff ℝ 1 φ) (hd : ∀ t, |deriv φ t| ≤ 1 / 2) (hh : 0 < h) (hx : x < X)`.
2. `tendsto_graphCauchy_left`: `hx` is only used as `x < X` (so that `z(X) ≠ A` and `f(x) = 0`). Fix: `(hx : x < X)`.
3. `pairKernel_eq`, proof: "`ring` after `field_simp`" does not close the goal: `I² = −1` is needed. This closes it (tested), after `div_sub_div`, `← add_div`, `congr 1`, `simp only [taylorRest, hd, graphPt, graphDeriv]`, `push_cast`, with
   `hd : deriv (fun s ↦ φ₂ s - φ₁ s) t = deriv φ₂ t - deriv φ₁ t`:
   `linear_combination (((deriv φ₁ t : ℝ) : ℂ) * (φ₂ t - φ₂ t₀) - ((deriv φ₂ t : ℝ) : ℂ) * (φ₁ t - φ₁ t₀)) * I_sq`. Fix: put it in the document.
4. `exists_norm_truncated_pairKernel_le`, proof: say that `C = 6HL^ε/ε + 4 + 24 + (2 log(3/2) + 2π + 1)` is chosen before the functions, and that `0 ≤ H` (from `holder` at `s = 0`, `t = 1`) and `0 < L` are derived inside the proof. For `H < 0` or `L ≤ 0` the statement is vacuous.
   In `exists_norm_graphCauchy_sub_le` use `max C₀ 0`, since `norm_le_of_forall_eventually_le` needs `0 ≤ C`.
5. "The logarithm" and the right endpoint `X` are used three times. Fix: state two private lemmas: (i) for `ζ` off the arc above (below) the graph, or `Re ζ ∉ [x,X]`, `∫_x^X z'/(z−ζ) = Log(±i(z(X)−ζ)) − Log(±i(z(x)−ζ))`; (ii) the limit of the Cauchy integral at `X`.
6. `norm_le_of_forall_eventually_le`: for the bounded component quote `TauCeti.frontier_connectedComponentIn_subset_compl` (`TauCeti.Topology.ConnectedComponents`).

### M10
7. A common Hölder exponent is needed for `ψ₁`, `ψ₂`. Fix: add to GraphFunctions
   `theorem IsHolderC1.mono {ε' : ℝ} (hφ : IsHolderC1 φ ε H) (h0 : 0 < ε') (h : ε' ≤ ε) : IsHolderC1 φ ε' (max H 1)`. A complete proof is in `scratch/rv3/T.lean`.
8. Interface with M11 and M12, which apply Theorems 5 and 6 to the graphs over a smaller `(0, b₁]`. `derivWithin` depends on the interval, so a restriction lemma is needed and does not exist. Fix: add (to GraphFunctions)
   `theorem IsHolderFlatAtZero.mono {b' : ℝ} (hφ : IsHolderFlatAtZero φ b) (h0 : 0 < b') (h : b' ≤ b) : IsHolderFlatAtZero φ b'` (`derivWithin_subset` with `uniqueDiffOn_Icc`).
9. `exists_sector_cell`, `exists_square_cell`: a lower bound of `ρ` from an upper bound of the length needs `0 < g.length` (in Lean `ρ = 0` if the length is `0`). Fix: add `theorem Cell.length_pos (g : Cell) : 0 < g.length` to Cells. It follows from `rotundity_pos` (tested in `T.lean`), but it is more natural to prove it first.

### M08
10. `scheme_2_3_2`: `ha` follows from `hdS`, `hKS₁`, `hKS₂` (`hdS.mono (hKS₁ x) (hKS₂ x)`). Also `hK₂` and `hb₂`, and the fields `disjoint`, `isCompact₂`, `tendsto₂` of `IsBadQuintuple`, are not used by the proof of Lemma 2.
   Fix: delete `ha`; keep the others, because they are the definition in the paper (2.3.1, (b)), and say in the docstring that the proof does not use them.
11. `lemma2`: `hC` could be removed in principle (for `C ≤ 0` no quintuple exists). Keep it: the paper uses `C⁻¹`.
12. `hausdorffMeasure_image_eq_eVariationOn`, `≥`: the additivity needs measurable sets. Fix: say that the compact sets `γ([t_{j−1},t_j])` are measurable and pairwise almost disjoint (`measure_iUnion₀` or a finite version).
13. Library names to add: `Φ' ≠ 0` is `TauCeti.deriv_ne_zero_of_injOn` (`TauCeti.Analysis.Complex.Conformal.LocalDegree`); `C[ρ] → 0` at `∞` is `HasCompactSupport.tendsto_cauchyTransform_cobounded` (`TauCeti.Analysis.Complex.Pompeiu.Basic`, for `cobounded ℂ`, so `Metric.cobounded_eq_cocompact` is needed).
14. `rotundity_eq_one_iff`, ⇐: the first lemma is not needed: `μH[1](sphere A r) ≤ 2πr` (Lipschitz image of `[0,2π]`) gives `ρ ≥ 1`, and `rotundity_le_one` gives the other inequality.

## What was checked
* **Defs.** The definitions agree with the paper. The Hölder constant cannot be negative on an interval with more than one point; `b ≤ 0` gives empty graphs and is excluded in Theorems 5 and 6.
* **Cells.** `a = b` and a curve whose end point lies on it (allowed by `InjOn` on `Ico`) are fine: one point has measure `0`. The bound of the length of `Φ(|z| = r)` by the maximum principle, the equality case and the constant `m(1 + 1/ρ) ≤ 2m/ρ` are correct.
  `lemma1`: if `A` is an interior point of `K`, the filter is `⊥` and the limsup is `0` in `ℝ≥0∞` (tested), so the paper's assumption `A ∈ ∂K` can be omitted. If the limsup is `∞` the statement gives `sup = ∞`, which the proof covers. `h` need not be bounded.
* **NoSplitting.** The signs of `h` and the case `z ∈ S₁ \ K₁` are correct. `0 ≤ M` is needed in `exists_norm_le` (`G₁ ∩ G₂ = ∅`). An empty index set `E` contradicts `hd`.
* **(22)–(23)**: proved in Lean and tested numerically (error `2e-15`). It is false at `t = t₀`, so `ht` is needed.
* **Lower estimate at `A`**: constant `3/(4π)` for I and III; the limit at `A` and the lower bound hold numerically for `h` from `1e-1` to `1e-6`.
* **Sokhotski–Plemelj**: the signs `+πi f(t₀)` above and `−πi f(t₀)` below agree with the numerics, also near the end points.
* **Truncated integrals**: (24) `6HL^ε/ε`; (26) `≤ 4`; I `≤ 24` (the paper has `40`); II with `D ≤ h`, `y|log y| ≤ e⁻¹`. The cases `δ > D`, `δ > t₀ − x`, `t₀ = x` and `t₀ = X` are right. Largest value in 400 random tests: `3.14`. The order of the quantifiers of `C` is right.
* **Maximum principle**: `0 ≤ C` is needed (`K = ∅`, `F = 0`).
* **M10**: perimeter `6x(k + √(1+k²))`, distance `≥ min(2x, kx/(2√(1+k²)))`; the rotundity is positive for every `k > 0` and does not depend on `x`. Square: `ρ ≥ π/4`.
  Theorem 5: `2h < X − x ⟺ 4ε(x) < 1`. Theorem 6: `h/(X−x) = 4ε(x)`, `2h < X − x ⟺ ε(x) < 1/8`, the square lies in `A_k⁺`. `0 ∉ O`, `0 < b`, `0 < k` are used.
* **Library**: the names cited in M08–M10 exist. `Jordan/Approach.lean` was read, not run: `exists_homeomorph_closedBall_closure_of_isJordanCurve_frontier` has exactly the form that M08 needs; its build has not finished (empty log).

## NOTEBOOK candidates (Section 2, against the PDF)
Confirmed: (29) `z₂(t) − z₁(t)` should be `z₂(t) − z₁(t₀)`; 2.5.1 Case 2 `Δ(t)` should be `Δ(t₀)`; 2.6 `h/(X−x) = 4ε(x)`; the stray `;` in Theorem 6; `H^∞(O \ K)` in the introduction of Section 2 should be `H^∞(O \ K_j)`; "nowhere dense" is not needed.
New, harmless: (21) prints `h(x)/(x − X(x))`; it should be `h(x)/(X(x) − x)`. In 2.5, `t₀ ∈ [0,b]` should be `t₀ ∈ [x,X]`.
`blueprint/README.md` refers to `NOTEBOOK.md`, which does not exist yet.
