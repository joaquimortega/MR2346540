# Blueprint: Uniform estimates in the Poincaré–Aronszajn theorem (MR2346540)

Paper: V. P. Havin, A. H. Nersessian, J. Ortega-Cerdà, J. Anal. Math. 101 (2007), 65–93. `literature/2007JAnalyse.pdf` is authoritative, `literature/bounded4.tex` is the version before copy-editing.
Lean `v4.37.0-rc2`, Mathlib `a7bad5ae`, Tau Ceti `b1f62893`, AnalysisToolkit `v0.2.0`. Namespace `SepSing`.

## 1. Scope
All the numbered results (Theorems 1–8, Lemmas 1–2, Examples 1–3), Sections 1.1, 1.5, 1.6, 1.7, 2.1–2.6, 3.1–3.3, and the results that the paper quotes and uses or states precisely: Theorem 1 (Aronszajn),
Theorem 2 (Berndtsson; by the formula of Jones, as in 1.5), Section 1.7 (the paper refers to [HO06] for the proof), and from [HN01]: compact disjoint sets, sets at a positive distance, removal of `S₁ ∩ S₂`, conformal
invariance, the localization theorem, the preseparation (Corollary 3.3), the transversal pairs (Figure 6), the Poincaré pair; Polyakov's splitting.
Not formalized: the remark of the introduction that in the Poincaré situation there is no (continuous) linear splitting operator ([MH71]); it is an aside and is not used. General results of [Hav04] that the paper only mentions.

## 2. Route
The formalized proofs are the ones of the paper. Changes, with their reasons:
* Lemma 1: the paper uses angular boundary values of `h ∈ H^∞(g)` on `∂g`; we integrate over the images `Φ(|z| = r)` of circles under the Riemann map (Carathéodory's theorem from Tau Ceti) and let `r → 1`.
* Theorem 8: the paper integrates boundary values over `iR` and `∂B_n`; we integrate over lines `Re z = e_n` that pass between the discs, `e_n → 0`. The estimates (a), (42), Phragmén–Lindelöf and (b) are those of the paper.
* Section 1.5: the exponent has a majorant `σ ≥ |ρ|`, so the formula is linear in `ρ` for a fixed `σ`; `σ = |ρ|` is the paper.
* Section 1.6: `z̄` is replaced by a general reflected point `s(z)` and `1/|ζ − z̄|` by its bound `1/(c(|ζ|+|z|))`, so that the same estimates (10)–(13) give the transversal pairs of [HN01].
* Corrections of mistakes: see `NOTEBOOK.md` and the modules M06, M14.
Shorter proofs that we found are only described in `NOTEBOOK.md`.

## 3. Modules
| Module | File | Content | Depends |
|---|---|---|---|
| – | Defs | definitions | – |
| M01 | Basic, Aronszajn | first properties; Theorem 1 | – |
| M02 | Localization | Vitushkin operator, preseparation, localization theorem | M01 |
| M03 | Reduction | Section 1.1 | M01 |
| M04 | Carleson, Jones | Theorem 2, Section 1.5 | – |
| M05 | Corridor, SeparatedByGraphs | Sections 1.3, 1.4, Theorems 3, 4 | M03, M04 |
| M06 | CorridorSolution, CorridorSolution/{Defs, Density, Slices, Estimates} | Section 1.7, with the linear splitting operator | M02, M03, M05 |
| M07 | SectorSolution, Transversal | Section 1.6; transversal pairs of [HN01] | M02, M03, M05 |
| M08 | Cells, NoSplitting | Sections 2.1–2.3, Lemmas 1, 2 | M01 |
| M09 | GraphFunctions, GraphFunctions/{Basic, Kernels} | Sections 2.4, 2.5 | – |
| M10 | TangentGraphs | Theorems 5, 6 | M08, M09 |
| M11 | Arcs | Theorem 7 | M02, M05, M10 |
| M12 | JordanDomains | Section 3.2 | M02, M05, M10, M11 |
| M13 | Discs, Discs/{Basic, Cauchy} | Section 3.3, Theorem 8 | M01 |
| M14 | Poincare, Errata | the Poincaré pair; statements false as printed | M01, M02, M10 |

The statement in the Lean file is the binding one; the proofs are in `Mxx_*.md`.
Conventions: a function on a subset of `ℂ` is a function `ℂ → ℂ`; `H^∞(U)` is `IsHInf f U`; `ℂ⁺` is `upperHalfPlaneSet`; `|∇χ| = ‖fderiv ℝ χ‖ = 2|∂̄χ|` for real `χ`.
