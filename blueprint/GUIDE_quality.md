# Guide for the quality pass (criteria of Tau Ceti)
The formalization is complete; the pass improves the code without changing what is proved. Work only on the files of your group, in your own worktree and branch, starting at the tag `impl-complete`.

* **Q1, library duplicates.** For each general lemma (not about the objects of the paper) search Mathlib, Tau Ceti (`.lake/packages/TauCeti`) and the toolkit (`/data/lean/papers-lean/toolkit-releases/v0.2.0/INDEX.md`): by keyword, and `exact?` in a scratch file for one statement at a time. Replace duplicates.
* **Q2, project duplicates.** `grep` the whole library for private lemmas or repeated inline arguments that exist elsewhere. Inside your group keep one public copy, with a docstring, in the lowest file. If the other copy is in another group, do not touch it: list it in your report.
* **Q3, hypotheses and imports.** Remove unused or redundant hypotheses and instances (also those hidden as `_h`, or used only artificially to silence a linter), and imports that are not needed. Prefer implicit arguments when they are determined.
* **Q4, proofs.** Split declarations over 80 lines when there is a natural lemma; shorten clumsy proofs (`simpa`, `gcongr`, `positivity`, `fun_prop`, term mode where clear); no non-terminal `simp` without `only` (try `set_option linter.flexible true` in a scratch copy, never in the library).
* **Q5, names and docstrings.** Mathlib names; every public declaration has a docstring that states the result; module docstrings describe the final content and name the main results. English, plain and precise, with the numbering of the paper.
* **Q6, blueprint.** The module document agrees with the final code: names exist, the implementation notes are right.

Fixed: the statements, names and docstrings of the theorems in `comparator/config.json`, and `Defs.lean`. A public helper may change its name or statement only if no file of another group uses it.
Never `sorry`, axioms, `native_decide`, `set_option`, `nolint`, `maxHeartbeats`. Lines ≤ 100, files ≤ 1500 lines. Rules on builds, locks and commits: `GUIDE_impl.md` (build by module name to see the linter warnings).
At the end: build your modules and those that import them, `python3 scripts/check_statements.py impl-complete .`, and `#lint` for your modules in a scratch file. Write `blueprint/qp_<group>.md` (Q1–Q6 for your files: what changed, what was checked and kept, what was not checked; a table of changed public declarations), commit, and report briefly.
