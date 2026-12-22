# Checking the main results with comparator

[comparator](https://github.com/leanprover/comparator) (`lake comparator`) checks for every theorem of `config.json` that it is
stated in `SepSingSolution` exactly as in `SepSingChallenge`, with the same definitions, that it uses no axioms beyond `propext`,
`Quot.sound` and `Classical.choice`, and that the Lean kernel accepts it.

| File | Role |
|---|---|
| `../SepSingChallenge.lean` | **The self-contained file with the main results**: imports only `Mathlib`, contains the definitions (copied from the project, AnalysisToolkit and Tau Ceti) and the main statements with `sorry`. Generated. |
| `../SepSingSolution.lean` | Imports the project. Generated. |
| `challenge.json` | The list of theorems, input of `../scripts/make_challenge.py`. |
| `config.json`, `last_run.log` | Configuration (generated) and log of the last run. |

```sh
python3 scripts/make_challenge.py comparator/challenge.json
COMPARATOR_BWRAP=$PWD/scripts/bwrap-pkgs lake comparator --config comparator/config.json
```

`lake comparator` needs `bubblewrap`. The wrapper `scripts/bwrap-pkgs` is only needed when `.lake/packages` has symlinks to directories outside the project.
