# The Bugs Between the Lines — native Veil

The [Quint originals](../quint/README.md) model three bugs from Python. Each Veil file keeps the broken and repaired behavior in one model; a Boolean parameter selects which version to run.

| Start here | What changes in the repair |
| --- | --- |
| [Ticket](Demos/Ticket.lean) | A lost reply still triggers a retry, but the service deduplicates the write. |
| [Cache](Demos/Cache.lean) | Both workers can still miss; atomic install-or-reuse makes both return the same lock. |
| [DDP](Demos/DDP.lean) | The short rank shadows the remaining collective instead of exiting immediately. |

Open this **`veil/` directory** in VS Code (Remote SSH works) with the Lean 4 extension. It is the Lake project root. With Elan installed, run `lake build` here once to fetch/build Veil. The optional Veil Verifier extension isn't needed for these interpreted checks.

Start in `Ticket.lean`: read `safety`, then `after_init` and the three actions. Put the cursor on `#simulate` or `#model_check` to see the result in Lean InfoView. Broken runs intentionally report violations as information. To run just that file from the terminal:

```sh
lake env lean Demos/Ticket.lean
```

`#simulate` samples bounded executions; `#model_check interpreted` explores reachable states and stops at the first violation, or exhausts the reachable state space. Unlike the Quint originals, these models omit explicit idle self-loops; those do not change which states are reachable, but the simulations may stop earlier. The checks cover the models, not the Python programs. The DDP check is a safety check, not a progress guarantee.
