# Verification records

The release was checked on 16 December 2026 with Lean 4.36.0 for x86-64 Linux, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. [The manifest](../lake-manifest.json) pins Mathlib and its dependencies. A new project directory used cached dependencies and contained no build products from this project.

## Build and audit

| Command | Record | Check |
| --- | --- | --- |
| `lake --wfail build` | [build.log](../build.log) | The build compiles 277 local modules. Lake's 7,025 jobs include dependencies. |
| `lake env lean Audit.lean` | [audit.log](../audit.log) | The audit inspects all 7,782 declarations from those modules, including 5,085 theorem declarations. Both totals include generated declarations. It then prints the dependencies of 117 selected results. |
| `lake env lean -DwarningAsError=true ExamplesGroup.lean` | [group tests](ExamplesGroup.txt) | Two fixed tag signatures, a small cyclic table and two ranks |
| `lake env lean -DwarningAsError=true ExamplesVerifier.lean` | [verifier tests](ExamplesVerifier.txt) | Acceptance, an incorrect linear combination and nonzero padding |
| `lake env lean -DwarningAsError=true ExamplesGraph.lean` | [graph tests](ExamplesGraph.txt) | Two orders of a graph refutation and an isomorphic control |

The complete audit rejects both a new axiom in the library and a transitive dependency outside `propext`, `Classical.choice` and `Quot.sound`. It uses the defining module of each declaration, so a private declaration is covered even if its name does not start with the project namespace. The examples are separate checks. They are never imported by a library proof.

## Replays

| Command | Record | Scope |
| --- | --- | --- |
| `lake env leanchecker --fresh -v Proof` | [fresh.txt](fresh.txt) | Replay from an empty environment including the import closure |
| `lake env python3 replay.py leanchecker-paranoid --jobs 3` | [paranoid.txt](paranoid.txt) | 276 individual modules |
| `lake env python3 replay.py /path/to/lean4lean --jobs 4` | [lean4lean.txt](lean4lean.txt) | 276 individual modules checked by a second implementation |

Each replay log ends with the command's exit status. The individual checks launch one process for each module with its compiled imports available. The 276 modules comprise [PersistentTrace](../PersistentTrace.lean) and 275 files under `Proof/`. The remaining module [Proof](../Proof.lean) contains imports only. The two checkers use their own conventions for counting declarations. The project totals above come from the Lean environment audit.

The optional [lean4lean checkout](https://github.com/digama0/lean4lean/tree/932afa1419f8c9f21717cb01578cdd4d709df6be) was built separately with `lake build lean4lean`. Its executable is unnecessary for the Lean build, the examples or the full replay with Lean's own kernel.

## Reproducing the checks

From the directory that contains [check.py](../check.py), run `python3 check.py --hashes`. Add `--fresh` for the full replay. To check the distributed files and the local import graph alone, run `python3 check.py --hashes --sources-only`. See [the setup instructions](../README.md) for the dependency cache.

The logs describe one run. Durations and scheduling may differ. The checks establish the Lean statements for the definitions in the supplement. [The guide](../Guide.md) explains how to compare those definitions, quantifiers and bounds with the mathematical text.
