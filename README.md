# CountingGroupWL

Lean 4 proofs for *A Tight Dimension Bound for Counting Weisfeiler–Leman on Finite Groups*, by Minyu Chen and Guoqiang Li.

[Theorem index](lean/Guide.md) · [Main theorems](lean/Proof/Paper.lean) · [Build instructions](lean/README.md) · [Verification records](lean/verification/README.md)

## Reading the results

Start with [`Paper.class_two` and `Paper.all_fields`](lean/Proof/Paper.lean) in the `PersistentTrace` namespace.

* `Paper.class_two` fixes an odd prime and produces arbitrarily large pairs of class-two groups of that exponent. The same pair witnesses the counting lower bound and the separation by a test on one table.
* `Paper.all_fields` chooses the solvable groups and their graphs before the choice of coefficient field and variable order. See [the theorem index](lean/Guide.md) for the proof systems, size measures and quantifiers.

The [group](lean/ExamplesGroup.lean), [graph](lean/ExamplesGraph.lean) and [proof verifier](lean/ExamplesVerifier.lean) examples give small executable tests.

## Checking the proofs

Use the pinned Lean and Mathlib versions (4.36.0) and Python 3. From the repository root, run

```sh
cd lean
lake exe cache get
python3 check.py --hashes --fresh
```

This checks the file hashes and imports, builds the library, audits axiom dependencies, runs the examples and replays the import closure in the Lean kernel. The first run needs the dependencies or access to fetch them. See [the Lean README](lean/README.md) for individual commands and independent checks.

For a quick check of the distributed files and import graph alone, run `python3 lean/check.py --hashes --sources-only` from the repository root. This command does not invoke Lean.
