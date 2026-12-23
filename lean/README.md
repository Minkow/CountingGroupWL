# A Tight Dimension Bound for Counting Weisfeiler–Leman on Finite Groups

Lean 4 supplement. Start with [the two instance theorems](Proof/Paper.lean) and the [guide by theorem number](Guide.md). The library contains 277 modules. The examples are small regression tests that run independently of the large existence proofs.

## Reproduce the checks

Use the pinned Lean toolchain in [lean-toolchain](lean-toolchain) and the dependency revisions in [lake-manifest.json](lake-manifest.json). Lean and Mathlib are both at 4.36.0. The commands below run from this directory. A first build needs access to the dependencies or an existing local copy of them.

```sh
lake exe cache get
lake --wfail build
lake env lean -DwarningAsError=true Audit.lean
```

The cache command fetches compiled Mathlib dependencies and may be omitted if these are available. The project sources are included. The build creates local artifacts under `.lake/`. The default build includes [Proof.lean](Proof.lean), which imports the entire library. Importing only [PersistentTrace.lean](PersistentTrace.lean) loads the initial algebraic lemmas.

Python 3 users can run `python3 check.py --hashes` for a single check of the distribution, import graph, build, axiom audit and examples. `python3 check.py --hashes --sources-only` needs no Lean installation. The hashes cover the distributed files other than the manifest itself. Omit `--hashes` when working on an edited copy.

## Inspect the statements

```lean
import Proof
open PersistentTrace

#check Radius.eight
#check Paper.class_two
#print Paper.ClassPair
#check Paper.all_fields
#print Paper.SolvablePair
#check Logic.ordinary_separation
#check Native.enumeration
#print axioms PersistentTrace.Paper.all_fields
```

For each odd prime, `Paper.class_two` takes a minimum order, a logical budget and a polynomial comparison. It supplies one pair of groups. The pair agrees on every counting sentence within the budget, and every listing gives opposite answers to the same table test. The proof bounds concern those groups as well. In `Paper.all_fields` a single solvable pair and its port graphs work for all coefficient fields. Both results fix their inputs before the proof field and order. They use fields in Lean's `Type`, including the rationals and all finite prime fields. The lower bounds in [Headline](Proof/Headline.lean) and [Results](Proof/Results.lean) are also universe-polymorphic.

For verification costs, follow `Resources.ForTables` and `Resources.ForGraphs` in [Direct](Proof/Direct.lean). The tests use the public equations computed from multiplication or adjacency. Every line and every multiplier has the same variable order. `Separation.Gap` compares each accepted file at the specified width and line limit with the sparse expansion of that same file. It also gives a lower bound for every sparse proof, of any length. It allows any exact public list within the public size bound.

## Three executable examples

```sh
lake env lean ExamplesGroup.lean
lake env lean ExamplesVerifier.lean
lake env lean ExamplesGraph.lean
```

* [ExamplesGroup](ExamplesGroup.lean) runs both fixed signatures on the trivial group. A smaller two-index test rejects the cyclic table of order three. Two rank comparisons on supplied membership data give $(2,3)$ and $(2,2)$.
* [ExamplesVerifier](ExamplesVerifier.lean) checks a 72-bit rational refutation. A wrong sum and a noncanonical padding bit are rejected.
* [ExamplesGraph](ExamplesGraph.lean) generates the public equations from two actual graphs. A 14-line width-two proof uses 2,184 bits in either tested order. Replacing the input by two isomorphic graphs causes rejection. [PublicInputs](Proof/PublicInputs.lean) proves rejection on isomorphic inputs for **every** string of the prescribed length, over every field with decidable equality.

## Trust and scope

[Audit.lean](Audit.lean) inspects the declarations from each project module in the imported environment. It rejects new axioms and checks the transitive dependencies of each declaration against `propext`, `Classical.choice` and `Quot.sound`. The release audit counts 7,782 declarations, including 5,085 theorem declarations. These counts include generated auxiliaries. The subsequent 117 named checks are convenient entry points. The examples run separately and do not supply premises to the theorems.

For a kernel replay of the full import closure, including dependencies, run `lake env leanchecker --fresh -v Proof`. This can also be requested with `python3 check.py --fresh`. Two additional checks replay the 276 modules with source declarations individually, each in its own process and with its imports available. The aggregate file only imports modules.

```sh
lake env python3 replay.py leanchecker-paranoid --jobs 3
lake env python3 replay.py /path/to/lean4lean --jobs 4
```

The latter command accepts a local executable built for the pinned Lean version. The release used [lean4lean at 932afa1](https://github.com/digama0/lean4lean/tree/932afa1419f8c9f21717cb01578cdd4d709df6be), built with `lake build lean4lean` in its own checkout. This tool is optional and adds no dependency to the project. See [verification records](verification/README.md).

The library proves mathematical statements about the defined models. The relation to the paper's notation is documented in [Guide.md](Guide.md). The logic uses the unordered multiplication relation. The translation to infinitary counting is semantic. The program bounds count encoded bits, field operations, zero tests and rational operand sizes. They do not certify wall-clock time, allocation, parsing costs on a particular machine, or bounds on arbitrary real coefficients. The results concern the dynamic proof rules in the paper. A static ROABP-IPS separation, a general isomorphism algorithm and a deterministic construction of the random matrices are outside the claims.
