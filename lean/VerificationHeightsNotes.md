# Scalar sizes in the signed rational verifier

`PersistentTrace.RO.Tape.Heights.binary_heights` applies to every rational system, every public book, every line cap $L$, and every bit string of the prescribed length. It requires neither acceptance nor a promise that the file or the book is valid.

Write $n$ for the order length, $w$ for the signed word width, and $s=w^2+3w$. The uniform bound proved by `bitBound_formula` is

$$
B(n,w)=8s(s+2)(n+2)+13.
$$

For a reduced rational $a/d$ with $d>0$, `size` counts one sign bit, $\lceil\log_2(|a|+1)\rceil$ numerator bits, and $\lceil\log_2(d+1)\rceil$ denominator bits. The condition `Small` gives both $\mathrm{size}(a/d)\le B(n,w)$ and $|a|,d\le 2^E$, with $E=4((s+b)s+2s+2b+1)+1$ and $b=s(n+1)$. The bound is independent of the line cap and book length.

## How the checker enters the theorem

- `binaryPlan` uses the checker's parser and canonical serialization test. A noncanonical string is rejected with no comparisons and zero charge. For a serialized file, `binaryPlan_serialized` identifies the plan with the one on that file.
- `actionPlan` uses the book for input checks and the actual earlier-line lookups for addition, subtraction, and multiplication. A missing premise produces a failed check without calling an arithmetic comparison. `scriptPlan` adds all duplicate checks. `filePlan` checks the head against the constant-one gate.
- `Comparison.withMachine` supplies the same machine and columns to both `Comparison.result` and `Comparison.Safe`. The four `Comparison.result_*` lemmas identify the results with the Boolean and operation fields of `eqM`, `addM`, `subM`, and `mulM` by definitional equality.
- `BinaryOK.observed` recovers the Boolean result and operation count of `Tape.binary`. `BinaryOK.charges` expresses that count as the sum of the charges of the recorded comparisons, preserving repeated calls. These are the full scans charged by the checker, including comparisons that a short-circuit evaluation could skip.

## Scalar coverage

`BinaryOK.signs` covers all two-bit codes, sign changes, and sign products. For each recorded call, `BinaryOK.safe` gives `MachineOK` for the corresponding direct sum or tensor comparison.

`DotOK` bounds both operands of every product, the product itself, and the sum over every subset of states. This includes the full dot product and all partial sums for any order of summation. `LayersOK` follows both Boolean transitions from each retained row. `MachineOK.outputs` covers the final dot products on the rows returned by `Machine.layered`.

`PivotsOK` follows the cached residual search through every column. It bounds the residual coordinates, inverse pivot, scale factor, scaled pivot entry, and subtraction result. `cached` uses `Pivot.update_batch` to transfer the minor bound to the cached rows. `layers_ok` applies `Pivot.basis_safe` to the initial row and `Machine.layer_safe` to each subsequent batch. Only original reachable rows pass between layers.

## Resource theorem

`PersistentTrace.Resources.Verified.heights` strengthens the rational case of `Resources.Verified` using the same public book and certificate witnesses. `Resources.verified_heights` starts from `Native.BitScripts` and a positive width parameter. Both yield `VerifiedHeights`, which combines encoding length, public data size, acceptance, soundness, operation counts, and the scalar bound on every file.

`Resources.scalarBits_eval` evaluates the fixed-width polynomial. `Resources.scalarPolynomial_eval` also permits the order length and width to be polynomial functions of a shared size parameter. These theorems concern reduced rational values at the verifier's field operations. The cost of implementing rational arithmetic with machine integers, memory layout, and running time are outside their scope.
