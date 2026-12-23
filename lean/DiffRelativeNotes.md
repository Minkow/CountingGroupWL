# Degree after the membership tests

The finite-difference proposition separates the membership tests from the rank comparison. The entry point is `PersistentTrace.Differences.Relative.native_pc` in `Proof/DiffRelative.lean`. It supplies both parts of a single ordinary polynomial calculus derivation over any field of characteristic \(p\), for either orientation of the unequal ranks.

Let \(g\) be the number of distinct assignment bits in the guard, including the central match \(c\mapsto d\). Let \(n\) count all assignment bits of the original two tables. Write \(B(n,D)=1+N(N+2)+(N+1)\) with \(N=(n+1)^D\), the script bound from `Fourier.PC.compress`.

| Part | Degree bound | Line bound |
| --- | --- | --- |
| Membership tests | \(D_0=\max(5,g+1)\) | \(n B(n,D_0)\) |
| Rank comparison | \(g+3\) | \(B(n,g+3)\) |

For a single guarded match, the initial tests may use degree five. Every subsequent line has degree at most four. The complete script has degree at most \(\max(5,g+3)\). Both line bounds are polynomial in \(n\) for fixed guard size.

## Derivation

1. `Matches` records two equivalences, membership in \(J_c,J_d\) and membership in their respective centers. The center test includes subgroup membership. `prepare` derives the guarded exclusion of every mismatch from the literal table axioms. A repeated assignment already in the guard contributes one distinct factor.
2. `central_chart` gives quotient coordinates for every central element and identifies the number of distinct commutator rows with the field order raised to the quotient dimension. A private axis uses its symplectic coordinates. On any other central line, all commutators inside \(J_c\) vanish and the quotient is zero-dimensional. This handles a rank-zero side without a Gram comparison.
3. `initial` and `move` derive the two linear identities used by the finite-difference argument. The translation calculation fixes one temporary image and compares two further rows. Each inconsistent multiplication uses a forbidden table triple. A partner outside the subgroup uses a stored membership exclusion. `larger` applies `Inputs.collapse_by_degree`, which uses polynomial degree cancellation on the quotient. The larger rank determines whether rows or columns are queried.
4. `relative_script` compresses the degree-bounded derivation using only the original axioms and the stored membership lines. `discharge` replaces each stored premise by a binary linear combination of its earlier occurrence with itself, with coefficients one and zero. `after_membership` works for any list containing the required membership lines. The final theorem supplies a proved initial list and composes the two parts.
5. The most recent line occurs first. For an initial list `t` and added list `l`, `Suffix Ax D t l` requires each new line to be a `Fourier.PC.Step` of degree at most \(D\) from the actual prior lines. `Suffix.degree` gives the per-line bound and `Suffix.attach` proves that `l ++ t` forms a script. The final conclusion is the assignment monomial of the guard. The length bounds apply to the compressed scripts. Compression may change the order of the intermediate finite-difference calculations.

## Checking the results

```lean
import Proof.DiffRelative
open PersistentTrace.Differences.Relative
#print axioms central_chart
#print axioms after_membership
#print axioms native_pc
```
