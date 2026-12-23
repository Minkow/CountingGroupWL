# Groups, guarded rows and the single-table algorithm

The main group declarations are in `PersistentTrace.Encoding`. The combined logic theorem is `PersistentTrace.Logic.polynomial_separation` in `Proof.GroupLogic`. It combines a polynomial work bound, recognition of the same property under every listing, isomorphism invariance, and failure of definability in both logics on the balanced subclass.

## Reading the construction

| Module | Main declarations | Mathematical content |
| --- | --- | --- |
| `GroupBlocks`, `GroupNormal`, `GroupTriangular` | `Pattern.card_name`, `normal_iff`, `Normal.invertible_star` | All $11t+3$ subspaces, including both copies of the full space. Inclusions force the triangular form even for singular maps. The restriction to $V_*$ is invertible exactly when $D$ is invertible and $\alpha\delta\ne0$. |
| `GroupFrame`, `GroupIntrinsic`, `GroupTransport` | `Frame.derived_eq`, `rowCount_eq`, `direction_iff`, `dualIso_carries` | The commutator, its radical, the ranked central lines, and recovery of the numbered spaces and label from a table. |
| `GroupRigid`, `GroupCost` | `Pattern.trace_transport`, `noIso`, `observe_bounded`, `localData` | Trace obstruction, nonisomorphism, and the additive orbit action with cost $6(1+a_0)+2$ per group element. |
| `GroupRead`, `GroupSpec` | `Pattern.read_unique`, `size_holds`, `size_cost`, `size_local` | The second shear and its row and column tests. The exceptional block omits one coordinate determined by the kernel equation. The tests retain the required column and cost at most $2+2a_0$ per matrix. |
| `GroupSwaps`, `GroupCharts` | `Synch.swapFirst_mul`, `swapSecond_mul`, `Pattern.twoPrime_noIso`, `guarded_charts` | Multiplicativity on stable subgroups. Each possible quotient orientation selects a guarded mismatch at 7 or 13. |
| `GroupSylow`, `GroupDerived` | `Synch.two_sylows`, `common_orientation`, `derived_bound`, `Layer.rigid_of_factors` | Unique Sylow layers, one quotient orientation, derived length at most three, and cancellation of the extra abelian summand of a guard when the original center equals its commutator subgroup. |
| `GroupExtension`, `GroupCertified` | `Pattern.forced_zeroQ`, `extension_obstruction`, `class_row`, `pair_rows` | Every permitted additive solution annihilates $Q_1$. Reverse membership rules out an entire source row. These witnesses feed the upper-bound proof systems. |

The private input copy is represented by $U_i$ itself using $F_i^*\simeq U_i$. Evaluation of a functional on this vector implements the private wedge pairing in any basis. The extra central factor remains arbitrary until the guard is instantiated. The two-prime nonisomorphism proof uses the guarded eigenspaces directly. The separate central cancellation argument explains why the same mismatch already forces an isomorphism between the original factors.

## What the program computes

The entry point `Pattern.tableRun` takes a prime $p$, three fixed indices $f,q,t$ in a numbering of $a$ spaces, and an explicit listing of the elements of a finite group. It uses equality and multiplication. The input is assumed to be a group. The code recovers the identity and inverses from products.

* `Algorithm.build` enumerates $m^a$ candidate words on a table of order $m$. `Operations.passes` checks centrality, cyclic membership and distinct internal commutator rows. `Operations.close` saturates the named elements in $m$ rounds.
* `Recognition.Central.formulation` in `GroupQuotientTest` proves equivalence with the paper's subgroup-index and quotient test on every finite group with central commutators and exponent dividing $p$. The index is a power of $p$. The two inclusion tests on endomorphisms of $G/D_f$ are `primary_iff` and `secondary_iff`.
* The code represents the dual of $G/D_f$ by additive scalar functions on the original table. The first elimination uses $m$ variables and $m^2+m$ equations per direction. The second uses $m^2$ variables for ambient matrices. `ambient_gap` proves that restriction and extension preserve the strict dimension comparison.
* `Elim.correct` in `GroupGaussian` proves that the projected columns span precisely the current solution space and the pivot count equals its codimension. Each new row $r$ gives $d=rP$. For a nonzero $d_z$, the update $P_j\gets P_j-(d_j/d_z)P_z$ fixes all remaining solutions. A zero residual needs no division. Explicit lists store the columns after each pivot.
* `RawTest.compare_iff` and `Algorithm.run_iff` prove agreement with the dimension test. `Pattern.tableTest_executable` fixes the three tag numbers before quantifying over input groups. The swaps in `Proof/Indexing.lean` put the full space, the first $Q$ and the first $T$ in positions 0, 1 and 2 (zero-based). The remaining tags may appear in any order. The programs `Pattern.decideTable p 8` and `Pattern.decideTable p 18` take just the listing with its group operations. `Logic.small_test` and `Logic.full_test` verify correctness and cost without a basis or subspace oracle.

## Costs and interpretation

The counters cover row-expression nodes, table and field operations, bounded list scans, and reads and writes of finite tables. `RawTest.bound_poly` bounds the elimination stages for one candidate by $1000(a+3)(m+1)^7$. `Algorithm.sequential_bound` bounds the whole program's work multiplied by $1+a+m^2$ by $3000(a+3)^3(m+1)^{a+9}$. The factor allows linear scans of words and coordinate tables. `GroupLookup` verifies the cost of an association-list lookup and the lengths of the stored products, inverses, words, membership tables, and projection columns. The two signatures have 91 and 201 indices, giving exponents 100 and 210. These are conservative bounds in the stated operation model for fixed parameters. They do not measure compiled machine instructions, stack use, or bit complexity for a varying field.

## A small reproducible check

After building `Proof.EffectiveTest`, run `lake env lean ExamplesGroup.lean`. Both fixed signatures reject the trivial group. The complete two-index recognizer rejects the cyclic group of order three. The next two calls isolate the rank test on supplied membership bits, using the same small group. They return $(2,3)$ when the additional equation removes one dimension and $(2,2)$ when it removes none. The script fails if any answer changes. It exercises the code on small data and does not construct the large separating groups.

## Counting the basis witnesses in the Gram test

Import `Proof.GroupWitnessCost` and open `PersistentTrace.Tests.GramSearch`. For the comparison of two private central lines, the basis belongs to the side of larger rank. The partner table has order $q\le m$. The proof fixes the central pair first.

* `index_card`, `fixed_card` and `distinct_leaves` use the same lifted basis as `Live.axis_le`. A private tag $i$ gives $2i$ distinct witnesses, all different from the fixed central element. Enumerating partners gives exactly $q^{2i}$ different assignment sets before pruning, including conflicts. Each retains $1+2i$ bits. The count works for both rows and columns.
* For $k$ positions with prescribed sides, `mixed_fixed_sides` gives at most $m^k$ choices. Choosing a side afresh at each step costs at most $(2m)^k$ by `variable_sides`. Freely choosing both endpoints costs at most $m^{2k}$ by `unrestricted_pairs`. Independent forward and backward comparisons add their counts by `two_passes`.
* `cap` and `cap_attained` show that the largest tag with eighteen slots is 201. The corresponding search has 402 witnesses, at most $m^{402}$ leaves and at most $403m^{402}$ nodes. `source_rank_test` and `target_rank_test` return actual row and column trees. `Tree.outer_bound` separately counts bookkeeping around the terminal word tests.
* `local_conflict` finds a failing Gram entry at every incompatible leaf. Its exclusion keeps the central pair and at most two witnesses, with room for intermediate word tests within five assignments. Sharing these small tests gives explicit scripts in `unequal_axes` for a proposed pairing of nonzero elements on differently tagged axes.

| Local derivation | Shared library | Additional lines for a tree with $v$ nodes | Total line bound |
| --- | --- | --- | --- |
| Ordinary PC, degree at most 403 | $1122m^{26}$ | $408v$ | $165546m^{402}$ |
| Dynamic Boolean ROABP, width at most three in any given order | $192m^{11}$ | $5v$ | $2207m^{402}$ |

Each script derives the vanishing of **one assignment bit** from the unguarded permutation axioms for the two tables. The bounds count lines. They exclude transfers to a parent table or graph, additional guards, the remaining subgroup arguments, and the final additive contradiction. The full refutation uses its own accounting. The powers of $m$ here are upper bounds for the original Gram enumeration and give no lower bound on alternative tests.
