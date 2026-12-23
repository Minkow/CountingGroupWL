# Port graphs and local certificates

All declarations below are under `PersistentTrace`. To check the graph transfer and the alternative rank test, build `Proof.PortSpec`, `Proof.PortPCTable` and `Proof.PortDiffBudget`. The last target also includes the ordinary PC script compression theorem.

## The uncolored graph

- `Port.graph` in `Proof/PortGraph.lean` is a Mathlib `SimpleGraph`. There are element vertices and one cell for each ordered pair. The cell has three ports connected to the two inputs and their product. The three ports respectively have two, three and four leaves. Thus `Port.vertex_count` gives $M+13M^2$ vertices. `Port.connected` proves connectedness by explicit reachability.
- `PortDegree` enumerates each neighborhood injectively. The degrees of elements, cells, first ports, second ports, product ports and leaves are respectively $3M,3,4,5,6,1$. Each product incidence at $c$ is indexed by a first entry $a$ with second entry $a^{-1}c$. Even repeated entries of a triple give distinct incidences.
- `PortTests` identifies the three ports incident with an image cell. `PortIso` establishes `Port.iso_iff` for group orders greater than two. The graph map obtained from a table permutation transports both coordinates, including the leaf index and the role. For an arbitrary bijection `Port.conflict` recovers a multiplication mismatch from a failed adjacency test.
- `PortSpec` records the table bits underlying each requested vertex match. `Port.assign_holds` verifies the logic of the match, `Port.assign_colSpan` retains all underlying column observations and `Port.assign_rho` bounds its cost by twice the table cost. The two ordered vertex matches involved in an edge or nonedge therefore expose at most four underlying table matches. `Port.adj_of_tests` proves adjacency preservation from the relevant table triples.

## Assignment tests and ordinary PC

- `Tests.Exclude bad D s` is an inductive test on a finite set of assignment bits. Its leaves are incompatible row or column choices and forbidden sets. The rules allow weakening and exhaustive row or column queries. Every rule bounds the simultaneous number of retained bits by $D$.
- `Tests.Live` allows a direct contradiction argument. A live set can be restricted, extended by a row or column when space permits, and reversed together with the two tables. The certificates in `PortWords` and `PortDirections` use these rules to test products, powers, commutators, centralizers and central lines.
- `PortTransfer` uses at most eight assignments for degree and cell tests. `Port.transfer_max` lifts any bounded table exclusion to the element vertices with bound $\max(D,8)$. The test transfers in both query directions. This supports the graph upper bound.
- `PortGram` uses the commutator entries of all images of a private symplectic basis to prove rank monotonicity. Reversal gives equality. `Tests.frame_exclusion` in `PortCertified` derives failures of the intrinsic direction tests. `PortGuarded` and `PortChart` transfer these tests to the marked subgroups of the synchronized family.
- `Tests.Exclude.pc` in `PortPC` compiles the rules into ordinary degree-$D$ polynomial calculus. A branch already present in a guard needs no additional query. `PortPCForms` and `PortPCTests` implement linear multipliers by single-variable multiplications and binary linear combinations, retaining repeated factors.
- `PortPCExtension` applies the dual certificate from `Extension.eliminate` to the original assignment bits. `Tests.table_eliminate` and `Tests.graph_eliminate` are the two concrete compiler entries. They use a permanent guard and three more variables for testing a product.
- `Fourier.PC.compress` in `PortPCCompress` converts any ordinary degree-$D$ derivation on $n$ variables into a chronological script with the newest line at the head. With $N=(n+1)^D$ the bound is $1+N(N+2)+(N+1)$ lines. The script keeps an independent set of available polynomials. If the goal lies outside its span, `progress` finds a new input or one multiplication whose premise lies in the span. Each reconstruction of a span element uses binary rules, and the dimension bound allows at most $N$ additions to the independent set.

## The separate finite-difference argument

The entry points `Differences.native_pc` and `Differences.native_ro` in `Proof/PortDiffNative.lean` use the literal multiplication triples of `Native.Tables` and their Boolean interpretation. Both return lists ending chronologically with the guarded contradiction on the original variables. These are alternative local certificates for mismatched central ranks. The main upper-bound argument still uses `PortGram`.

1. `PortDiffChart` identifies the kernel of the quotient map by universal commutation inside the central-line subgroup. For a private line the quotient projection reads its private symplectic coordinates. `PortDiffFrame` handles all central lines. If a live pair has distinct commutator-row counts, both lines are private with unequal ranks. A mismatch involving a line of rank zero already fails a local test.
2. `PortDiffAlgebra` proves $(X-1)^{p-1}=\sum_{i<p}X^i$ in the polynomial ring and only then evaluates it at a translation operator. `PortDiffRank` proves nilpotence directly with commuting basis differences. A nonzero string of differences yields a nonzero string of basis differences of the same length. A string longer than $(p-1)r'$ repeats one basis direction at least $p$ times. The source string applies $p-1$ differences in each basis direction to the zero indicator and yields the constant one.
3. `PortDiffRows` keeps the indicated order on the possibly noncommutative source group. Only the quotient translations are commuted. For $k$ remaining differences `killed` is the subspace annihilated by every such string. It contains all target functions needed at that stage of the paper's construction. A single difference maps stage $k+1$ to stage $k$, and each subspace has dimension at most the size of the quotient.
4. In `PortDiffEngine` a single calculation works for both proof models. The temporary assumption is either absent or one image $h\mapsto b$. `Inputs.descend` stores one row for each basis function and source index at a finished stage. `Inputs.rank_collapse` combines these rows with the source string. The model in `PortDiffModel` uses a full row sum as a homogeneous representative of one. This keeps each tracked expression linear on the original bits.
5. `PortDiffPCForms` completes a missing row sum before testing each pair of coefficients. Together with `PortDiffPCView` and `PortDiffPC` this gives degree at most $g+3$ for the additional steps in characteristic $p$, including repeated variables. The full degree bound $\max(5,g+3)$ includes the local membership tests.
6. `PortDiffROEngine`, `PortDiffRORows`, `PortDiffROCost` and `PortDiffRO` use the same coefficient labels in $\mathbb F_p$ over any proof field, with one prescribed order. The width is `RO.room p`, equal to $4(p+1)^3$. For table orders at most $m$, the number of stages is at most $(p-1)\lfloor\log_p m\rfloor$. The line bound is `RO.testsBudget` plus `Differences.Programs.budget`. It is polynomial for fixed $p$ and fixed guard size. `Programs.charge` accounts for the shared lines exactly once.

## Finite differences on the complete inputs

`Proof.PortDiffBudget` imports the following independent composition of the rank argument with the original table and graph axioms. None of the inputs is enlarged with a rank predicate. The original proof via `PortGram` remains available separately.

| Input | Simultaneous assignments | Matching-characteristic ordinary PC | Single-order Boolean ROABP |
| --- | ---: | --- | --- |
| Single-prime table | 5 | Degree at most 5 | Width $4(p+1)^3$ |
| Single-prime port graph | 8 | Degree at most 8 | Width $4(p+1)^3$ |
| Synchronized table | 6 | No matching-characteristic claim | Width $4(13+1)^3$ |
| Synchronized port graph | 8 | No matching-characteristic claim | Width $4(13+1)^3$ |

- `PortDiffTests` introduces `Differences.Enhanced` as an intermediate test. Its extra leaves are singleton matches of two central elements with different commutator-row counts. `PortDiffPCTests` and `PortDiffRODirections` compile these leaves using the larger private rank as the source. The reversed orientation uses the original column equations. All occurrences of a given pair read the same bit.
- `PortDiffPCFamily` proves `Differences.matching_pc` and `Differences.matching_graph_pc` in every field of characteristic $p$. Their chronological scripts have length at most `Fourier.PC.budget x D` for $x$ original variables. The five local assignments cover the membership and direction tests, including the matched central point. The finite-difference rule itself uses only the permanent guard and three further assignments. On a port graph the transfer of table tests requires a maximum of eight slots, and the coefficient rows use only the element vertices.
- `PortDiffROViews` supplies both orientations of the table inside the native graph. `PortDiffROEliminate` applies the additive obstruction to all surviving singleton assignments. `PortDiffROFamily` returns `Differences.Programs.matching_ro` and `matching_graph_ro`, including the length charged for the common pool of previously derived exclusions.
- `PortDiffROGuard` proves that a proof under a fixed mask $M$ lifts to a proof in the original system. Each temporary input $f$ has an actual derivation of $Mf$. For multiplication the old multiplier is reused and the premise already contains $M$. As $M$ has width one, this lift preserves the width. `PortDiffROEmbed` constructs both orientations of the subgroup chart, charging $2x+7$ lines per projected row or column. Images outside the chart are removed by the two membership tests. `PortDiffROPair` queries the image of the generator once and reserves that one position while using five local positions. The graph transfer works with $\max(6,8)=8$. The resulting entries are `synchronized_ro` and `synchronized_graph_ro` under `Differences.Programs`.
- `PortDiffBudget` gives the common length bound `RO.proofLines 17 x`, a polynomial of degree 18 in the number $x$ of native bits. The parameter 17 is a budget exponent. The actual simultaneous assignments are displayed above. For $x>0$, `local_bound` and `synchronized_bound` expand the polynomials at $x=1+y$ and prove the coefficient inequalities. `prime_bound` uses the source group order to bound $p$ by $x$. The final `Native.Scripts` entries are `Differences.Programs.class_scripts`, `class_graph_scripts` and `pair_scripts`. They support every prescribed order and every coefficient field in the Boolean model. The methods `Native.Scripts.table_bits` and `Native.Scripts.graph_bits` convert the scripts into certificates for the binary verifier.

A standalone check of these declarations can be made with `lake build Proof.PortDiffBudget`. The exported names below can also be checked from a Lean file.

```lean
import Proof.PortDiffBudget
open PersistentTrace.Differences
#print axioms matching_pc
#print axioms matching_graph_pc
#print axioms Programs.class_scripts
#print axioms Programs.class_graph_scripts
#print axioms Programs.pair_scripts
```

## Polynomial cancellation in the appendix

`Proof.PortDiffPolynomial` verifies the filtration used in the appendix alongside the stronger vanishing result from `PortDiffRank`. `Differences.PolynomialTest.indicator_eval` identifies $\prod_i(1-X_i^{p-1})$ with the zero indicator in coordinates. `lower_degree` proves that $P(X+v)-P(X)$ vanishes or has strictly smaller total degree. The proof expands a monomial by one variable and then sums over the support of $P$, so cancellation occurs in the polynomial ring. `generated` starts at the span of the zero indicator and repeatedly spans all first differences. `generated_terminal` proves that this subspace vanishes after more than $(p-1)\dim V'$ differences. The inclusion `generated_le` in the backward filtration justifies `Differences.Inputs.generated_stage` for every suffix of rows. `Differences.Inputs.collapse_by_degree` recovers the same certificate and line bound using the polynomial proof.
