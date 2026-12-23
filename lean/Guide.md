# From the paper to the Lean declarations

All names in this guide are relative to `PersistentTrace`. Each linked file has a public import path through `Proof`. The table follows the paper's numbering. A result can have several proofs or use intermediate structures related by proved equivalences.

## Read the quantifiers first

1. [Paper.class_two](Proof/Paper.lean) takes a fixed odd prime $p$, a minimum order $r$, a budget $b$ for logic and a polynomial $P$ with natural coefficients. The result chooses groups $G,H$ and the common order exponent $E$. Its `ClassPair` record refers to those groups throughout. In particular, `test` quantifies over **every** listing of each table. The `fpc` and `counting` fields quantify over **all** sentences within the supplied budget.
2. [Paper.all_fields](Proof/Paper.lean) takes $r,P$ and returns groups and a corner size $e$. The port graphs in `SolvablePair` are functions of those groups. There is no characteristic parameter in the selection of the inputs. The coefficient field may determine which layer witnesses the lower bound.
3. Inspect [Results.OnePrime and Results.TwoPrimes](Proof/Results.lean). Their `ordinary` fields use [Native.Bounds](Proof/NativeBounds.lean). The lower clauses quantify over all finite sets of charged monomials and, for SOS, all explicit identities. The upper clauses charge the full appropriate degree ball. [Charge](Proof/Headline.lean) gives the cardinality bounds for these balls.
4. Open [Separation.Gap](Proof/Separation.lean). The allowance is polynomial in the order for fixed parameters. The inequality against $P$ counts order, certificate bits, public data and arithmetic verification work together. This comparison applies to **every** accepted file at the specified width and line limit, including any choice of sparse representatives for its individual occurrences. For arbitrary widths and lengths, [Native.Bounds.binary_lower and binary_expansion_lower](Proof/FourierBridge.lean) retain the monomial lower bound. The separate lower bound for sparse refutations puts no limit on their length.

## Section 2

| Paper | Main proof files and checks |
| --- | --- |
| Radius presentation | [Radius](Proof/Radius.lean) defines the quotient by legal relations, evaluation, changes of radius, extension and transport. `named` identifies this quotient with the one in [Presentation](Proof/Presentation.lean). |
| Lemma 2.1 | [CountGeometric](Proof/CountGeometric.lean) proves the geometric bound and existence using the [Jordan argument](Proof/CountJordan.lean). [CountComparison](Proof/CountComparison.lean) also gives a ground-field proof. |
| Lemma 2.2 | [Lift](Proof/Lift.lean) proves uniqueness on equal images, additivity, scaling and the matrix-unit section. [LocalTrace](Proof/LocalTrace.lean) gives local realization and the global obstruction. |
| Theorem 2.3 | [Intrinsic](Proof/Intrinsic.lean) proves `Radius.eight`, the nonzero diagonal generator, its transport and its disappearance on the full ball. `Radius.examples` gives admissible radii whenever $d>1536s$ and $s\ge 2$. [Persistence](Proof/Persistence.lean) proves the simultaneous statement with the nonextension clause. |

For the two centralizer proofs, the count of unsuccessful choices and both proofs about shifts, see [the counting notes](CountNotes.md).

## Section 3 and Appendix A

| Paper | Main proof files and checks |
| --- | --- |
| Construction and Proposition 3.1 | [GroupBlocks](Proof/GroupBlocks.lean), [GroupNormal](Proof/GroupNormal.lean) and [GroupIntrinsic](Proof/GroupIntrinsic.lean) recover the numbered subspaces from commutator rows. [GroupCost](Proof/GroupCost.lean) includes `noIso`. [Balance](Proof/Balance.lean) identifies the center and the central quotient with additive groups of explicit dimensions. |
| Lemma 3.2 | [Compatibility](Proof/Compatibility.lean) proves simultaneous extension of observations. [GroupCost](Proof/GroupCost.lean) bounds the rank cost of a scalar observation by $B_0=6(1+a_0)+2$, which is 1,214 for 18 matrices. [Orbit](Proof/Orbit.lean) constructs the point bijection. [Marked](Proof/Marked.lean) turns its local multiplication property into the required marked isomorphism. |
| Theorem 3.3 | [ColorHistogramCore](Proof/ColorHistogramCore.lean) matches each multiset of ordered replacement vectors with a single bijection. [ColorHistogramSeeds](Proof/ColorHistogramSeeds.lean) identifies the Version II initial color with equality of marked subgroups up to isomorphism. [ColorHistogramJoint](Proof/ColorHistogramJoint.lean) includes the concrete cutoff. |
| Theorem 3.4 | [EffectiveTest](Proof/EffectiveTest.lean) fixes the three indices and proves correctness and work bounds. [GroupQuotientTest](Proof/GroupQuotientTest.lean) identifies the test with the endomorphism dimension comparison. [JointLogic](Proof/JointLogic.lean) gives the 201-tag version on the same groups as the size bounds. [StandardClass](Proof/StandardClass.lean) expresses the promise using Mathlib's nilpotency class and exponent. [FPC](Proof/FPC.lean) proves preservation directly. [LogicTranslate](Proof/LogicTranslate.lean) provides a second route via a semantic translation with three additional registers. |
| Corollary 3.5 | [LatinSRG](Proof/LatinSRG.lean) proves the parameters $(N^2,3(N-1),N,6)$. [LatinIso](Proof/LatinIso.lean) recovers the group up to isomorphism. [LatinWL](Proof/LatinWL.lean) transfers the game and [ColorHistogram](Proof/ColorHistogram.lean) transfers the histogram statement. |

Read the [group construction](GroupNotes.md), [counting colors](ColorHistogramNotes.md) and [logic translation](LogicTranslationNotes.md) notes for definitions and conventions. The single-table test is a polynomial-time property for a fixed signature. It need not decide isomorphism of arbitrary inputs.

## Section 4 and Appendices B and C

| Paper | Main proof files and checks |
| --- | --- |
| Input conventions | [NativeInput](Proof/NativeInput.lean) retains repetitions in the original two- and three-factor products. [InputSemantics](Proof/InputSemantics.lean) identifies all Boolean solutions with isomorphisms. |
| Lemma 4.1 | [FourierIdeal](Proof/FourierIdeal.lean) proves exclusion of one, multiplication, moments and cancellation. [FourierPositive](Proof/FourierPositive.lean) and [ExactStatements](Proof/ExactStatements.lean) prove that the square moment is real and nonnegative. |
| Proposition 4.2 | [FourierDegree](Proof/FourierDegree.lean) proves the explicit cutoff. [FourierInvariant](Proof/FourierInvariant.lean) gives the induction over calculus rules and the contradiction for real SOS. |
| Eighteen matrices and Lemma 4.3 | [CountBlocks](Proof/CountBlocks.lean) proves the corner identity and homogeneous marginals. [GroupRead](Proof/GroupRead.lean) eliminates the redundant block. [GroupSpec](Proof/GroupSpec.lean) proves the equivalence with the row and column tests, retention of the required column and the bound $B_{\mathrm{obs}}=2+2a_0=404$. |
| Lemma 4.4 | [CountKill](Proof/CountKill.lean) proves the $p^{-16e^2}$ bound at a **fixed** translated corner. The union over $p^{8e^2}$ possible corners precedes the union over the charged monomials. One common offset suffices. |
| Lemma 4.5 | [FourierCheap](Proof/FourierCheap.lean) handles the small-cost forbidden image. [FourierSize](Proof/FourierSize.lean) proves band membership and packages the invariant on all charged terms. |
| Theorems 4.6 and 4.7 | [FourierConcrete](Proof/FourierConcrete.lean) gives the one-prime family. [FourierSynchronized](Proof/FourierSynchronized.lean) and [FourierFamily](Proof/FourierFamily.lean) combine the two primes. [Results.synchronized](Proof/Results.lean) works for every $e\ge413696$. |
| Theorem 4.8 and Appendix B | [PortGraph](Proof/PortGraph.lean) proves connectivity and the vertex count $M+13M^2$. [PortIso](Proof/PortIso.lean) proves isomorphism equivalence. [PortTransfer](Proof/PortTransfer.lean) derives the table constraints on element vertices. These graphs differ from the Latin square graphs of Corollary 3.5. |
| Corollary 4.9 | [FourierSparseCheck](Proof/FourierSparseCheck.lean) proves uniqueness of squarefree representatives and finite support comparisons. [FourierBridge](Proof/FourierBridge.lean) connects each accepted binary proof with sparse syntax. |
| Proposition C.1 | [Native.enumeration](Proof/ExactStatements.lean) gives the literal table bounds for every equal-order nonisomorphic pair. [MomentInterior](Proof/MomentInterior.lean) proves the interior and separation argument on the quotient. The proof conditions on generator images and limits the number of squares. |

[Fourier and verification notes](FourierNotes.md) explain the two notions of degree, the lower exponents and the footprint of a dynamically checked proof. In [FourierLogarithmic](Proof/FourierLogarithmic.lean), `lowerSize k m` is $m^{\lfloor\lceil\log_2 m\rceil/k^2\rfloor}$. [FourierGrowth](Proof/FourierGrowth.lean) supplies both rounded power inequalities.

## Section 5 and Appendices D and E

| Paper | Main proof files and checks |
| --- | --- |
| Theorem 5.1 | [Headline](Proof/Headline.lean) packages literal PC scripts, order-uniform certificates and explicit polynomials. [Direct](Proof/Direct.lean) specializes the checker to the public equations of the given input. |
| Lemma 5.2 | [Extension](Proof/Extension.lean) separates the requested projection from the image of the solution space. [PortPCExtension](Proof/PortPCExtension.lean) substitutes the permutation variables in PC. [RowPrograms](Proof/RowPrograms.lean) proves the corresponding Boolean program steps. |
| Excluding a row | [GroupExtension](Proof/GroupExtension.lean) proves the directional constraints on additive solutions. [Residues](Proof/Residues.lean), [Pin](Proof/Pin.lean) and [ProgramFamilies](Proof/ProgramFamilies.lean) implement addition of linear tests, bit substitution and the final refutations. |
| Lemma D.1 | [PortCertified](Proof/PortCertified.lean) proves `Tests.frame_exclusion`. [GroupWitnessCost](Proof/GroupWitnessCost.lean) and [GroupWitnessCostFamily](Proof/GroupWitnessCostFamily.lean) count the simultaneous witnesses, including the attainable maximum of 402. |
| Appendix D.4 | [PublicInputs](Proof/PublicInputs.lean) generates the public programs. [VerificationHeights](Proof/VerificationHeights.lean) bounds reduced rational scalars throughout the signed binary verification, including rejected inputs. |
| Proposition E.1 | [DiffRelative](Proof/DiffRelative.lean) separates membership preparation from the remaining PC steps of degree at most $g+3$. [PortDiffNative](Proof/PortDiffNative.lean) and [PortDiffBudget](Proof/PortDiffBudget.lean) handle both complete refutation constructions. |

The [certificate notes](PortNotes.md) cover both tests. The [degree accounting](DiffRelativeNotes.md) and [rational verifier analysis](VerificationHeightsNotes.md) spell out the model. The original rank proof is retained. The alternative proof has a different polynomial bound and avoids simultaneous enumeration.

## Three numerical conventions

* The proof uses logarithms rounded down or up in the indicated base via `Nat.log` and `Nat.clog`. All probability inequalities used for existence are proved as finite cardinal inequalities.
* A logical budget bounds the registers occupied by a formula, including frozen object parameters. For a counting formula it is the number of variables. The direct fixed-point semantics and the independent translation are specialized to finite groups.
* The numbers 403 and 404 in the original program bounds allow for the maximum rank and guards. The number 17 in the alternative program bound is a parameter of the line-count polynomial. It does not denote a PC degree or program width. The stated width is $4(q+1)^3$ for a modulus bound $q$, and the strengthened matching-characteristic PC derivation for a class-two pair has degree at most five.
