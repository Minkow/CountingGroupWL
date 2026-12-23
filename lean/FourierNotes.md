# Fourier lower bounds, upper bounds and Boolean proof verification

The entry point is `Proof.FourierBridge`. It imports `Proof.FourierVerifyNative`, which collects the family witnesses, literal permutation axioms, comparison of SOS degree conventions, squarefree polynomial checks, verifier and supplementary rational-matrix argument. Declaration names below are relative to `PersistentTrace`.

## Where the quantifiers occur

| Entry point | Statement |
| --- | --- |
| `Fourier.classTwo_family` | For each odd prime and $e\ge 413696$, choose the two eight-tuples and form the eighteen-matrix block instance. Its degree and size bounds hold over all off-characteristic fields and for real SOS. |
| `Fourier.class_unbounded` | Choose a class-two pair of order $p^E$ above an arbitrary threshold on $E$. The lower bound permits any assignment exclusions sound on marked subgroups. |
| `Fourier.all_characteristic` | For each $e\ge413696$, choose one solvable pair and its two connected port graphs. Each proof field then receives the lower bounds on these same instances. |
| `Fourier.joint_unbounded` | Both the table order and the number of graph vertices may be required to exceed a prescribed threshold. |
| `Native.Scripts.table_bits` and `Native.Scripts.graph_bits` | Upgrade a literal-input script theorem to binary certificates. The quantifier over the common variable order precedes the choice of input list and certificate. |

The proof field in the lower bounds is universe-polymorphic. In `Fourier.synchronized` the field determines which already constructed reader to use. Characteristic seven uses the thirteen-layer reader. Every other characteristic can use the seven-layer reader. The order of the field quantifier does not allow the groups, matrices or graphs to depend on a proof. The offset in `Fourier.Reader.offset` can depend on the whole charged set. It works simultaneously for all its monomials and all free corners.

## Fourier argument

1. `FourierBasics` proves character orthogonality, expansion and vanishing of a coefficient outside the annihilator of a translation kernel. `FourierRoots` constructs a character in the algebraic closure of an off-characteristic field and one with the conjugation law over the complex numbers.
2. `FourierIdeal` defines the filtered spaces as actual submodules of the function space. `relations_of_moment`, `cancellation` and `shrink` prove the coset reduction and intersection properties. `mul_relations` keeps track of the enlarged radius. `Fourier.vanishing` uses orthogonality on the solution coset. `Fourier.positive` proves nonnegativity by summing squared magnitudes within each block.
3. `FourierTrace` specializes the pairing and local trace law. `FourierDegree` evaluates the native points before applying the algebraic embedding of the coefficient field. This preserves every equality on the entire Boolean cube, including an immediate simplification after a multiplication.
4. The one-point bound is $B_0=6(1+a_0)+2=1214$ when $a_0=201$. With $D=\lfloor d/(128B_0)\rfloor-1$, the extra multiplication fits in $r=(D+1)B_0$ and $96r<d$. The degree theorem works directly with the abstract local data. `Fourier.classTwo_degree` supplies these data for the constructed group.
5. `FourierObservation` proves the rank estimate through a common kernel. A trace coefficient annihilating every allowed perturbation maps the row annihilator into the column span. Its rank is bounded by the sum of the two span dimensions. Projection to the corner preserves this bound. `FourierCheap` then applies the solution-coset argument.
6. `FourierReader` identifies an assignment with its row and column specifications. `FourierSize` applies the common offset supplied by `Counting.kill` to all charged monomials. Costly ones vanish. The others have Fourier radius at most $s$. Products may reach $2s$, so differences may reach $4s$. The inequality is $48(4s)<e$ for $s=\lfloor e/256\rfloor$.
7. A group bit uses at most $2+2a_0=404$ observations per parameter. In the exchanged layer, the inverse image is tested by a second forward equation. A port or cell can request two group images. The resulting bound $4\cdot404\le s$ explains the threshold $413696=4\cdot404\cdot256$. The dimension is $d=8192e$. The one-prime threshold is $p^{8e^2}$ distinct monomials. The joint threshold is $7^{8e^2}$, also for the graphs.
8. `FourierOrders` and `FourierLogarithmic` give explicit integer exponents. For the scale $k$ of each construction the lower bound in terms of the input order $m$ is $m^{\lfloor\lceil\log_2 m\rceil/k^2\rfloor}$. The class-two degree bound in terms of $E$ uses `degreeCutoff`, a weakening of the bound in terms of $d$.

The solvable counting argument uses the seven-layer exchange throughout. `FourierJoinGame` pairs two readings into one bounded observation. `FourierStageGame` uses invariance under the inverse map to obtain the correct forward input for the second component. `Fourier.solvable_wl` covers $2(m+1)\le\lfloor d/(64\cdot1214)\rfloor$ for dimension $m$. No field choice from polynomial calculus enters this strategy.

## Proof syntax and costs

`Fourier.Calculus` is an inductive derivation on actual multivariate polynomials. `PC` uses linear combinations and multiplication by one variable with literal equality. `BooleanPC` allows any full-cube equality at an output, which includes Boolean multilinearization. `Sparse` also permits arbitrary supplied multipliers and charges their supports. For each proof one finite set of ordinary exponent vectors covers all charged polynomials. Induction suffices for a shared proof graph because repeating a line does not change this union.

`Native.Input` uses three literal factors for a table conflict and two for a graph conflict, retaining repetitions. The more general `Fourier.PermAxiom` permits assignment monomials whose support is forbidden. `Native.Exact` handles the transfer to the literal inputs. `Fourier.full_sound` allows ordinary table conflicts together with every failed generated-subgroup marking.

`Fourier.SOS` stores separate lists of bases, multipliers and used axioms and an equality with left side $-1$. The size charge is the union of supports of these three lists. In `FourierProducts`, `SOS.product_iff` removes zero multiples and proves equivalence between bounding each actual product degree and bounding the sum of the two factor degrees. The transformation adds no monomials.

`Fourier.Squarefree.zeta_bijective` proves that squarefree monomials form a basis over any field. `replacement`, `combination` and `product` reduce full-cube equality to coefficient checks on explicitly bounded key sets. For a product there are at most $|\operatorname{supp} P|\,|\operatorname{supp} Q|+|\operatorname{supp} R|$ keys. These are mathematical checks on sparse polynomials. `Native.Bounds.sparse_bits` gives the length lower bound for a list in which each term has a nonempty encoding. It permits repetitions.

## Reading the same proof as sparse polynomials

The conversion follows the commands of an accepted file, including the two stored premise addresses for a sum or difference and the actual supplied multiplier for a product. It keeps the same variables and the same coefficient field. Every polynomial representative must agree on the whole Boolean cube.

- `RO.Bridge.Charges` asks for one common finite set $S$ of ordinary exponent vectors. Each stored line has a representative supported in $S$. Every input command additionally requires a literal axiom supported in $S$ with the same Boolean function. Each product additionally requires a representative of its supplied multiplier supported in $S$. The choices may differ between occurrences. No support condition is imposed on the expanded intermediate product.
- `RO.Bridge.line_sparse` inducts over the command list and recovers a sparse derivation for any charged representative of a stored line. `refute_sparse` gives a literal final polynomial $1$. Indeed `Models.coeff_one` evaluates the chosen final representative at the all-false point to show that its constant coefficient is $1$, so $0\in S$. This argument needs equality on the full cube because the all-false point can violate the instance equations. `binary_sparse` performs the conversion on the decoded file.
- `RO.Bridge.expand` replaces a transition entry with values $a,b$ by $a+X_i(b-a)$ and multiplies the resulting matrices in the supplied order. `expand_models` proves the equality on the cube. `expand_squarefree` bounds each variable degree by its occurrence count in the order, hence by one. `footprint` takes the union of the supports of the line and multiplier expansions and one literal polynomial per used input function. A tape identifies such an input by its values, so the choice of matching literal axiom can be nonunique.
- `RO.System.Script.to_sparse` retains the sequence of functional lines in a verified command list and gives the sparse derivation on its footprint. `Native.Bounds.tape_lower` and `binary_lower` give the monomial lower bound for any charged representations. `Native.Bounds.same_file` takes a literal lower bound and a binary script theorem. For each prescribed order it supplies a single accepted bit string whose expanded footprint meets that lower bound.

The lower bound concerns the union of monomial supports after the representation change. It imposes no corresponding lower bound on the number of states or bits of the original program file.

## Matching upper bounds

`FourierGenerators` and `FourierEnumeration` prove that an equal-order nonisomorphic pair has a table refutation of degree at most $\lceil\log_2 m\rceil+3$. The argument uses at most that many simultaneous assignments and compiles the exclusions into ordinary PC. `Port.transfer_max` and `Fourier.port_upper` give the additional port-graph upper bound with the maximum of that degree and eight. The paper only needs the graph lower bound in its comparison table.

`Fourier.PC.toSOS` gives an algebraic route to the SOS upper bound. For every PC line $P$ of degree at most $D$ it constructs a degree-$2D$ representation of $-P^2$. The combination step uses a difference square. Multiplication by $X$ uses $(P-XP)^2$ and a multiple of $X^2-X$. At the final line this is a certificate of $-1$. The construction controls distinct monomials through degree. It gives no separate bound on the number of repeated square terms introduced by unfolding the induction. `FourierMonomials` encodes an exponent vector of degree at most $D$ by a padded word of length $D$, giving $(n+1)^D$ possible monomials on $n$ variables.

## Binary verification of the dynamic upper bound

All declarations in this section are under `PersistentTrace.RO`.

- `Machine` has signed start and stop vectors and two signed transition matrices per variable. Each line and explicit multiplier has a bounded-width machine in a single public `Order`. `System.Rule` uses addition, subtraction and multiplication by a supplied program. Functional equality is extensional on the whole cube. This signed fragment suffices for the upper bound. The proof comparison does not yield a static ROABP-IPS separation.
- `Pivot.select` chooses a nonzero candidate in each new pivot column. The transformation is used only to choose the pivots. The returned rows are original candidates. `Pivot.independent` and `Pivot.basis_span` establish independence and exact span. `Pivot.eliminate` implements the selection with cached rows and a field-operation counter. `Pivot.eliminate_eq` connects these computations.
- `Machine.scan` branches on both bits from every retained row and then keeps a basis. `Machine.scan_mem` gives a genuine prefix assignment for every retained row, using absence of repeated variables. `Machine.zeroTest_iff` identifies the full-cube zero function. `Machine.counted_eq` proves equivalence of the counted procedure.
- `Tape.negative` and `Tape.tensor` combine two-bit signs before reading the field constants. A comparison uses at most $2w$ states, an addition or subtraction at most $3w$, and a multiplication at most $w^2+w$. The common verifier bound $w^2+3w$ is for temporary checks. The represented lines and the supplied multipliers have width at most $w$.
- `Tape.tableBook_exact` and `Tape.graphBook_exact` prove that the public input lists enumerate exactly the Boolean functions of the original instance axioms. The proofs allow repeated variables in the multiplication triple. For $n$ native variables their lengths are at most $1+2n+n^2+n^3$ and $1+2n+2n^2$, respectively.
- `Tape.verify_sound` and `Tape.verify_complete` connect actual command lists with `System.Script`. Commands refer only to earlier lines. The newest line is stored first. `Tape.terminal_iff` checks that it represents the constant one. `Tape.roundTrip` proves that serialization followed by parsing recovers the file. `Tape.binary_iff` rejects a string if parsing and re-encoding do not reproduce it exactly.
- `Tape.Checked.binary_certificate` packages existence, soundness and an operation bound. `Tape.Checked.public_bits` separately bounds encoding the public matrix list. `Tape.exact_cost` gives the following certificate length for an allowance of $L$ lines.

\[
  L\bigl(8nw^2 + 8w + 2\lceil\log_2(L+1)\rceil + 4\bigr).
\]

Each slot reserves both a line program and a possible multiplier, two addresses, operation tags and padding. The program width is `room q`, namely $4(q+1)^3$ for residue modulus bound $q$. On a pair of equal order $m$ the parameter $n$ is $m^2$. The same count uses all vertex pairs on graphs. The public order indexes the layers, so its names need not recur inside each line. The formula explicitly includes both transition matrices at every layer and both boundary vectors.

## Rational verification and scope

For the signed programs, `Machine.candidate_bits` proves that each reachable candidate after $j$ transitions has denominator one and numerator of magnitude below $2^{j\lceil\log_2 w\rceil+1}$. The bound applies before pivot elimination. `Pivot.History` records a nonsingular minor of the original candidates. `Pivot.History.residual` bounds each residual entry using its determinant and adjugate. `Machine.layer_safe` covers both the pivot tests and all scalar intermediates of an update. If $s$ is the number of coordinates and the input magnitudes are at most $2^b$, the reduced residual components are bounded by $2^h$ with $h=(s+b)s+2s+2b+1$. The temporary subtraction uses at most the exponent $4h+1$.

`Rational.Program` separately treats a square matrix program with arbitrary rational coefficients. It clears denominators jointly for both transitions at each layer. `original_path_bits` and `original_value_bits` bound the original reduced components by the sum of the entry lengths and the rounded width logarithms. `correct` proves the reachable-span test for the scaled program equivalent to the original zero test. `layer_safe` gives the pivot bound for these scaled rows. `Machine.rational_value` identifies the original signed rational program with this more general product.

The metered statements count field operations and zero tests for the signed verifier. They do not model machine instructions for list access, bit parsing, bignum arithmetic or memory allocation. The proofs give bit bounds on operands and a polynomial field-operation budget. They do not provide a complexity theorem about Lean's interpreter. The general rational product result concerns verification of a weighted product, with the binary proof compiler specialized to signed entries. The explicit `proofLines` bound uses the number of native variables. It is a coarse polynomial for each fixed assignment bound, separate from the witness-by-witness cost estimate in the text.


## Runnable example

Run `lake env lean ExamplesVerifier.lean`. The example proves that its public word list represents the equations $X=0$ and $1-X=0$, together with the zero input function. A three-line, 72-bit file derives $1$ over the rationals. The checker accepts this file, rejects the proposed identity $X+X=1$, and rejects a string that decodes to the same commands as the valid file but has nonzero padding.
