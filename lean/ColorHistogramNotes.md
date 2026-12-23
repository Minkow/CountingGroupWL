# Counting WL as equality of color histograms

Import `Proof.ColorHistogramJoint` for the full development. All new names below are in `PersistentTrace.Game.WL`. The paper's two group refinements use the same update and different initial data. Ordinary graph WL on the Latin square graphs uses the same update with its graph initial data.

## One refinement step

`ColorHistogramCore.lean` takes finite domains $X,Y$ and initial color functions into one common type $C$. The domains may differ, even in cardinality. For dimension $m$ and tuple $x$ the functions `color` and `histogram` implement

\[
  c_0(x)=c(x),\qquad
  c_{r+1}(x)=\left(c_r(x),
  \left\{\!\left\{(c_r(x[i\gets a]))_{i\in\operatorname{Fin}(m)}
                    \mid a\in X\right\}\!\right\}\right),
\qquad
  H_r(X)=\left\{\!\left\{c_r(x)\mid x\in X^m\right\}\!\right\}.
\]

The inner object is a `Multiset` of functions indexed by `Fin m`. One point $a$ fixes an entire ordered vector. `replacement_card` counts $|X|$ vectors and `histogram_card` counts $|X|^m$ entries, including repeated colors. Both formulas allow $m=0$ and empty finite domains.

1. `bag_count` identifies a multiplicity with the cardinality of a fiber. `bag_eq_iff` constructs a bijection for each fiber and assembles them into a single bijection of domains. In the reverse direction a bijection reindexes the multiset.
2. `round_iff` assumes only that the given initial relation is equality of the two initial colors. At the successor step `bag_eq_iff` matches whole vectors. Equality of functions then gives equality in every coordinate. This proves in both directions that `Game.Round` at round $r$ is equality of $c_r$.
3. `histogram_iff` applies the same result to the ordered tuple domains. Equality of the round-$r$ histograms is exactly the existence of a tuple bijection pairing all round-$r$ colors. `indistinguishable_iff` quantifies that equivalence over all rounds.

## Initial colors shared by both inputs

`ColorHistogramSeeds.lean` defines each initial color from its own input alone.

| Refinement | Initial color | Proof of equivalence | All rounds |
| --- | --- | --- | --- |
| Group WL I | Equality and multiplication truth tables on positions | `atomic_iff` | `atomic_histograms` |
| Group WL II | All equations between group words in the marked generators | `marked_iff` | `marked_histograms` |
| Graph WL | Equality and adjacency truth tables on positions | `graph_iff` | `graph_histograms` |

For Version II, `value_surjective` proves that every element of the generated subgroup is represented by a word. `value_map` shows that a marked isomorphism preserves word evaluation. Conversely, given equal sets of word equations, choose a representative word for each source element. Evaluating its representative in the target is independent of the choice by equality of equations. Products are preserved by the multiplication constructor, injectivity follows from the reverse implication on equations, and surjectivity follows from representation of every target element. This yields the required group isomorphism with the specified images of all generators. The alphabet of word equations is a mathematical representation of the isomorphism type. Each histogram on a finite input has finite multiplicity and support. No algorithm for enumerating that alphabet is needed.

## Family statements

- In `ColorHistogram.lean`, `through_iff` expresses `Family.Through` as equality of both group histograms at every round. `group_histograms` uses $m+1\le k$ and `latin_histograms` uses $2(m+1)\le k$ for a group strategy with $k$ positions.
- `initial_distinction` proves that equal-order nonisomorphic groups already have distinct Version II histograms at round zero in some dimension at most $\lceil\log_2 |G|\rceil$. Indeed, an equal histogram matches a generating tuple with one whose generated subgroup has order $|G|=|H|$. The marked isomorphism would then identify the full groups.
- `witness_iff` proves equivalence with `Family.Witness` while retaining the order, nonisomorphism and strong regularity clauses. `unbounded` supplies the group and Latin graph pair for each odd prime above any prescribed exponent threshold.
- In `ColorHistogramJoint.lean`, `concrete` gives the bounds with $k=\lfloor d/(64 B_0)\rfloor$ for the class-two groups and their Latin graphs. `synchronized_histograms` gives the group bound $2(m+1)\le\lfloor d/(64\cdot1214)\rfloor$ for the synchronized solvable pair. `joint_histograms` and `solvable_unbounded` keep the same group witnesses as the all-characteristic algebraic lower bounds. The graph histogram application here concerns Latin square graphs only.
