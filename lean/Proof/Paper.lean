module
public import Proof.Direct
public import Proof.Separation
public import Proof.ColorHistogramJoint
public import Proof.EffectiveTest
public import Proof.LogicTranslate
public import Proof.Intrinsic
public import Proof.ExactStatements
public import Proof.DiffRelative

@[expose] public section

/-!
# Results on common instances

Each statement first fixes only a minimum order, an optional formula
budget and a polynomial to compare with. It then chooses the two
structures. Every lower bound and both constructions of a short proof
refer to these same structures. The propositions about ordinary PC,
explicit real SOS and sparse proofs are in the `ordinary` fields of
`Results.OnePrime` and `Results.TwoPrimes`.
-/
noncomputable section
namespace PersistentTrace.Paper
set_option autoImplicit false
set_option synthInstance.maxSize 512
open Results Resources Counting Encoding Pattern Recognition Family Game.WL
open Logic Native Fourier Separation Polynomial
open scoped Polynomial


/-- The two integer parameters b and E are a logical budget and the
base-p logarithm of the group order. -/
structure ClassPair (p : ℕ) [Fact p.Prime] (G H : Type)
    [Group G] [Group H] [Fintype G] [Fintype H] (b E : ℕ) (P : ℕ[X]) : Prop where
  results : OnePrime.{0} p G H E
  groups : OrdinaryClass p G ∧ OrdinaryClass p H
  colors : HistogramWitness p G H (cutoffFactor Slots)
  test : ∀ [DecidableEq G] [DecidableEq H] (g : Listing G) (h : Listing H),
    (decideTable p 18 g).value = true ∧ (decideTable p 18 h).value = false
  fpc : ∀ {m n : ℕ} (φ : Formula m n), φ.budget ≤ b → (φ.trueOn G ↔ φ.trueOn H)
  counting : ∀ {m : ℕ} (ψ : CountingFormula m), m ≤ b → (ψ.trueOn G ↔ ψ.trueOn H)
  upper : Charge G H (Nat.clog 2 (Fintype.card G)+3) 24
  matching : MatchingPC.{0} p G H 403 ∧ MatchingPC.{0} p G H 5
  programs : ForTables G H p 403 ∧ ForTables G H p 17
  comparison : ∀ (K : Type) [Field K], ringChar K ≠ p →
    Gap (triple (A := G) (B := H) (F := K)) P p 17
      (lowerSize (layerScale p) (Fintype.card G))

/-- Arbitrarily large witnesses for one odd prime. All sentences within
the budget agree, even though every listing gives the opposite test
outcome on the two groups. -/
theorem class_two (p : ℕ) [Fact p.Prime] (hp : 2 < p) (r b : ℕ) (P : ℕ[X]) :
    ∃ (G H : Type) (_ : Group G) (_ : Group H) (_ : Fintype G) (_ : Fintype H) (E : ℕ),
      r < Fintype.card G ∧ ClassPair p G H b E P := by
  let w := b * cutoffFactor Slots
  let t := start P p 17 (layerScale p)
  obtain ⟨G,H,g,h,fg,fh,E,hs,a,c,x,y,v⟩ :=
    class_family.{0} p hp (max (p^w) (max r t))
  obtain ⟨ha,ht⟩ := max_lt_iff.mp hs
  obtain ⟨hr,ht⟩ := max_lt_iff.mp ht
  have hb : w ≤ E := by
    rw [a.size] at ha
    exact ((Nat.pow_lt_pow_iff_right (Fact.out : p.Prime).one_lt).mp ha).le
  obtain ⟨k,hk,⟨R⟩⟩ := a.play b hb
  have he : Nat.card G = Nat.card H := by
    rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,a.counting.1]
  refine ⟨G,H,g,h,fg,fh,E,hr,a,⟨a.family.1.ordinary,a.family.2.ordinary⟩,
    witness_iff.mp a.counting,?_,?_,?_,c,⟨x,y⟩,
    ⟨tables (fun K _ => (v K).1),tables (fun K _ => (v K).2)⟩,?_⟩
  · intro _ _ l m
    exact ⟨(full_test p l).1.mpr a.test.1,
      Bool.eq_false_iff.mpr fun hx => a.test.2 ((full_test p m).1.mp hx)⟩
  · exact fun φ hφ => φ.equivalent R (hφ.trans hk) he
  · exact fun ψ hψ => ψ.equivalent R (hψ.trans hk)
  · intro K _ hc
    exact gap_of_threshold layerScale_pos
      (a.ordinary K hc).1 (v K).2 a.counting.1.symm P ht

/-- The group and graph columns use one pair of groups and its two
uncolored port graphs. The Latin square graphs occur only in ClassPair. -/
structure SolvablePair (G H : Type) [Group G] [Group H] [Fintype G] [Fintype H]
    (e : ℕ) (P : ℕ[X]) : Prop where
  results : TwoPrimes.{0} G H e
  colors : (∀ m, (m+1)*jointCutoff ≤ Nat.clog 2 (Fintype.card G) → ∀ r,
    markedHistogram G m r = markedHistogram H m r ∧
    atomicHistogram G m r = atomicHistogram H m r) ∧
    (∃ m ≤ Nat.clog 2 (Fintype.card G), markedHistogram G m 0 ≠ markedHistogram H m 0)
  tables_upper : Charge G H (Nat.clog 2 (Fintype.card G)+3) 24
  graphs_upper : Charge (Port.Vertex G) (Port.Vertex H)
    (max (Nat.clog 2 (Fintype.card G)+3) 8) 48
  tables_short : ForTables G H 13 404 ∧ ForTables G H 13 17
  graphs_short : ForGraphs (Port.graph G) (Port.graph H) 13 404 ∧
    ForGraphs (Port.graph G) (Port.graph H) 13 17
  comparison : ∀ (K : Type) [Field K],
    Gap (triple (A := G) (B := H) (F := K)) P 13 17
      (lowerSize jointScale (Fintype.card G)) ∧
    Gap (Native.pair (F := K) (Port.graph G) (Port.graph H)) P 13 17
      (lowerSize portScale (Fintype.card (Port.Vertex G)))

/-- Arbitrarily large instances simultaneously for all characteristics.
The coefficient field is supplied only after the structures are fixed. -/
theorem all_fields (r : ℕ) (P : ℕ[X]) :
    ∃ (G H : Type) (_ : Group G) (_ : Group H) (_ : Fintype G) (_ : Fintype H) (e : ℕ),
      r < Fintype.card G ∧ r < Fintype.card (Port.Vertex G) ∧ SolvablePair G H e P := by
  let t := max (start P 13 17 jointScale) (start P 13 17 portScale)
  obtain ⟨G,H,g,h,fg,fh,e,hg,hv,a,c,d,v⟩ := solvable_family.{0} (max r t)
  obtain ⟨hr,ht⟩ := max_lt_iff.mp hg
  obtain ⟨hn,hs⟩ := max_lt_iff.mp hv
  refine ⟨G,H,g,h,fg,fh,e,hr,hn,a,joint_histograms a.joint,c,d,
    ⟨tables (fun K _ => (v K).1),tables (fun K _ => (v K).2.2.1)⟩,
    ⟨graphs (fun K _ => (v K).2.1),graphs (fun K _ => (v K).2.2.2)⟩,?_⟩
  intro K _
  obtain ⟨x,y⟩ := a.ordinary K
  obtain ⟨_,_,z,u⟩ := v K
  exact ⟨gap_of_threshold jointScale_pos x z a.joint.equal P ((le_max_left _ _).trans_lt ht),
    gap_of_threshold portScale_pos y u a.joint.vertices.2.symm P ((le_max_right _ _).trans_lt hs)⟩

end PersistentTrace.Paper
