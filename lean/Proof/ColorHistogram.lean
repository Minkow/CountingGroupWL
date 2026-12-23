module
public import Proof.ColorHistogramSeeds
public import Proof.Threshold

@[expose] public section

/-!
Counting consequences in the histogram formulation. The cutoffs and
the strongly regular graph parameters are those of `Family.Witness`.
-/
noncomputable section
namespace PersistentTrace.Game.WL
set_option autoImplicit false
open scoped Classical
open Family

variable {G H : Type} [Group G] [Group H] [Fintype G] [Fintype H] {k m : ℕ}

theorem through_iff (G H : Type) [Group G] [Group H] [Fintype G] [Fintype H] (m : ℕ) :
    Through G H m ↔ ∀ r,
      markedHistogram G m r = markedHistogram H m r ∧
      atomicHistogram G m r = atomicHistogram H m r := by
  rw [Through, marked_histograms, atomic_histograms, forall_and]

theorem group_histograms (R : GroupStrategy G H k) (hm : m+1 ≤ k) (r : ℕ) :
    markedHistogram G m r = markedHistogram H m r ∧
    atomicHistogram G m r = atomicHistogram H m r :=
  (through_iff G H m).mp (R.groupWL hm) r

theorem latin_histograms (R : GroupStrategy G H k) (hm : 2*(m+1) ≤ k) (r : ℕ) :
    graphHistogram (Latin.graph G) m r = graphHistogram (Latin.graph H) m r :=
  (graph_histograms _ _ m).mp (Latin.transfer R hm) r

/-- At round zero, an equal histogram matches each tuple with another
tuple having the same marked subgroup. A generating tuple thus recovers
the whole group whenever the input orders agree. -/
theorem iso_of_initial (hc : Fintype.card G = Fintype.card H)
    (x : Fin m → G) (hx : generated x = ⊤)
    (h : markedHistogram G m 0 = markedHistogram H m 0) :
    Nonempty (G ≃* H) := by
  obtain ⟨f,hf⟩ := (histogram_iff (marked_iff (G := G) (H := H) (m := m)) 0).mp h
  obtain ⟨g,_⟩ := (show Marked x (f x) from hf x)
  let e : generated x ≃* G := (MulEquiv.subgroupCongr hx).trans Subgroup.topEquiv
  have hy : generated (f x) = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    rw [← Nat.card_congr g.toEquiv, Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, hc]
  exact ⟨e.symm.trans (g.trans ((MulEquiv.subgroupCongr hy).trans Subgroup.topEquiv))⟩

theorem initial_distinction (hc : Fintype.card G = Fintype.card H) (hn : IsEmpty (G ≃* H)) :
    ∃ m ≤ Nat.clog 2 (Fintype.card G), markedHistogram G m 0 ≠ markedHistogram H m 0 := by
  obtain ⟨S,hs,hg⟩ := Fourier.small_generators G
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
  let x := fun i => (e i).val
  have hx : Set.range x = (S : Set G) := by
    ext a
    constructor
    · rintro ⟨i,rfl⟩
      exact (e i).property
    · intro ha
      obtain ⟨i,hi⟩ := e.surjective ⟨a,ha⟩
      exact ⟨i, congrArg Subtype.val hi⟩
  have top : generated x = ⊤ := by rwa [generated, hx]
  refine ⟨S.card,hs,fun h => ?_⟩
  obtain ⟨f⟩ := iso_of_initial hc x top h
  exact hn.false f

/-- The original witness with all three distribution statements expressed
as equalities of actual multisets. Its upper bound already holds at round zero. -/
def HistogramWitness (p : ℕ) (G H : Type) [Group G] [Group H] [Fintype G] [Fintype H]
    (C : ℕ) : Prop :=
  let N := Fintype.card G
  Fintype.card H = N ∧ IsEmpty (G ≃* H) ∧
  (∀ m : ℕ, (m+1)*C ≤ Nat.log p N → ∀ r,
    markedHistogram G m r = markedHistogram H m r ∧
    atomicHistogram G m r = atomicHistogram H m r) ∧
  (∃ m ≤ Nat.clog 2 N, markedHistogram G m 0 ≠ markedHistogram H m 0) ∧
  IsEmpty (Latin.graph G ≃g Latin.graph H) ∧
  (Latin.graph G).IsSRGWith (N^2) (3 * (N-1)) N 6 ∧
  (Latin.graph H).IsSRGWith (N^2) (3 * (N-1)) N 6 ∧
  (∀ m : ℕ, 4*(m+1)*C ≤ Nat.log p (N^2) → ∀ r,
    graphHistogram (Latin.graph G) m r = graphHistogram (Latin.graph H) m r)

theorem witness_iff {p C : ℕ} :
    Witness p G H C ↔ HistogramWitness p G H C := by
  constructor
  · rintro ⟨hc,hn,hg,_,hd,hs,ht,hl⟩
    exact ⟨hc,hn,fun m hm => (through_iff G H m).mp (hg m hm),
      initial_distinction hc.symm hn,hd,hs,ht,
      fun m hm => (graph_histograms _ _ m).mp (hl m hm)⟩
  · rintro ⟨hc,hn,hg,⟨m,hm,h₀⟩,hd,hs,ht,hl⟩
    exact ⟨hc,hn,fun n hn => (through_iff G H n).mpr (hg n hn),
      ⟨m,hm,fun h => h₀ ((marked_histograms G H m).mp h 0)⟩,hd,hs,ht,
      fun n hn => (graph_histograms _ _ n).mpr (hl n hn)⟩

/-- A single unbounded family with both versions of group WL and
ordinary graph WL on the associated Latin square graphs. -/
theorem unbounded (p : ℕ) [Fact p.Prime] (hp : 2 < p) (r : ℕ) :
    ∃ (G H : Type) (_ : Group G) (_ : Group H) (_ : Fintype G) (_ : Fintype H) (E : ℕ),
      r ≤ E ∧ Fintype.card G = p^E ∧ ClassTwo p G ∧ ClassTwo p H ∧
        HistogramWitness p G H (cutoffFactor (Fin 8)) := by
  obtain ⟨G,H,g,h,fg,fh,E,hr,hE,hg,hh,hw⟩ := Family.unbounded p hp r
  exact ⟨G,H,g,h,fg,fh,E,hr,hE,hg,hh,witness_iff.mp hw⟩

end PersistentTrace.Game.WL
