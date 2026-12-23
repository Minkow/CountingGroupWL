module
public import Proof.GroupAlgorithm

@[expose] public section

/-!
# A fixed implementation for each separator

Numbering the subspaces fixes the ranks of exactly three distinguished
indices. After reindexing, the program needs only these three integers
and the two fixed parameters p and a. Its runtime input is the table.
-/
set_option autoImplicit false
namespace PersistentTrace.Encoding
open Recognition

namespace Recognition
variable {I J G : Type} [Group G] (e : I ≃ J)

theorem label_reindex (c : J → G) : labelDir (c ∘ e) = labelDir c := by
  have h : Set.range (c ∘ e) = Set.range c := by
    rw [Set.range_comp,e.surjective.range_eq,Set.image_univ]
  unfold labelDir
  rw [h]

theorem valid_reindex (p : ℕ) (tag : J → ℕ) (f : I) (c : J → G) :
    valid p (tag ∘ e) f (c ∘ e) ↔ valid p tag (e f) c := by
  rw [valid,valid,label_reindex]
  constructor
  · rintro ⟨h₁,h₂,h₃⟩
    refine ⟨?_,?_,?_⟩
    · intro j
      obtain ⟨i,rfl⟩ := e.surjective j
      exact h₁ i
    · intro j
      obtain ⟨i,rfl⟩ := e.surjective j
      exact h₂ i
    · intro a ha
      obtain ⟨h,h'⟩ := h₃ a ha
      refine ⟨?_,h'⟩
      intro j
      obtain ⟨i,rfl⟩ := e.surjective j
      exact h i
  · rintro ⟨h₁,h₂,h₃⟩
    exact ⟨fun i => h₁ (e i), fun i => h₂ (e i),
      fun a ha => ⟨fun i => (h₃ a ha).1 (e i),(h₃ a ha).2⟩⟩

theorem gap_reindex {K X : Type} [Field K] [AddCommGroup X] [Module K X]
    (U : J → Submodule K X) (S : Submodule K X) (q t : I) :
    gap (U ∘ e) S q t ↔ gap U S (e q) (e t) := by
  have h : large (U ∘ e) S q = large U S (e q) := by
    ext g
    constructor
    · rintro ⟨h,h'⟩
      refine ⟨?_,h'⟩
      intro j
      obtain ⟨i,rfl⟩ := e.surjective j
      exact h i
    · exact fun ⟨h,h'⟩ => ⟨fun i => h (e i),h'⟩
  have h' : small (U ∘ e) S q t = small U S (e q) (e t) := by
    ext g
    change (g ∈ large (U ∘ e) S q ∧ _) ↔ _
    rw [h]
    rfl
  rw [gap,gap,h,h']

variable (K : Type) [Field K] (tag : J → ℕ) (f q t : I)

theorem accepts_reindex :
    accepts K (tag ∘ e) f q t G ↔ accepts K tag (e f) (e q) (e t) G := by
  have h (c : J → G) :
      (valid (Nat.card K) (tag ∘ e) f (c ∘ e) ∧
        gap (fun i => restricted K (direction ((c ∘ e) f)) (direction ((c ∘ e) i)))
          (restricted K (direction ((c ∘ e) f)) (labelDir (c ∘ e))) q t) ↔
      (valid (Nat.card K) tag (e f) c ∧
        gap (fun i => restricted K (direction (c (e f))) (direction (c i)))
          (restricted K (direction (c (e f))) (labelDir c)) (e q) (e t)) := by
    rw [valid_reindex,label_reindex]
    exact and_congr_right (fun _ => gap_reindex e
      (fun i => restricted K (direction (c (e f))) (direction (c i)))
      (restricted K (direction (c (e f))) (labelDir c)) q t)
  constructor
  · rintro ⟨c,hc⟩
    refine ⟨c ∘ e.symm,(h _).mp ?_⟩
    rw [Function.comp_assoc,e.symm_comp_self,Function.comp_id]
    exact hc
  · rintro ⟨c,hc⟩
    exact ⟨c ∘ e,(h _).mpr hc⟩
end Recognition

namespace Pattern
variable {G : Type} [Group G] [DecidableEq G] (p : ℕ) [Fact p.Prime]

def tableRun {a : ℕ} (f q t : Fin a) (e : Listing G) : Meter Bool :=
  Algorithm.run e (Listing.fin a) p (fun i => i.val + 1) f q t (ZMod p)

theorem tableRun_bound {a : ℕ} (f q t : Fin a) (e : Listing G) :
    (tableRun p f q t e).work * Algorithm.lookupFactor e.seq.length a ≤
      3000 * (a + 3)^3 * (e.seq.length + 1)^(a + 9) := by
  have h := Algorithm.sequential_bound e (Listing.fin a) p (fun i => i.val + 1)
    f q t (ZMod p) (fun i => by rw [Listing.length,Fintype.card_fin]; exact i.isLt)
  rw [Listing.length (Listing.fin a), Fintype.card_fin] at h
  exact h

/-- The runtime needs no choice function or precomputed indexing. Give
the prime, the slot count (eight or eighteen) and the input table. -/
def decideTable (slots : ℕ) (e : Listing G) : Meter Bool :=
  tableRun p (a := 11*slots+3) ⟨0,by omega⟩ ⟨1,by omega⟩ ⟨2,by omega⟩ e

theorem decideTable_correct [Fintype G] {t : Type} [Fintype t] [DecidableEq t] (b : t)
    (e : Listing G) : (decideTable p (Fintype.card t) e).value = true ↔
      tableTest (ZMod p) b G := by
  let E := numbering b
  have h : E (fullName b) = ⟨0,by omega⟩ ∧ E (qName b) = ⟨1,by omega⟩ ∧
      E (tName b) = ⟨2,by omega⟩ := numbering_spec b
  rw [decideTable,← h.1,← h.2.1,← h.2.2,tableRun,
    Algorithm.run_iff _ _ _ _ _ _ _ _ (Nat.card_zmod p).symm]
  exact (accepts_reindex E (ZMod p) (fun i => i.val + 1) _ _ _).symm

/-- The same three offsets work on every listing and for both signatures. -/
theorem tableTest_executable {t : Type} [Fintype t] [DecidableEq t] (b : t) :
    ∃ f q r : Fin (11 * Fintype.card t + 3),
      ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G] (e : Listing G),
        ((tableRun p f q r e).value = true ↔ tableTest (ZMod p) b G) ∧
        (tableRun p f q r e).work *
          Algorithm.lookupFactor (Fintype.card G) (11 * Fintype.card t + 3) ≤
          3000 * (11 * Fintype.card t + 3 + 3)^3 *
            (Fintype.card G + 1)^(11 * Fintype.card t + 3 + 9) := by
  refine ⟨⟨0,by omega⟩,⟨1,by omega⟩,⟨2,by omega⟩,?_⟩
  intro G g h d e
  constructor
  · exact decideTable_correct p b e
  · rw [← Listing.length e]
    exact tableRun_bound p _ _ _ _
end Pattern
end PersistentTrace.Encoding
