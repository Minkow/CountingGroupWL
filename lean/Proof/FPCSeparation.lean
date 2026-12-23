module
public import Proof.FPC
public import Proof.Balance
public import Proof.GroupInvariant

@[expose] public section

/-! Uniform nondefinability. A single unordered table property depending
only on the fixed prime and eight-slot signature defeats every sentence.
We prove independently the infinitary counting argument of the paper and
the version using direct fixed-point semantics. -/
noncomputable section
namespace PersistentTrace.Logic
open Game Family Encoding Pattern Counting
set_option autoImplicit false
set_option synthInstance.maxSize 512
open scoped Classical

variable {m n k p : ℕ} {G H : Type} [Group G] [Group H]

/-- Universal closure. For a sentence the starting register values do not matter. -/
def Formula.trueOn (φ : Formula m n) (G : Type) [Group G] : Prop :=
  ∀ x, holds (Nat.card G) G φ (fun _ => ∅) x

theorem Formula.equivalent (φ : Formula m n) (R : GroupStrategy G H k)
    (hm : φ.budget ≤ k) (hc : Nat.card G = Nat.card H) :
    φ.trueOn G ↔ φ.trueOn H := by
  obtain ⟨e,h⟩ := R.tuples (φ.enough.trans hm)
  unfold trueOn
  rw [hc]
  have he (x : Fin m → G) (z : Numbers n (Nat.card H)) :
      holds (Nat.card H) G φ (fun _ => ∅) (x,z) ↔
      holds (Nat.card H) H φ (fun _ => ∅) (e x,z) :=
    φ.preserve (R := R) (S := ∅) hc (by simpa using hm)
      (fun _ _ _ _ => Iff.rfl) ⟨rfl, by simpa using h x⟩
  constructor
  · rintro a ⟨y,z⟩
    obtain ⟨x,rfl⟩ := e.surjective y
    exact (he x z).mp (a _)
  · rintro a ⟨x,z⟩
    exact (he x z).mpr (a _)

/-- Infinitary conjunction is indexed by an arbitrary small type.
The counting test can be any predicate of the actual number of choices. -/
inductive CountingFormula (m : ℕ) : Type 1
  | eq (i j : Fin m)
  | mul (i j l : Fin m)
  | neg (φ : CountingFormula m)
  | conj (I : Type) (φ : I → CountingFormula m)
  | count (i : Fin m) (test : ℕ → Prop) (φ : CountingFormula m)

namespace CountingFormula

def holds (G : Type) [Group G] : CountingFormula m → (Fin m → G) → Prop
  | .eq i j, x => x i = x j
  | .mul i j l, x => x i * x j = x l
  | .neg φ, x => ¬ holds G φ x
  | .conj I φ, x => ∀ i : I, holds G (φ i) x
  | .count i test φ, x =>
      test (Nat.card {a : G // holds G φ (Function.update x i a)})

def trueOn (φ : CountingFormula m) (G : Type) [Group G] := ∀ x, holds G φ x

theorem preserve (φ : CountingFormula m) (R : GroupStrategy G H k) (hm : m ≤ k)
    {x : Fin m → G} {y : Fin m → H} (hg : R.good (marks x y)) :
    holds G φ x ↔ holds H φ y := by
  have base : ∀ x y, R.good (marks (m := m) x y) → Atomic x y :=
    fun a b h => (R.realize _ ((marks_card a b).trans hm) h).marked.atomic
  induction φ generalizing x y with
  | eq i j => exact (base x y hg).1 i j
  | mul i j l => exact (base x y hg).2 i j l
  | neg _ ih => exact not_congr (ih hg)
  | conj I φ ih => exact forall_congr' fun i => ih i hg
  | count i test φ ih =>
    obtain ⟨e,h⟩ := R.rebind hm hg i
    rw [holds,holds]
    exact iff_of_eq (congrArg test (Nat.card_congr (e.subtypeEquiv (fun a => ih (h a)))))

theorem equivalent (φ : CountingFormula m) (R : GroupStrategy G H k) (hm : m ≤ k) :
    φ.trueOn G ↔ φ.trueOn H := by
  obtain ⟨e,h⟩ := R.tuples hm
  constructor
  · intro a y
    obtain ⟨x,rfl⟩ := e.surjective y
    exact (φ.preserve R hm (h x)).mp (a x)
  · exact fun a x => (φ.preserve R hm (h x)).mpr (a _)

end CountingFormula

def property (p : ℕ) [Fact p.Prime] (G : Type) [Group G] : Prop :=
  tableTest (ZMod p) (0 : Fin 8) G

theorem witnesses (p : ℕ) [Fact p.Prime] (hp : 2 < p) (w : ℕ) :
    ∃ (G H : Type) (_ : Group G) (_ : Group H) (_ : Fintype G) (_ : Fintype H) (k : ℕ),
      w ≤ k ∧ Nat.card G = Nat.card H ∧ ClassTwo p G ∧ ClassTwo p H ∧
      Balanced p G (cap (Fin 8)) ∧ Balanced p H (cap (Fin 8)) ∧
      property p G ∧ ¬ property p H ∧ Nonempty (GroupStrategy G H k) := by
  let d := 34 + w * (64 * 554)
  obtain ⟨A, h⟩ := eight_data (ZMod p) d (by unfold d; omega)
  let i : Fin d := ⟨0, by unfold d; omega⟩
  let _ := tableFintype A 0 i 0
  let _ := tableFintype A 0 i 1
  let _ := two_ne_zero p hp
  have hd : 33 < Fintype.card (Fin d) := by rw [Fintype.card_fin]; unfold d; omega
  have t := test_distinguishes A 0 i (Form.naturalScalars_zmod p) h
  refine ⟨Table A 0 i 0, Table A 0 i 1, inferInstance, inferInstance, inferInstance,
    inferInstance, _, ?_, ?_, class_two A 0 i hp 0, class_two A 0 i hp 1,
    balanced A 0 i hp 0, balanced A 0 i hp 1, t.1, t.2, strategy h 0 i hd⟩
  · rw [bound8, Fintype.card_fin]; unfold d; omega
  · rw [order, order]

variable [Fact p.Prime]

theorem invariant [Fintype G] [Fintype H] (e : G ≃* H) : property p G ↔ property p H :=
  Recognition.accept_iff e (ZMod p) _ _ _ _

/-- No fixed-point sentence defines the test even on the balanced subclass.
This statement uses the actual ternary relation of the input, with no
designated elements, order, or basis passed to the sentence. -/
theorem no_fpc (p : ℕ) [Fact p.Prime] (hp : 2 < p) :
    ¬ ∃ (m n : ℕ) (φ : Formula m n), ∀ (G : Type) [Group G] [Fintype G],
      ClassTwo p G → Balanced p G (cap (Fin 8)) → (φ.trueOn G ↔ property p G) := by
  rintro ⟨m,n,φ,h⟩
  obtain ⟨G,H,g,c,fg,fh,k,hw,hc,hg,hh,bg,bh,a,b,⟨R⟩⟩ := witnesses p hp φ.budget
  exact b ((h H hh bh).mp ((φ.equivalent R hw hc).mp ((h G hg bg).mpr a)))

theorem no_infinitary_counting (p : ℕ) [Fact p.Prime] (hp : 2 < p) :
    ¬ ∃ (m : ℕ) (φ : CountingFormula m), ∀ (G : Type) [Group G] [Fintype G],
      ClassTwo p G → Balanced p G (cap (Fin 8)) → (φ.trueOn G ↔ property p G) := by
  rintro ⟨m,φ,h⟩
  obtain ⟨G,H,g,c,fg,fh,k,hw,_,hg,hh,bg,bh,a,b,⟨R⟩⟩ := witnesses p hp m
  exact b ((h H hh bh).mp ((φ.equivalent R hw).mp ((h G hg bg).mpr a)))

end PersistentTrace.Logic
