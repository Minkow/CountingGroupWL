module
public import Proof.FPCSeparation

@[expose] public section

/-! Complete counting types of pointed finite multiplication tables.
The conjunction constructor takes a small index type. We therefore index
the separating formulas by tables on finite ordinals and their tuples. -/
noncomputable section
namespace PersistentTrace.Logic.Translation
open scoped Classical
set_option autoImplicit false

variable {k : ℕ} {G H : Type} [Group G] [Group H]

abbrev Profile (k : ℕ) := CountingFormula k → Prop

def profile (x : Fin k → G) : Profile k := fun φ => CountingFormula.holds G φ x

theorem same_iff {x : Fin k → G} {y : Fin k → H} (h : profile x = profile y)
    (φ : CountingFormula k) : CountingFormula.holds G φ x ↔ CountingFormula.holds H φ y :=
  iff_of_eq (congrFun h φ)

/-- Only the ternary relation and equality are used, even when renaming a table. -/
theorem rename (e : G ≃* H) (x : Fin k → G) (φ : CountingFormula k) :
    CountingFormula.holds G φ x ↔ CountingFormula.holds H φ (e ∘ x) := by
  induction φ generalizing x with
  | eq i j => exact e.injective.eq_iff.symm
  | mul i j l =>
    change x i * x j = x l ↔ e (x i) * e (x j) = e (x l)
    rw [← map_mul, e.injective.eq_iff]
  | neg φ ih => exact not_congr (ih x)
  | conj I φ ih => exact forall_congr' fun i => ih i x
  | count i test φ ih =>
    rw [CountingFormula.holds, CountingFormula.holds]
    apply iff_of_eq
    apply congrArg test
    apply Nat.card_congr
    refine e.toEquiv.subtypeEquiv (fun a => ?_)
    have b := ih (Function.update x i a)
    rw [Function.comp_update] at b
    exact b

/-- All relevant pointed structures have small representatives. The collection
of formulas or profiles themselves need not belong to the small universe. -/
structure Pointed (k : ℕ) where
  size : ℕ
  algebra : Group (Fin size)
  point : Fin k → Fin size

def Pointed.typeOf (s : Pointed k) : Profile k :=
  let _ := s.algebra
  profile s.point

theorem represented [Finite G] (x : Fin k → G) : ∃ s : Pointed k, s.typeOf = profile x := by
  let _ := Fintype.ofFinite G
  let e := (Fintype.equivFin G).symm
  let _ := e.group
  let _ := e.mul
  let f := e.mulEquiv
  refine ⟨⟨_, e.group, f.symm ∘ x⟩, ?_⟩
  funext φ
  apply propext
  have h := rename f (f.symm ∘ x) φ
  rw [show f ∘ (f.symm ∘ x) = x from funext fun j => f.apply_symm_apply (x j)] at h
  exact h

/-- A clause true of the requested profile and excluding the rival whenever
they disagree. Negation permits either orientation of the separating test. -/
def clause (u v : Profile k) : CountingFormula k :=
  if h : u = v then .conj Empty Empty.elim else
    let φ := (Function.ne_iff.mp h).choose
    if u φ then φ else .neg φ

theorem clause_left (x : Fin k → G) (v : Profile k) :
    CountingFormula.holds G (clause (profile x) v) x := by
  unfold clause
  split
  · exact fun i => i.elim
  · dsimp only
    split
    · assumption
    · assumption

theorem clause_right (u : Profile k) (x : Fin k → G)
    (h : CountingFormula.holds G (clause u (profile x)) x) : u = profile x := by
  by_contra hn
  have e := (Function.ne_iff.mp hn).choose_spec
  rw [clause, dite_eq_right hn] at h
  dsimp only at h
  apply e
  split at h
  next a => exact propext ⟨fun _ => h,fun _ => a⟩
  next a => exact propext ⟨fun b => (a b).elim, fun b => (h b).elim⟩

def characteristic (u : Profile k) : CountingFormula k :=
  .conj (Pointed k) (fun s => clause u s.typeOf)

theorem characteristic_iff [Finite G] (u : Profile k) (x : Fin k → G) :
    CountingFormula.holds G (characteristic u) x ↔ profile x = u := by
  constructor
  · intro h
    obtain ⟨s,hs⟩ := represented x
    have a : CountingFormula.holds G (clause u s.typeOf) x := h s
    rw [hs] at a
    exact (clause_right u x a).symm
  · rintro rfl
    exact fun s => clause_left x s.typeOf

/-- Counting the extensions of a fixed type recovers its entire fiber size.
No enumeration of the ambient collection of types is needed. -/
theorem fiber_count [Finite G] [Finite H] {x : Fin k → G} {y : Fin k → H}
    (h : profile x = profile y) (i : Fin k) (u : Profile k) :
    Nat.card {a : G // profile (Function.update x i a) = u} =
      Nat.card {b : H // profile (Function.update y i b) = u} := by
  let r := Nat.card {a : G // profile (Function.update x i a) = u}
  have e := same_iff h (.count i (fun t => r = t) (characteristic u))
  simp only [CountingFormula.holds, characteristic_iff] at e
  exact e.mp rfl

theorem rebind [Finite G] [Finite H] {x : Fin k → G} {y : Fin k → H}
    (h : profile x = profile y) (i : Fin k) :
    ∃ e : G ≃ H, ∀ a, profile (Function.update x i a) = profile (Function.update y i (e a)) := by
  let _ := Fintype.ofFinite G
  let _ := Fintype.ofFinite H
  let f := fun a => profile (Function.update x i a)
  let g := fun b => profile (Function.update y i b)
  let pairs (u : Profile k) : {a // f a = u} ≃ {b // g b = u} :=
    Fintype.equivOfCardEq (by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
      exact fiber_count h i u)
  exact ⟨Equiv.ofFiberEquiv pairs, fun a => (Equiv.ofFiberEquiv_map pairs a).symm⟩

end PersistentTrace.Logic.Translation
