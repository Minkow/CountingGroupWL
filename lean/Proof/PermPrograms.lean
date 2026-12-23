module
public import Proof.Shared
public import Proof.PortPC
public import Proof.FourierMonomials

@[expose] public section

/-! Compile every bounded assignment test from the ordinary uncolored
axioms. A common pool of lines suffices for all tests, including those
reused as premises in later tests. -/
noncomputable section
namespace PersistentTrace.RO
set_option autoImplicit false
open scoped Classical
open MvPolynomial Tests Fourier PersistentTrace.RO.System
variable {A B F : Type} [Field F]
variable [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
variable {D w : ℕ}

def interpret (P : MvPolynomial (A × B) F) : Fn (A × B) F := fun b => eval (bit F b) P

def permutation (F : Type) [Field F] (o : Order (A × B)) (w : ℕ) (hw : 1 ≤ w)
    (bad : Finset (A × B) → Prop) : System (A × B) F where
  order := o
  width := w
  ax f := ∃ P, PermAxiom bad P ∧ interpret P = f
  positive := hw
  boolean := by
    obtain ⟨i⟩ : Nonempty (A × B) := inferInstance
    refine ⟨_, .boolean i, ?_⟩
    ext b; cases h : b i <;> simp [interpret, bit, h]

omit [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] in
theorem interpret_assign (s : Finset (A × B)) :
    interpret (assignPoly F s) = mask F s := by
  induction s using Finset.induction_on with
  | empty => ext b; simp [interpret]
  | @insert x s hx ih =>
    rw [assign_insert F _ _ hx, mask_insert, ← ih]
    ext b; simp [interpret, lit]

variable {bad : Finset (A × B) → Prop} {o : Order (A × B)} {hw : 1 ≤ w}
variable {S : Pool (A × B) F}


omit [Nonempty A] [Nonempty B] [Fintype A] [Fintype B] in
theorem width_sum_index {X I : Type} [Fintype X] [Fintype I]
    (o' : Order X) {f : I → X} (h : Function.Injective f) :
    Width o' 2 (∑ i, lit F (f i)) := by
  have e := width_partial (F := F) o' (Finset.univ.image f)
  rwa [partialSum, Finset.sum_image h.injOn] at e

theorem row_input (hw' : 3 ≤ w) (a : A) :
    (permutation F o w hw bad).Cost S 1 ((∑ b : B, lit F (a,b)) - 1) := by
  apply Cost.ax
  · refine ⟨_, .row a, ?_⟩
    ext v
    simp [interpret, lit, Finset.sum_apply]
  · exact ((width_sum_index o (f := fun b : B => (a,b)) (by intro x y h; exact congrArg Prod.snd h)).sub
      (width_one o)).mono hw'

theorem column_input (hw' : 3 ≤ w) (b : B) :
    (permutation F o w hw bad).Cost S 1 ((∑ a : A, lit F (a,b)) - 1) := by
  apply Cost.ax
  · refine ⟨_, .column b, ?_⟩
    ext v
    simp [interpret, lit, Finset.sum_apply]
  · exact ((width_sum_index o (f := fun a : A => (a,b)) (by intro x y h; exact congrArg Prod.fst h)).sub
      (width_one o)).mono hw'

theorem input_mask {s : Finset (A × B)} (h : PermAxiom bad (assignPoly F s)) :
    (permutation F o w hw bad).Cost S 1 (mask F s) :=
  Cost.ax _ ⟨_, h, interpret_assign s⟩ ((width_mask o _).mono hw)

def testsBudget (A B : Type) [Fintype A] [Fintype B] (D : ℕ) :=
  (Fintype.card (A × B) + 1)^D * (Fintype.card A + Fintype.card B + 4)

private theorem mem_monomials {X : Type} [Fintype X] {m : X →₀ ℕ}
    (h : m.degree ≤ D) : m ∈ monomials X D := by
  obtain ⟨u, hu⟩ := exponent_word _ h
  exact Finset.mem_image.mpr ⟨u, Finset.mem_univ _, hu⟩

theorem compile_tests (F : Type) [Field F] (o : Order (A × B)) (hw : 1 ≤ w) (hw' : 3 ≤ w)
    (bad : Finset (A × B) → Prop) (D : ℕ) :
    ∃ S : Pool (A × B) F, S.card ≤ testsBudget A B D ∧
      ∀ s, Exclude bad D s → (permutation F o w hw bad).Derived S (mask F s) := by
  let I := (monomials (A × B) D).image Finsupp.support
  let C := permutation F o w hw bad
  let N := Fintype.card A + Fintype.card B + 4
  have bounded (s : Finset (A × B)) (h : Exclude bad D s) : s ∈ I := by
    have e : (Tests.exponent s).degree = s.card := by simp [Tests.exponent]
    exact Finset.mem_image.mpr ⟨_, mem_monomials (e.le.trans h.bound), exponent_support s⟩
  have progress (S : Pool (A × B) F) :
      (∃ i, Exclude bad D i ∧ ¬ C.Derived S (mask F i)) →
      ∃ j, Exclude bad D j ∧ ¬ C.Derived S (mask F j) ∧ C.Cost S N (mask F j) := by
    rintro ⟨s, hs, hn⟩
    induction hs with
    | rowConflict a b c h hb =>
      refine ⟨_, .rowConflict a b c h hb, hn, Cost.mono (n := 1) ?_ (by unfold N; omega)⟩
      apply input_mask
      rw [assign_insert _ _ _ (by simp [h]), assign_singleton]
      exact .rowConflict _ h
    | columnConflict b a c h hb =>
      refine ⟨_, .columnConflict b a c h hb, hn, Cost.mono (n := 1) ?_ (by unfold N; omega)⟩
      apply input_mask
      rw [assign_insert _ _ _ (by simp [h]), assign_singleton]
      exact .columnConflict _ h
    | forbidden hb hd =>
      refine ⟨_, .forbidden hb hd, hn, Cost.mono (n := 1) ?_ (by unfold N; omega)⟩
      apply input_mask
      rw [assign_monomial]
      exact .forbidden _ (by rwa [exponent_support])
    | @weaken s t h hst hb ih =>
      by_cases hd : C.Derived S (mask F s)
      · have ht : C.Fits (mask F t) := (width_mask o t).mono hw
        have mul := hd.cost.mul ht (by rwa [mask_weaken hst])
        rw [mask_weaken hst] at mul
        exact ⟨_, .weaken h hst hb, hn, mul.mono (by unfold N; omega)⟩
      exact ih hd
    | @row s a hb hp ih =>
      by_cases hh : ∀ b : B, C.Derived S (mask F (insert (a,b) s))
      · have elim := cost_eliminate (C := C) (S := S) (n := 0) (fun b : B => (a,b))
          (fun _ _ he => congrArg Prod.snd he) (width_mask o s) (by simpa [C, permutation])
          (row_input hw' a) (fun b => by rw [← mask_insert]; exact (hh b).cost)
        exact ⟨_, .row a hb hp, hn, elim.mono (by unfold N; omega)⟩
      obtain ⟨b,hb⟩ := not_forall.mp hh
      exact ih b hb
    | @column s b hb hp ih =>
      by_cases hh : ∀ a : A, C.Derived S (mask F (insert (a,b) s))
      · have elim := cost_eliminate (C := C) (S := S) (n := 0) (fun a : A => (a,b))
          (fun _ _ he => congrArg Prod.fst he) (width_mask o s) (by simpa [C, permutation])
          (column_input hw' b) (fun a => by rw [← mask_insert]; exact (hh a).cost)
        exact ⟨_, .column b hb hp, hn, elim.mono (by unfold N; omega)⟩
      obtain ⟨a,ha⟩ := not_forall.mp hh
      exact ih a ha
  obtain ⟨S, hs, hc⟩ := saturate C I (Exclude bad D) (mask F) N bounded progress
  have hi : I.card ≤ (Fintype.card (A × B) + 1)^D :=
    Finset.card_image_le.trans (monomials_card _ _)
  exact ⟨S, hs.trans (Nat.mul_le_mul_right _ hi), hc⟩

end PersistentTrace.RO
