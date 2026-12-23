module
public import Proof.FourierMonomials
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

/-! Explicit ordinary PC scripts.

A script records the newest line at the head. The only noninput rules
are binary linear combination and multiplication by one variable. All
equalities are polynomial equalities. The span operation below is proved
using these binary rules and carries its full line cost. -/

noncomputable section
namespace PersistentTrace.Fourier.PC
set_option autoImplicit false
open MvPolynomial Module
open scoped Classical
universe u
variable {F : Type u} [Field F] {σ : Type}
    {Ax : MvPolynomial σ F → Prop} {D : ℕ}
    {P Q : MvPolynomial σ F} {l : List (MvPolynomial σ F)}

/-- Inference from lines already recorded in the script. -/
inductive Step (Ax : MvPolynomial σ F → Prop) (D : ℕ) (l : List (MvPolynomial σ F)) :
    MvPolynomial σ F → Prop
  | ax {P : MvPolynomial σ F} (h : Ax P) (hd : Degree D P) : Step Ax D l P
  | lin {P Q : MvPolynomial σ F} (a b : F) (hp : P ∈ l) (hq : Q ∈ l) (hd : Degree D (a • P + b • Q)) :
      Step Ax D l (a • P + b • Q)
  | mul {P : MvPolynomial σ F} (x : σ) (hp : P ∈ l) (hd : Degree D (X x * P)) : Step Ax D l (X x * P)

inductive Script (Ax : MvPolynomial σ F → Prop) (D : ℕ) : List (MvPolynomial σ F) → Prop
  | nil : Script Ax D []
  | cons {P : MvPolynomial σ F} {l : List (MvPolynomial σ F)} (prev : Script Ax D l) (step : Step Ax D l P) : Script Ax D (P :: l)

theorem Step.degree (h : Step Ax D l P) : Degree D P := by cases h <;> assumption

theorem Script.degree (h : Script Ax D l) (hp : P ∈ l) : Degree D P := by
  induction h with
  | nil => cases hp
  | cons _ step ih =>
    rcases List.mem_cons.mp hp with rfl | h'
    · exact step.degree
    · exact ih h'

theorem Script.sound (h : Script Ax D l) (hp : P ∈ l) : PC Ax (Degree D) P := by
  induction h generalizing P with
  | nil => cases hp
  | cons _ step ih =>
    rcases List.mem_cons.mp hp with rfl | h'
    · cases step with
      | ax h hd => exact .ax h hd
      | lin a b ha hb hd =>
        exact .lin a b (ih ha) (ih hb) (by rw [smul_eq_C_mul, smul_eq_C_mul]) hd
      | mul x ha hd => exact .mul (ih ha) ⟨x,rfl⟩ rfl hd
    · exact ih h'

/-- An extension has the requested line on top and keeps all previously
available lines. -/
def Extend (Ax : MvPolynomial σ F → Prop) (D : ℕ) (l : List (MvPolynomial σ F))
    (k : ℕ) (P : MvPolynomial σ F) : Prop :=
  ∃ t : List (MvPolynomial σ F), Script Ax D (P :: t) ∧
    l ⊆ t ∧ (P :: t).length ≤ l.length + k

theorem extend_sum (h : Script Ax D l) (h₀ : Q ∈ l) (s : Finset (MvPolynomial σ F))
    (hs : ∀ x ∈ s, x ∈ l) (f : MvPolynomial σ F → F) :
    Extend Ax D l (s.card + 1) (∑ i ∈ s, f i • i) := by
  induction s using Finset.induction_on with
  | empty =>
    have hz : (0:F) • Q + (0:F) • Q = 0 := by simp
    have step := Step.lin (Ax := Ax) (D := D) 0 0 h₀ h₀ (by rw [hz]; simp [Degree])
    rw [hz] at step
    rw [Finset.sum_empty]
    exact ⟨l,.cons h step,List.Subset.refl _,by simp⟩
  | @insert x s hx ih =>
    obtain ⟨t,ht,hl,hk⟩ := ih fun y hy => hs _ (Finset.mem_insert_of_mem hy)
    let Z := ∑ i ∈ s, f i • i
    have hZ : Z ∈ Z :: t := List.mem_cons_self
    have hX : x ∈ Z :: t := List.mem_cons_of_mem _ (hl (hs _ (Finset.mem_insert_self _ _)))
    have hd : Degree D (f x • x + (1:F) • Z) := by
      rw [one_smul]
      exact (totalDegree_add _ _).trans
        (max_le ((totalDegree_smul_le _ _).trans (ht.degree hX)) (ht.degree hZ))
    have hstep := Step.lin (Ax := Ax) (f x) 1 hX hZ hd
    rw [one_smul] at hstep
    rw [Finset.sum_insert hx, Finset.card_insert_of_notMem hx]
    refine ⟨Z::t,.cons ht hstep,fun _ hi => List.mem_cons_of_mem _ (hl hi),?_⟩
    simpa [Nat.add_assoc] using Nat.succ_le_succ hk

theorem extend_span (h : Script Ax D l) (h₀ : Q ∈ l) {s : Finset (MvPolynomial σ F)}
    (hs : ∀ x ∈ s, x ∈ l) (hp : P ∈ Submodule.span F (s : Set (MvPolynomial σ F))) :
    Extend Ax D l (s.card + 1) P := by
  obtain ⟨f,_,rfl⟩ := Submodule.mem_span_finset.mp hp
  exact extend_sum h h₀ s hs f

end PersistentTrace.Fourier.PC
