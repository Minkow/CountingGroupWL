module
public import Proof.FourierCalculus
public import Mathlib.Algebra.BigOperators.Group.List.Basic

@[expose] public section

/-! Boolean read-once oblivious algebraic branching programs, including
direct sum and tensor product in a fixed order. All entries of the programs
constructed here belong to {0,1,-1}. The state sets are finite, so each
transition is an explicit square matrix. -/
noncomputable section
namespace PersistentTrace.RO
set_option autoImplicit false
open scoped Classical

abbrev Fn (X F : Type) := (X → Bool) → F

structure Order (X : Type) where
  vars : List X
  unique : vars.Nodup
  complete : ∀ x, x ∈ vars

variable {X F S T : Type} [Field F]

def Signed (c : F) : Prop := c = 0 ∨ c = 1 ∨ c = -1

@[simp] theorem sign₀ : Signed (0 : F) := .inl rfl
@[simp] theorem sign₁ : Signed (1 : F) := .inr (.inl rfl)
@[simp] theorem signNeg : Signed (-1 : F) := .inr (.inr rfl)
theorem Signed.neg {c : F} (h : Signed c) : Signed (-c) := by
  rcases h with rfl|rfl|rfl <;> simp
theorem Signed.mul {a b : F} (h : Signed a) (g : Signed b) : Signed (a*b) := by
  rcases h with rfl|rfl|rfl <;> simp [g, g.neg]

structure Machine (X F S : Type) [Field F] where
  start : S → F
  step : X → Bool → S → S → F
  stop : S → F
  start_ok : ∀ i, Signed (start i)
  step_ok : ∀ x b i j, Signed (step x b i j)
  stop_ok : ∀ i, Signed (stop i)

namespace Machine
variable [Fintype S] [Fintype T]

/-- Right-to-left evaluation of the selected matrix product against the
final column. Variables are read left-to-right on a path. -/
def walk (P : Machine X F S) (b : X → Bool) : List X → S → F
  | [], i => P.stop i
  | x::xs, i => ∑ j, P.step x (b x) i j * P.walk b xs j

def eval (P : Machine X F S) (o : Order X) : Fn X F :=
  fun b => ∑ i, P.start i * P.walk b o.vars i

def opposite (P : Machine X F S) : Machine X F S :=
  { P with start := fun i => - P.start i, start_ok := fun i => (P.start_ok i).neg }

def sum (P : Machine X F S) (Q : Machine X F T) : Machine X F (S ⊕ T) where
  start := Sum.elim P.start Q.start
  step x b i j := match i,j with
    | .inl a, .inl c => P.step x b a c
    | .inr a, .inr c => Q.step x b a c
    | _, _ => 0
  stop := Sum.elim P.stop Q.stop
  start_ok i := by cases i with
    | inl a => exact P.start_ok a
    | inr a => exact Q.start_ok a
  step_ok x b i j := by
    cases i <;> cases j <;> first | exact P.step_ok x b _ _ | exact Q.step_ok x b _ _ | exact sign₀
  stop_ok i := by cases i with
    | inl a => exact P.stop_ok a
    | inr a => exact Q.stop_ok a

def prod (P : Machine X F S) (Q : Machine X F T) : Machine X F (S × T) where
  start i := P.start i.1 * Q.start i.2
  step x b i j := P.step x b i.1 j.1 * Q.step x b i.2 j.2
  stop i := P.stop i.1 * Q.stop i.2
  start_ok i := (P.start_ok i.1).mul (Q.start_ok i.2)
  step_ok x b i j := (P.step_ok x b i.1 j.1).mul (Q.step_ok x b i.2 j.2)
  stop_ok i := (P.stop_ok i.1).mul (Q.stop_ok i.2)

theorem opposite_eval (P : Machine X F S) (o : Order X) :
    P.opposite.eval o = -P.eval o := by
  have hw (b : X → Bool) (l : List X) (i : S) : P.opposite.walk b l i = P.walk b l i := by
    induction l generalizing i with
    | nil => rfl
    | cons x l ih => simp only [walk, ih]; rfl
  ext b
  simp only [eval, Pi.neg_apply, hw]
  simp [opposite, Finset.sum_neg_distrib]

theorem sum_eval (P : Machine X F S) (Q : Machine X F T) (o : Order X) :
    (P.sum Q).eval o = P.eval o + Q.eval o := by
  have L (b : X → Bool) (l : List X) (i : S) : (P.sum Q).walk b l (.inl i) = P.walk b l i := by
    induction l generalizing i with
    | nil => rfl
    | cons x l ih =>
      rw [walk, Fintype.sum_sum_type, walk]
      simp_rw [ih]
      simp [sum]
  have R (b : X → Bool) (l : List X) (i : T) : (P.sum Q).walk b l (.inr i) = Q.walk b l i := by
    induction l generalizing i with
    | nil => rfl
    | cons x l ih =>
      rw [walk, Fintype.sum_sum_type, walk]
      simp_rw [ih]
      simp [sum]
  ext b
  simp only [eval, Pi.add_apply, Fintype.sum_sum_type, L, R]
  rfl

theorem prod_eval (P : Machine X F S) (Q : Machine X F T) (o : Order X) :
    (P.prod Q).eval o = P.eval o * Q.eval o := by
  have hw (b : X → Bool) (l : List X) (i : S × T) :
      (P.prod Q).walk b l i = P.walk b l i.1 * Q.walk b l i.2 := by
    induction l generalizing i with
    | nil => rfl
    | cons x l ih =>
      rw [walk, Fintype.sum_prod_type, walk, walk, Finset.sum_mul_sum]
      simp_rw [ih]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      exact mul_mul_mul_comm _ _ _ _
  ext b
  simp only [eval, Pi.mul_apply, Fintype.sum_prod_type, hw, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  exact mul_mul_mul_comm _ _ _ _

end Machine

/-- The function has an explicit machine in the prescribed common order. -/
def Width (o : Order X) (w : ℕ) (f : Fn X F) : Prop :=
  ∃ (S : Type) (_ : Fintype S) (P : Machine X F S), Fintype.card S ≤ w ∧ P.eval o = f

namespace Width
variable {o : Order X} {w v : ℕ} {f g : Fn X F}

theorem mono (h : Width o w f) (e : w ≤ v) : Width o v f := by
  obtain ⟨S, hS, P, hp, hP⟩ := h
  exact ⟨S, hS, P, hp.trans e, hP⟩

theorem neg (h : Width o w f) : Width o w (-f) := by
  obtain ⟨S, hS, P, hp, rfl⟩ := h
  exact ⟨S, hS, P.opposite, hp, P.opposite_eval o⟩

theorem add (h : Width o w f) (k : Width o v g) : Width o (w+v) (f+g) := by
  obtain ⟨S, hS, P, hp, rfl⟩ := h
  obtain ⟨T, hT, Q, hq, rfl⟩ := k
  exact ⟨S ⊕ T, inferInstance, P.sum Q, by rw [Fintype.card_sum]; omega, P.sum_eval Q o⟩

theorem sub (h : Width o w f) (k : Width o v g) : Width o (w+v) (f-g) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

theorem mul (h : Width o w f) (k : Width o v g) : Width o (w*v) (f*g) := by
  obtain ⟨S, hS, P, hp, rfl⟩ := h
  obtain ⟨T, hT, Q, hq, rfl⟩ := k
  exact ⟨S × T, inferInstance, P.prod Q, by rw [Fintype.card_prod]; exact Nat.mul_le_mul hp hq,
    P.prod_eval Q o⟩

end Width
end PersistentTrace.RO
