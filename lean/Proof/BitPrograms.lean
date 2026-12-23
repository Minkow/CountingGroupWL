module
public import Proof.Program
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

/-! Width-one assignment tests, width-two partial sums, and the
width-p automaton for modular equations. -/
noncomputable section
namespace PersistentTrace.RO
set_option autoImplicit false
open scoped Classical
variable {X F : Type} [Field F]

def lit (F : Type) [Field F] (x : X) : Fn X F := fun b => Fourier.bit F b x

def mask (F : Type) [Field F] (s : Finset X) : Fn X F :=
  fun b => if ∀ x ∈ s, b x = true then 1 else 0

@[simp] theorem mask_empty : mask F (∅ : Finset X) = 1 := by ext; simp [mask]
@[simp] theorem mask_single (x : X) : mask F {x} = lit F x := by
  ext; simp [mask, lit, Fourier.bit]

theorem mask_union [DecidableEq X] (s t : Finset X) : mask F (s ∪ t) = mask F s * mask F t := by
  ext b
  by_cases hs : ∀ x ∈ s, b x = true
  · by_cases ht : ∀ x ∈ t, b x = true
    · have h : ∀ x ∈ s ∪ t, b x = true := fun x hx =>
        (Finset.mem_union.mp hx).elim (hs x) (ht x)
      simp only [mask, Pi.mul_apply, ite_eq_left h, ite_eq_left hs, ite_eq_left ht, one_mul]
    · have h : ¬ ∀ x ∈ s ∪ t, b x = true := fun hu => ht fun x hx =>
        hu x (Finset.mem_union_right _ hx)
      simp only [mask, Pi.mul_apply, ite_eq_right h, ite_eq_right ht, mul_zero]
  · have h : ¬ ∀ x ∈ s ∪ t, b x = true := fun hu => hs fun x hx =>
      hu x (Finset.mem_union_left _ hx)
    simp only [mask, Pi.mul_apply, ite_eq_right h, ite_eq_right hs, zero_mul]

theorem mask_insert [DecidableEq X] (x : X) (s : Finset X) :
    mask F (insert x s) = lit F x * mask F s := by
  rw [← Finset.singleton_union, mask_union, mask_single]

theorem mask_weaken [DecidableEq X] {s t : Finset X} (h : s ⊆ t) :
    mask F s * mask F t = mask F t := by
  rw [← mask_union, Finset.union_eq_right.mpr h]

theorem Order.sum [Fintype X] (o : Order X) {R : Type} [AddCommMonoid R] (u : X → R) :
    (o.vars.map u).sum = ∑ i, u i := by
  rw [← List.sum_toFinset u o.unique]
  have he : o.vars.toFinset = Finset.univ := by ext; simp [o.complete]
  rw [he]

def guardMachine (F : Type) [Field F] (s : Finset X) : Machine X F Unit where
  start _ := 1
  step x b _ _ := if x ∈ s → b = true then 1 else 0
  stop _ := 1
  start_ok _ := sign₁
  step_ok x b _ _ := by split <;> simp
  stop_ok _ := sign₁

theorem width_mask (o : Order X) (s : Finset X) : Width o 1 (mask F s) := by
  let P := guardMachine F s
  refine ⟨Unit, inferInstance, P, by simp, ?_⟩
  ext b
  have e (l : List X) : P.walk b l () = if ∀ x ∈ l, x ∈ s → b x = true then 1 else 0 := by
    induction l with
    | nil => simp [P, Machine.walk, guardMachine]
    | cons x l ih =>
      rw [Machine.walk, Fintype.sum_unique]
      change (if x ∈ s → b x = true then (1 : F) else 0) * P.walk b l () = _
      simp only [ih, List.forall_mem_cons]
      split_ifs <;> simp_all
  change (∑ i, P.start i * P.walk b o.vars i) = _
  rw [Fintype.sum_unique]
  change 1 * P.walk b o.vars () = _
  rw [one_mul, e]
  simp [mask, o.complete]

theorem width_lit (o : Order X) (x : X) : Width o 1 (lit F x) := by
  rw [← mask_single]
  exact width_mask o _

theorem width_one (o : Order X) : Width o 1 (1 : Fn X F) := by
  simpa using width_mask (F := F) o ∅

def accumulator (c : F) (w : X → Bool → F) (hc : Signed c)
    (hw : ∀ x b, Signed (w x b)) : Machine X F Bool where
  start i := if i then 1 else 0
  step x b i j := if i = j then 1 else if i then w x b else 0
  stop i := if i then c else 1
  start_ok i := by cases i <;> simp
  step_ok x b i j := by cases i <;> cases j <;> simp [hw]
  stop_ok i := by cases i <;> simp [hc]

theorem width_affine [Fintype X] (o : Order X) (c : F) (w : X → Bool → F) (hc : Signed c)
    (hw : ∀ x b, Signed (w x b)) :
    Width o 2 (fun b => c + ∑ x, w x (b x)) := by
  let P := accumulator c w hc hw
  refine ⟨Bool, inferInstance, P, by simp, ?_⟩
  ext b
  have e (l : List X) : P.walk b l false = 1 ∧
      P.walk b l true = c + (l.map fun x => w x (b x)).sum := by
    induction l with
    | nil => simp [P, Machine.walk, accumulator]
    | cons x l ih =>
      rw [Machine.walk, Machine.walk, Fintype.sum_bool, Fintype.sum_bool, ih.1, ih.2]
      simp [P, accumulator]
      abel
  rw [Machine.eval, Fintype.sum_bool, (e o.vars).1, (e o.vars).2, o.sum]
  simp [P, accumulator]

def partialSum (F : Type) [Field F] (s : Finset X) : Fn X F := ∑ x ∈ s, lit F x

theorem width_partial [Fintype X] (o : Order X) (s : Finset X) :
    Width o 2 (partialSum F s) := by
  let w := fun (x : X) (b : Bool) => if x ∈ s ∧ b = true then (1 : F) else 0
  have e : partialSum F s = fun b => 0 + ∑ x, w x (b x) := by
    ext b
    simp only [partialSum, Finset.sum_apply, zero_add, w, lit, Fourier.bit, ite_and]
    rw [← Finset.sum_filter]
    simp
  rw [e]
  exact width_affine o _ _ sign₀ (by intro x b; unfold w; split <;> simp)

variable {R : Type} [Field R] [Fintype R]

def accepts (F : Type) [Field F] (r : (X → Bool) → R) : Fn X F :=
  fun b => if r b = 0 then 1 else 0

def residueMachine (F : Type) [Field F] (c : R) (w : X → Bool → R) : Machine X F R where
  start i := if i = c then 1 else 0
  step x b i j := if j = i + w x b then 1 else 0
  stop i := if i = 0 then 1 else 0
  start_ok i := by split <;> simp
  step_ok x b i j := by split <;> simp
  stop_ok i := by split <;> simp

theorem width_accepts [Fintype X] (o : Order X) (c : R) (w : X → Bool → R) :
    Width o (Fintype.card R) (accepts F (fun b => c + ∑ i, w i (b i))) := by
  let P := residueMachine F c w
  refine ⟨R, inferInstance, P, le_rfl, ?_⟩
  ext b
  have e (l : List X) (i : R) : P.walk b l i =
      if i + (l.map fun x => w x (b x)).sum = 0 then 1 else 0 := by
    induction l generalizing i with
    | nil => simp [P, Machine.walk, residueMachine]
    | cons x l ih =>
      rw [Machine.walk]
      simp_rw [ih]
      simp only [P, residueMachine, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, List.map_cons, List.sum_cons, add_assoc]
  rw [Machine.eval]
  simp_rw [e, o.sum]
  simp only [P, residueMachine, accepts, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

end PersistentTrace.RO
