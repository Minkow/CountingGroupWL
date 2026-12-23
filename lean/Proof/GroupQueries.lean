module
public import Proof.GroupMeter

@[expose] public section

/-!
# Table-only implementation of the cyclic and centralizer tests

The unit and inverse table are found using only products and equality.
Cyclic membership walks through successive products, starting at the unit.
-/
set_option autoImplicit false
namespace PersistentTrace.Encoding.Recognition
open Meter
open scoped commutatorElement

structure Operations (G : Type) [Group G] [DecidableEq G] where
  unit : G
  invTable : Listing.Store G G
  unit_ok : unit = 1
  inv_ok : ∀ x, getD invTable unit x = x⁻¹

namespace Operations
variable {G : Type} [Group G] [DecidableEq G] (e : Listing G)

def first : G := e.seq.head (by
  intro h
  have hx := e.full (1 : G)
  rw [h] at hx
  exact List.not_mem_nil hx)

def select (p : G → Bool) : G := (e.seq.find? p).getD (first e)

omit [DecidableEq G] in
theorem select_ok {p : G → Bool} (h : ∃ i, p i = true) : p (select e p) = true := by
  unfold select
  cases he : e.seq.find? p with
  | none =>
    obtain ⟨i,hi⟩ := h
    exact False.elim (List.find?_eq_none.mp he i (e.full i) hi)
  | some i => exact List.find?_some he

def prepare : Meter (Operations G) :=
  let u := select e (fun a => decide (a * first e = first e))
  let neg := save e (fun x => (⟨select e (fun b => decide (x * b = u)),
    2 * e.seq.length + 1⟩ : Meter G))
  have hu : u = 1 := by
    apply mul_right_cancel (b := first e)
    rw [one_mul]
    exact of_decide_eq_true (select_ok e (p := fun a => decide (a * first e = first e))
      ⟨1,by simp⟩)
  have hv (x : G) : getD neg.value u x = x⁻¹ := by
    apply mul_left_cancel (a := x)
    rw [mul_inv_cancel]
    simp only [neg,read_saved]
    exact (of_decide_eq_true (select_ok e (p := fun b => decide (x*b = u))
      ⟨x⁻¹,by simp [hu]⟩)).trans hu
  ⟨⟨u,neg.value,hu,hv⟩, 2*e.seq.length + 1 + neg.work⟩

def prepareCost (m : ℕ) := 2*m + 1 + loop m (2*m + 1)

theorem prepare_bound : (prepare e).work ≤ prepareCost e.seq.length := by
  unfold prepare prepareCost
  dsimp only
  apply Nat.add_le_add_left
  apply save_bound
  exact fun _ => le_rfl

variable (o : Operations G)
def comm (x y : G) : G :=
  (x*y) * getD o.invTable o.unit x * getD o.invTable o.unit y

@[simp] theorem comm_eq (x y : G) : o.comm x y = ⁅x,y⁆ := by
  rw [comm,o.inv_ok,o.inv_ok,commutatorElement_def]

def walk (c x : G) : ℕ → G → Meter Bool
  | 0, _ => ⟨false,1⟩
  | k+1, z =>
    let next := walk c x k (z*c)
    ⟨decide (z = x) || next.value, next.work + 3⟩

theorem walk_iff (c x z : G) (k : ℕ) :
    (walk c x k z).value = true ↔ ∃ j < k, z*c^j = x := by
  induction k generalizing z with
  | zero => simp [walk]
  | succ k ih =>
    rw [walk]
    simp only [Bool.or_eq_true,decide_eq_true_eq,ih]
    constructor
    · rintro (rfl | ⟨j,hj,he⟩)
      · exact ⟨0,Nat.zero_lt_succ _,by simp⟩
      · exact ⟨j+1,Nat.succ_lt_succ hj,by rw [pow_succ',← mul_assoc,he]⟩
    · rintro ⟨_|j,hj,he⟩
      · exact Or.inl (by simpa using he)
      · exact Or.inr ⟨j,Nat.lt_of_succ_lt_succ hj, by rwa [pow_succ',← mul_assoc] at he⟩

theorem walk_work (c x z : G) (k : ℕ) : (walk c x k z).work = 3*k+1 := by
  induction k generalizing z with
  | zero => simp [walk]
  | succ k ih => simp only [walk,ih]; omega

def power (c x : G) : Meter Bool := walk c x e.seq.length o.unit

def Jtest (c x : G) : Meter Bool :=
  every e.seq fun y =>
    let h := power e o c (o.comm x y)
    ⟨h.value, h.work + 5⟩

def direct (c x : G) : Meter Bool :=
  someOf e.seq fun b => both (Jtest e o c b)
    (every e.seq fun y => guard (Jtest e o c y) ⟨decide (o.comm (x*b) y = o.unit),7⟩)

def jCost (m : ℕ) := loop m (3*m+1+5)
def directionCost (m : ℕ) := loop m (jCost m + loop m (jCost m + 7 + 2) + 1)

theorem power_work (c x : G) : (power e o c x).work = 3*e.seq.length + 1 := walk_work _ _ _ _

theorem J_bound (c x : G) : (Jtest e o c x).work ≤ jCost e.seq.length :=
  every_bound _ _ (fun _ => Nat.add_le_add_right (power_work _ _ _ _).le _)

theorem direct_bound (c x : G) : (direct e o c x).work ≤ directionCost e.seq.length := by
  unfold direct directionCost
  apply someOf_bound
  intro b
  rw [both_work]
  apply Nat.add_le_add_right
  refine Nat.add_le_add (J_bound _ _ _ _) (every_bound _ _ ?_)
  intro y
  rw [guard_work]
  exact Nat.add_le_add_right (Nat.add_le_add_right (J_bound _ _ _ _) _) _

variable [Fintype G]

theorem power_iff (c x : G) : (power e o c x).value = true ↔ shortPow c x := by
  rw [power,walk_iff,e.length,o.unit_ok]
  simp only [one_mul]
  exact ⟨fun ⟨j,hj,he⟩ => ⟨⟨j,hj⟩,he⟩,fun ⟨j,he⟩ => ⟨j,j.isLt,he⟩⟩

theorem J_iff (c x : G) : (Jtest e o c x).value = true ↔ shortJ c x := by
  simp only [Jtest,all_iff,comm_eq,power_iff,shortJ]

theorem direct_iff (c x : G) : (direct e o c x).value = true ↔ shortDirection c x := by
  simp only [direct,exists_iff,both_iff,J_iff,all_iff,guard_iff,comm_eq,o.unit_ok,
    decide_eq_true_eq,shortDirection]
end Operations
end PersistentTrace.Encoding.Recognition
