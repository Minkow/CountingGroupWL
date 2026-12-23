module
public import Proof.GroupDecision
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Index

@[expose] public section

/-!
# Subgroups and commutator rows on an arbitrary class-two table

For a fixed central generator, the number of distinct internal rows
is the index of the radical. This identifies the bounded candidate
test with the subgroup-index formulation independently of the frame.
-/
set_option autoImplicit false
noncomputable section
namespace PersistentTrace.Encoding.Recognition
open scoped commutatorElement

def Central (G : Type) [Group G] := commutator G ≤ Subgroup.center G
namespace Central
variable {G I : Type} [Group G] (h : Central G)

include h in
theorem comm_mem (x y : G) : ⁅x,y⁆ ∈ Subgroup.center G :=
  h (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))

include h in
theorem comm_mul (a b y : G) : ⁅a*b,y⁆ = ⁅a,y⁆ * ⁅b,y⁆ := by
  rw [commutatorElement_mul_left_eq_conj_mul, Subgroup.mem_center_iff.mp (h.comm_mem b y),
    mul_inv_cancel_right,Subgroup.mem_center_iff.mp (h.comm_mem a y)]

def atColumn (y : G) : G →* G where
  toFun x := ⁅x,y⁆
  map_one' := by simp
  map_mul' a b := h.comm_mul a b y

def labels (c : I → G) : Subgroup G where
  carrier := {a | labelDir c a}
  one_mem' := by intro b; simp
  mul_mem' ha hb y := by rw [h.comm_mul]; exact Subgroup.mul_mem _ (ha y) (hb y)
  inv_mem' ha y := by
    change h.atColumn y _ ∈ _
    rw [map_inv]
    exact Subgroup.inv_mem _ (ha y)

theorem label_center (c : I → G) : Subgroup.center G ≤ h.labels c := by
  intro x hx y
  rw [commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp hx y).symm]
  exact Subgroup.one_mem _

theorem labels_normal (c : I → G) : (h.labels c).Normal :=
  Subgroup.Normal.of_commutator_le _ (le_trans h (h.label_center c))

section Finite
variable [Finite G]

theorem J_def (c a : G) : J c a ↔ ∀ b, ⁅a,b⁆ ∈ Subgroup.zpowers c := by
  simp only [J,← mem_powers_iff_mem_zpowers, Submonoid.mem_powers_iff, eq_comm]

def internal (c : G) : Subgroup G where
  carrier := {a | J c a}
  one_mem' := J_one c
  mul_mem' ha hb := (J_def _ _).mpr fun y => by
    rw [h.comm_mul]
    exact Subgroup.mul_mem _ ((J_def _ _).mp ha y) ((J_def _ _).mp hb y)
  inv_mem' ha := (J_def _ _).mpr fun y => by
    change h.atColumn y _ ∈ _
    rw [map_inv]
    exact Subgroup.inv_mem _ ((J_def _ _).mp ha y)

theorem internal_center (c : G) : Subgroup.center G ≤ h.internal c := by
  intro x hx
  apply (J_def _ _).mpr
  intro y
  rw [commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp hx y).symm]
  exact Subgroup.one_mem _

theorem internal_normal (c : G) : (h.internal c).Normal :=
  Subgroup.Normal.of_commutator_le _ (le_trans h (h.internal_center c))

def D (c : G) : Subgroup G := Subgroup.centralizer (h.internal c : Set G) ⊔ h.internal c

theorem D_center (c : G) : Subgroup.center G ≤ h.D c :=
  le_trans (h.internal_center c) le_sup_right

theorem D_normal (c : G) : (h.D c).Normal :=
  Subgroup.Normal.of_commutator_le _ (le_trans h (h.D_center c))

theorem mem_D (c x : G) : x ∈ h.D c ↔ direction c x := by
  let _ := h.internal_normal c
  rw [D,Subgroup.mem_sup_of_normal_right]
  constructor
  · rintro ⟨a,ha,b,hb,rfl⟩
    refine ⟨b⁻¹,(h.internal c).inv_mem hb,?_⟩
    intro y hy
    rw [mul_inv_cancel_right]
    exact commutatorElement_eq_one_iff_mul_comm.mpr
      (Subgroup.mem_centralizer_iff.mp ha y hy).symm
  · rintro ⟨b,hb,he⟩
    refine ⟨x*b,?_,b⁻¹,(h.internal c).inv_mem hb,mul_inv_cancel_right _ _⟩
    exact Subgroup.mem_centralizer_iff.mpr (fun y hy =>
      (commutatorElement_eq_one_iff_mul_comm.mp (he y hy)).symm)

def rowHom (c : G) : h.internal c →* (Fib c → G) where
  toFun a y := ⁅a.val,y.val⁆
  map_one' := by funext y; change ⁅(1:G),y.val⁆ = 1; simp
  map_mul' a b := funext fun y => h.comm_mul a.val b.val y.val

theorem row_ker (c : G) : (h.rowHom c).ker =
    (Subgroup.centralizer (h.internal c : Set G)).subgroupOf (h.internal c) := by
  ext x
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Subgroup.mem_centralizer_iff]
  constructor
  · intro he y hy
    exact (commutatorElement_eq_one_iff_mul_comm.mp
      (show ⁅x.val,y⁆ = 1 from congrFun he (⟨y,hy⟩ : Fib c))).symm
  · intro he
    funext y
    exact commutatorElement_eq_one_iff_mul_comm.mpr (he y.val y.property).symm

theorem index_eq (c : G) :
    (Subgroup.centralizer (h.internal c : Set G)).relIndex (h.internal c) = rowCount c := by
  change ((Subgroup.centralizer (h.internal c : Set G)).subgroupOf (h.internal c)).index = _
  rw [← h.row_ker,Subgroup.index_eq_card]
  exact Nat.card_congr (QuotientGroup.quotientKerEquivRange (h.rowHom c)).toEquiv

theorem line_iff {p : ℕ} [Fact p.Prime] (hp : ∀ x : G, x^p = 1)
    {c d : G} (hc : c ≠ 1) (hd : d ≠ 1) :
    (∃ m : ℕ, c^m = d) ↔ Subgroup.zpowers c = Subgroup.zpowers d := by
  rw [← Submonoid.mem_powers_iff,mem_powers_iff_mem_zpowers]
  constructor
  · intro h
    apply Eq.symm
    apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr h)
    rw [Nat.card_zpowers,Nat.card_zpowers,orderOf_eq_prime (hp c) hc,orderOf_eq_prime (hp d) hd]
  · intro he
    rw [he]
    exact Subgroup.mem_zpowers _
end Finite
end Central
end PersistentTrace.Encoding.Recognition
