module
public import Proof.GroupPrimal
public import Mathlib.Algebra.Module.ZMod

@[expose] public section

/-!
# The elementary abelian quotient of a validated table

Quotient coordinates use any surjective additive map with kernel
the specified direction. The construction below takes the actual
group quotient and equips it with the prime-field vector operations.
-/
set_option autoImplicit false
noncomputable section
namespace PersistentTrace.Encoding.Recognition
open Module
open scoped commutatorElement

structure Coordinates {G : Type} [Group G] (P : G → Prop) (A : Type) [AddCommGroup A] where
  π : G → A
  onto : Function.Surjective π
  add : ∀ a b, π (a*b) = π a + π b
  kernel : ∀ a, π a = 0 ↔ P a

variable {G A : Type} [Group G] [AddCommGroup A] {p : ℕ} [Fact p.Prime]
    {P : G → Prop}

theorem Central.quotient_exists [Finite G] (h : Central G) (hp : ∀ x : G, x^p = 1)
    (c : G) :
    ∃ (A : Type) (_ : AddCommGroup A) (_ : Module (ZMod p) A) (_ : Finite A),
      Nonempty (Coordinates (direction c) A) := by
  let H := h.D c
  let _ : H.Normal := h.D_normal c
  let φ := QuotientGroup.mk' H
  have hc : ∀ x y : G ⧸ H, x*y = y*x := by
    intro x y
    obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective H x
    obtain ⟨b,rfl⟩ := QuotientGroup.mk'_surjective H y
    apply commutatorElement_eq_one_iff_mul_comm.mp
    rw [← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).mpr (h.D_center _ (h.comm_mem a b))
  let _ : CommGroup (G ⧸ H) := { (inferInstance : Group (G ⧸ H)) with mul_comm := hc }
  let V := Additive (G ⧸ H)
  have hn (x : V) : p • x = 0 := by
    obtain ⟨y,rfl⟩ := Additive.ofMul.surjective x
    obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective H y
    rw [← ofMul_pow,← map_pow,hp,map_one,ofMul_one]
  let _ := AddCommGroup.zmodModule hn
  refine ⟨V, inferInstance, inferInstance, inferInstance, ⟨⟨fun a => Additive.ofMul (φ a),
    Additive.ofMul.surjective.comp (QuotientGroup.mk'_surjective H), ?_, ?_⟩⟩⟩
  · intro a b
    rw [map_mul,ofMul_mul]
  · intro a
    change (φ a = 1) ↔ _
    exact (QuotientGroup.eq_one_iff a).trans (h.mem_D c a)

namespace Coordinates
variable (C : Coordinates P A)

@[simp] theorem one : C.π 1 = 0 := by
  have e := C.add 1 1
  rw [one_mul] at e
  exact (add_left_cancel (a := C.π 1) (e.symm.trans (add_zero _).symm))

@[simp] theorem inv (a : G) : C.π a⁻¹ = -C.π a := by
  apply eq_neg_of_add_eq_zero_left
  rw [← C.add,inv_mul_cancel,C.one]

theorem pow (a : G) (k : ℕ) : C.π (a^k) = k • C.π a := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ,C.add,ih,add_nsmul,one_nsmul]

variable [Module (ZMod p) A]

/-- The images are already subspaces, without an extra span operation. -/
def image (D : Subgroup G) : Submodule (ZMod p) A where
  carrier := C.π '' (D : Set G)
  zero_mem' := ⟨1,D.one_mem,C.one⟩
  add_mem' := by
    rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
    exact ⟨a*b,D.mul_mem ha hb,C.add _ _⟩
  smul_mem' := by
    rintro r _ ⟨a,ha,rfl⟩
    obtain ⟨n,rfl⟩ := Form.naturalScalars_zmod p r
    rw [Nat.cast_smul_eq_nsmul]
    exact ⟨a^n,D.pow_mem ha _,C.pow _ _⟩

def pull : Dual (ZMod p) A →ₗ[ZMod p] coeff (ZMod p) P where
  toFun φ := ⟨fun x => φ (C.π x),fun a b => by simp [C.add],
    fun a ha => by simp [(C.kernel a).mpr ha]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def pullEquiv : Dual (ZMod p) A ≃ₗ[ZMod p] coeff (ZMod p) P :=
  LinearEquiv.ofBijective (C.pull (p := p)) (by
    constructor
    · intro φ ψ he
      ext x
      obtain ⟨a,rfl⟩ := C.onto x
      exact congrFun (congrArg Subtype.val he) a
    · intro u
      let s := Function.surjInv C.onto
      have hs (x : A) : C.π (s x) = x := Function.surjInv_eq _ _
      have const (a b : G) (he : C.π a = C.π b) : u.val a = u.val b := by
        have hz : P (a*b⁻¹) := (C.kernel _).mp (by rw [C.add,C.inv,he,add_neg_cancel])
        calc
          u.val a = u.val (a*b⁻¹*b) := by rw [inv_mul_cancel_right]
          _ = u.val b := by rw [u.property.1,u.property.2 _ hz,zero_add]
      let f : A →+ ZMod p :=
        { toFun := fun x => u.val (s x)
          map_zero' := u.property.2 _ ((C.kernel _).mp (hs 0))
          map_add' := fun x y => (const _ (s x * s y) (by rw [hs,C.add,hs,hs])).trans
            (u.property.1 _ _) }
      exact ⟨f.toZModLinearMap p,Subtype.ext (funext fun a => const _ _ (hs _))⟩)

theorem pull_mem {D : Subgroup G} {E : G → Prop} (he : ∀ a, a ∈ D ↔ E a)
    (φ : Dual (ZMod p) A) :
    C.pullEquiv φ ∈ restricted (ZMod p) P E ↔
      φ ∈ (C.image (p := p) D).dualAnnihilator := by
  rw [mem_restricted,Submodule.mem_dualAnnihilator]
  constructor
  · rintro h _ ⟨a,ha,rfl⟩
    exact h _ ((he _).mp ha)
  · exact fun h a ha => h _ ⟨a,(he _).mpr ha,rfl⟩
end Coordinates
end PersistentTrace.Encoding.Recognition
