module
public import Proof.Threshold
public import Mathlib.GroupTheory.QuotientGroup.Basic

@[expose] public section

/-! Balance on the native groups, expressed by two group isomorphisms
to additive coordinate spaces of the displayed dimensions. -/
noncomputable section
namespace PersistentTrace.Family
open Encoding Pattern Module
set_option autoImplicit false
set_option synthInstance.maxSize 512

def Balanced (p : ℕ) (G : Type) [Group G] (C : ℕ) : Prop :=
  ∃ z a : ℕ,
    Nonempty (Subgroup.center G ≃* Multiplicative (Fin z → ZMod p)) ∧
    Nonempty (G ⧸ Subgroup.center G ≃* Multiplicative (Fin a → ZMod p)) ∧
    Nat.log p (Nat.card G) = z + a ∧ z + a ≤ C*z ∧ z + a ≤ C*a

section Linear
variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (b : Form K V W)
    (hb : ∀ x : b.Point, x ∈ Subgroup.center b.Point ↔ x.x = 0)

def coordinateCenter (hb : ∀ x : b.Point, x ∈ Subgroup.center b.Point ↔ x.x = 0) :
    Subgroup.center b.Point ≃* Multiplicative W where
  toFun x := Multiplicative.ofAdd x.val.c
  invFun w := ⟨b.central w.toAdd, b.central_mem _⟩
  left_inv x := Subtype.ext (Form.Point.ext ((hb x.val).mp x.property).symm rfl)
  right_inv _ := rfl
  map_mul' x y := by
    change Multiplicative.ofAdd (x.val * y.val).c =
      Multiplicative.ofAdd (x.val.c + y.val.c)
    rw [Form.c_mul, (hb x.val).mp x.property, map_zero, LinearMap.zero_apply, smul_zero, add_zero]

def coordinateQuotient (hb : ∀ x : b.Point, x ∈ Subgroup.center b.Point ↔ x.x = 0) :
    b.Point ⧸ Subgroup.center b.Point ≃* Multiplicative V := by
  let f : b.Point →* Multiplicative V :=
    MonoidHom.mk' (fun x => Multiplicative.ofAdd x.x) (fun _ _ => rfl)
  have hf : Function.Surjective f := fun x => ⟨⟨x.toAdd,0⟩,rfl⟩
  have h : Subgroup.center b.Point = f.ker := by
    ext x
    exact hb x
  exact (QuotientGroup.quotientMulEquivOfEq h).trans
    (QuotientGroup.quotientKerEquivOfSurjective f hf)
end Linear

variable {p : ℕ} [Fact p.Prime] {n t : Type} [Fintype n] [Fintype t]
    [DecidableEq n] [DecidableEq t] (A : t → Matrix n n (ZMod p)) (b : t) (i : n)

theorem balanced (hp : 2 < p) (η : ZMod p) : Balanced p (Table A b i η) (cap t) := by
  let _ := two_ne_zero p hp
  let _ : Nonempty n := ⟨i⟩
  let V := (frame A b).Input
  let W := Output (ZMod p) n b
  let f := Pattern.form A b (Fin 0 → ZMod p) (Matrix.single i i 1) η
  have hf : ∀ x : f.Point, x ∈ Subgroup.center f.Point ↔ x.x = 0 :=
    (frame A b).center_eq _ _
  let e := (finBasis (ZMod p) W).equivFun.toAddEquiv.toMultiplicative
  let g := (finBasis (ZMod p) V).equivFun.toAddEquiv.toMultiplicative
  have ha : Fintype.card n ≤ finrank (ZMod p) V := by
    unfold V Frame.Input
    rw [finrank_prod, Subspace.dual_finrank_eq, ambient_dim]
    unfold ambientDim
    omega
  have hz : Fintype.card n ≤ finrank (ZMod p) W := by unfold W; rw [output_dim]; omega
  have he : exponent A b = finrank (ZMod p) W + finrank (ZMod p) V := Nat.add_comm _ _
  have hu := (exponent_bounds A b Fintype.card_pos).2
  rw [he] at hu
  exact ⟨_,_,⟨(coordinateCenter f hf).trans e⟩,⟨(coordinateQuotient f hf).trans g⟩,
    (log_order A b i η).trans he, hu.trans (Nat.mul_le_mul_left _ hz),
    hu.trans (Nat.mul_le_mul_left _ ha)⟩
end PersistentTrace.Family
