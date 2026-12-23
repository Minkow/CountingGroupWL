module
public import Proof.Families
public import Mathlib.RingTheory.Finiteness.Prod

@[expose] public section

/-! Size of the uncolored family. The upper estimate keeps all constants
explicit, even though sharp coefficients of d are not needed. -/
noncomputable section
namespace PersistentTrace.Family
set_option autoImplicit false
open Module Counting Encoding Pattern
open scoped Classical
variable {K n t : Type} [Field K] [Fintype n] [Fintype t] [DecidableEq t]
variable (A : t → Matrix n n K) (b : t)

def ambientDim (n t : Type) [Fintype n] [Fintype t] :=
  1 + Fintype.card n + 4 * Fintype.card t * Fintype.card n

def tags (t : Type) [Fintype t] := 11 * Fintype.card t + 3

def cap (t : Type) [Fintype t] : ℕ :=
  (1 + tags t) * (2 + 4 * Fintype.card t) + tags t * (2 * tags t) + tags t + 1

abbrev Output (K : Type) [Field K] (n : Type) {t : Type} (b : t) [DecidableEq t] :=
  Frame.Output K (Name b) (Pattern.Vec K n) (Fin 0 → K)

def exponent := finrank K (frame A b).Input + finrank K (Output K n b)

omit [DecidableEq t] in
theorem ambient_dim :
    finrank K (Ambient K n t) = ambientDim n t := by
  simp only [Ambient, Blocks, Pattern.Vec, Block, finrank_prod, finrank_self,
    finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_prod,
    Fintype.card_bool, ambientDim]
  ring

theorem output_dim : finrank K (Output K n b) = tags t + Fintype.card n := by
  simp only [Output, Frame.Output, Pattern.Vec, finrank_prod, Subspace.dual_finrank_eq,
    finrank_pi, card_name, tags, Fintype.card_fin, add_zero]

theorem private_dim :
    finrank K (frame A b).Private ≤ tags t * ambientDim n t := by
  unfold Frame.Private
  rw [finrank_pi_fintype]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => ((frame A b).U i).finrank_le)
  simpa only [Finset.sum_const, Finset.card_univ, card_name, ambient_dim, tags,
    smul_eq_mul] using h

theorem tag_dim : finrank K (frame A b).Tags ≤ tags t * (2 * tags t) := by
  unfold Frame.Tags
  rw [finrank_pi_fintype]
  have h (i : Name b) : finrank K (Plane K ((frame A b).tag i)) ≤ 2 * tags t := by
    have := tag_bound A b i
    simp only [Plane, finrank_prod, finrank_pi, Fintype.card_fin, tags]
    omega
  have e := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  simpa only [Finset.sum_const, Finset.card_univ, card_name, tags, smul_eq_mul] using e

theorem exponent_bounds (hd : 0 < Fintype.card n) :
    Fintype.card n ≤ exponent A b ∧ exponent A b ≤ cap t * Fintype.card n := by
  unfold exponent Frame.Input
  rw [output_dim, finrank_prod, finrank_prod, Subspace.dual_finrank_eq,
    ambient_dim]
  have a := private_dim A b
  have c := tag_dim A b
  have m : ambientDim n t ≤ (2 + 4 * Fintype.card t) * Fintype.card n := by
    unfold ambientDim
    rw [add_mul]
    omega
  have e := Nat.mul_le_mul_left (tags t) m
  have e1 := Nat.le_mul_of_pos_right (tags t * (2 * tags t)) hd
  have e2 := Nat.le_mul_of_pos_right (tags t) hd
  unfold cap
  rw [add_mul, add_mul, add_mul, mul_assoc (1 + tags t), add_mul 1, one_mul, one_mul]
  omega

set_option synthInstance.maxSize 256
variable [DecidableEq n] (i : n) (η : K) [Fintype K]

@[instance_reducible] def tableFintype : Fintype (Table A b i η) := by
  let f := (Pattern.form A b (Fin 0 → K) (Matrix.single i i 1) η).pointEquiv
  let e := (finBasis K (frame A b).Input).equivFun.toEquiv
  let g := (finBasis K (Output K n b)).equivFun.toEquiv
  exact Fintype.ofEquiv _ (f.trans (e.prodCongr g)).symm

theorem order : Nat.card (Table A b i η) = Fintype.card K ^ exponent A b := by
  let f := (Pattern.form A b (Fin 0 → K) (Matrix.single i i 1) η).pointEquiv
  let e := (finBasis K (frame A b).Input).equivFun.toEquiv
  let g := (finBasis K (Output K n b)).equivFun.toEquiv
  rw [Nat.card_congr (f.trans (e.prodCongr g)), Nat.card_prod, Nat.card_fun, Nat.card_fun,
    Nat.card_fin, Nat.card_fin, Nat.card_eq_fintype_card, ← pow_add]
  rfl

end PersistentTrace.Family
