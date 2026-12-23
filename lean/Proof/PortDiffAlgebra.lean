module
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

/-! Finite differences on an elementary abelian quotient. The geometric
sum is proved first as a polynomial identity, so evaluation on a possibly
noncommutative algebra of operators needs no cancellation there. -/

noncomputable section
namespace PersistentTrace.Differences
set_option autoImplicit false
open Module

section Abstract
variable {K V : Type} [Field K] [AddCommGroup V]

def translate (v : V) : Module.End K (V → K) where
  toFun f x := f (x+v)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def diff (v : V) : Module.End K (V → K) := translate v - 1

def iterate : List V → Module.End K (V → K)
  | [] => 1
  | v :: l => iterate l * diff v

@[simp] theorem translate_apply (v : V) (f : V → K) (x : V) :
    translate v f x = f (x+v) := rfl

@[simp] theorem diff_apply (v : V) (f : V → K) (x : V) :
    diff v f x = f (x+v) - f x := rfl

@[simp] theorem iterate_nil (f : V → K) : iterate [] f = f := rfl
@[simp] theorem iterate_cons (v : V) (l : List V) (f : V → K) :
    iterate (v::l) f = iterate l (diff v f) := rfl

theorem iterate_append (l t : List V) (f : V → K) :
    iterate (l ++ t) f = iterate t (iterate l f) := by
  induction l generalizing f with
  | nil => rfl
  | cons x l ih => exact ih _

theorem iterate_replicate (v : V) (n : ℕ) :
    iterate (K := K) (List.replicate n v) = diff v ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, iterate, ih, pow_succ]

theorem translate_pow (v : V) (f : V → K) (x : V) (n : ℕ) :
    (translate v ^ n) f x = f (x + n • v) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, translate_apply, ih, succ_nsmul, add_right_comm, add_assoc]

theorem diff_commute (v w : V) (f : V → K) :
    diff v (diff w f) = diff w (diff v f) := by
  funext x
  simp only [diff_apply]
  rw [add_right_comm x v w]
  abel

theorem diff_iterate (v : V) (l : List V) (f : V → K) :
    diff v (iterate l f) = iterate l (diff v f) := by
  induction l generalizing f with
  | nil => rfl
  | cons w t ih => rw [iterate_cons, ih, diff_commute, iterate_cons]

theorem iterate_perm {l t : List V} (h : l.Perm t) (f : V → K) :
    iterate l f = iterate t f := by
  induction h generalizing f with
  | nil => rfl
  | cons _ _ ih => exact ih _
  | swap x y t => simp only [iterate_cons, diff_commute x y]
  | trans _ _ ih₁ ih₂ => exact (ih₁ f).trans (ih₂ f)

end Abstract

variable {p : ℕ} [hp : Fact p.Prime]

theorem sum_identity (p : ℕ) [Fact p.Prime] {A : Type} [Ring A] [Algebra (ZMod p) A] (T : A) :
    (T-1)^(p-1) = ∑ n ∈ Finset.range p, T^n := by
  let X := (Polynomial.X : Polynomial (ZMod p))
  have hx : X - 1 ≠ 0 := by
    simpa only [X, map_one] using Polynomial.X_sub_C_ne_zero (1 : ZMod p)
  have he : (X-1)^(p-1) = ∑ n ∈ Finset.range p, X^n := by
    apply mul_right_cancel₀ hx
    rw [← pow_succ, Nat.sub_add_cancel (Fact.out : Nat.Prime p).one_le,
      geom_sum_mul, sub_pow_char X 1, one_pow]
  simpa only [X, map_pow, map_sub, map_one, map_sum, Polynomial.aeval_X] using
    congrArg (Polynomial.aeval T) he

variable {V : Type} [AddCommGroup V] [Module (ZMod p) V]

theorem p_differences (v : V) (f : V → ZMod p) : iterate (List.replicate p v) f = 0 := by
  have hpw (T : Module.End (ZMod p) (V → ZMod p)) : T^p = T^(p-1)*T := by
    rw [← pow_succ, Nat.sub_add_cancel hp.out.one_le]
  rw [iterate_replicate, diff, hpw, sum_identity p, geom_sum_mul]
  funext x
  rw [LinearMap.sub_apply, Pi.sub_apply, translate_pow, one_apply_eq_self, Pi.zero_apply,
    ← Nat.cast_smul_eq_nsmul (ZMod p), CharP.cast_eq_zero, zero_smul, add_zero, sub_self]

theorem repeated_difference (v : V) (f : V → ZMod p) (x : V) :
    iterate (List.replicate (p-1) v) f x = ∑ a : ZMod p, f (x + a • v) := by
  rw [iterate_replicate, diff, sum_identity p, LinearMap.sum_apply, Finset.sum_apply, Finset.sum_range]
  let e : Fin p ≃ ZMod p :=
    { toFun := fun i => (i.val : ZMod p)
      invFun := fun a => ⟨a.val, ZMod.val_lt a⟩
      left_inv := fun i => Fin.ext (by simp [ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt])
      right_inv := fun a => ZMod.natCast_zmod_val a }
  rw [← e.sum_comp (fun a => f (x+a • v))]
  apply Finset.sum_congr rfl
  intro i _
  rw [translate_pow, ← Nat.cast_smul_eq_nsmul (ZMod p)]
  rfl

end PersistentTrace.Differences
