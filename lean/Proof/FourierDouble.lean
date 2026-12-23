module
public import Proof.FourierReader
public import Proof.PortSpec

@[expose] public section

/-!
A pair of forward tests with an additional parameter-independent check.
The two tests can repeat a variable or conflict. The cost and direction
statements retain both readings in all cases.
-/

set_option autoImplicit false
noncomputable section
namespace PersistentTrace.Fourier
open Counting
open scoped Classical

variable {K α ι : Type} [Field K] {d : ℕ}

def doubleSpec (read : α → Spec K ι d) (ok : Prop) (x y : α) : Spec K ι d :=
  { Spec.conj read {x,y} with ok := ok ∧ (Spec.conj read {x,y}).ok }

lemma double_holds (read : α → Spec K ι d) (ok : Prop) (x y : α)
    (U : ι → Mat K d) :
    (doubleSpec read ok x y).Holds U ↔ ok ∧ (read x).Holds U ∧ (read y).Holds U := by
  have h : (doubleSpec read ok x y).Holds U ↔ ok ∧ (Spec.conj read {x,y}).Holds U :=
    and_assoc
  rw [h, Spec.holds_conj]
  simp

lemma double_cost [Fintype ι] (read : α → Spec K ι d) (ok : Prop) (x y : α)
    {b : ℕ} (hr : ∀ z, (read z).rho ≤ b) :
    (doubleSpec read ok x y).rho ≤ 2*b :=
  (Spec.rho_conj_le read hr {x,y}).trans (Nat.mul_le_mul_right b Finset.card_le_two)

lemma double_col_left (read : α → Spec K ι d) (ok : Prop) (x y : α) (k : ι) :
    (read x).colSpan k ≤ (doubleSpec read ok x y).colSpan k :=
  Spec.colSpan_le_conj read (s := {x,y}) (by simp) k

lemma double_col_right (read : α → Spec K ι d) (ok : Prop) (x y : α) (k : ι) :
    (read y).colSpan k ≤ (doubleSpec read ok x y).colSpan k :=
  Spec.colSpan_le_conj read (s := {x,y}) (by simp) k

end PersistentTrace.Fourier
