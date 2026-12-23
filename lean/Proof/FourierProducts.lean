module
public import Proof.FourierCalculus
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

@[expose] public section

/-!
Two equivalent ways of charging SOS product degree. If zero multiples
are left in the lists, a bound on the degree of the products can be
strictly weaker than a bound on the sum of the two factor degrees.
Removing precisely the zero multiples reconciles the conventions
without adding any monomials.
-/
set_option autoImplicit false
noncomputable section
namespace PersistentTrace.Fourier.SOS
open MvPolynomial
open scoped Classical
universe u
variable {σ : Type} {F : Type u} [Field F] {Ax : MvPolynomial σ F → Prop}
    {D : ℕ} {S : Finset (σ →₀ ℕ)}

def ProductDegreeLE (c : SOS Ax) (D : ℕ) :=
  (∀ i, (c.base i * c.base i).totalDegree ≤ D) ∧
    (∀ j, (c.mult j * c.used j).totalDegree ≤ D)

theorem DegreeLE.product {c : SOS Ax} (h : c.DegreeLE D) : c.ProductDegreeLE D :=
  ⟨fun i => (totalDegree_mul _ _).trans (by rw [← two_mul]; exact h.1 i),
    fun j => (totalDegree_mul _ _).trans (h.2 j)⟩

variable (c : SOS Ax)
abbrev Active := {j : Fin c.m // c.mult j * c.used j ≠ 0}

def retain (i : Fin (Fintype.card c.Active)) : Fin c.m :=
  ((Fintype.equivFin c.Active).symm i).val

theorem retain_ne (i : Fin (Fintype.card c.Active)) :
    c.mult (c.retain i) * c.used (c.retain i) ≠ 0 :=
  ((Fintype.equivFin c.Active).symm i).property

theorem retain_sum :
    (∑ i, c.mult (c.retain i) * c.used (c.retain i)) =
    ∑ j, c.mult j * c.used j := by
  apply Fintype.sum_of_injective c.retain
    (Subtype.val_injective.comp (Fintype.equivFin c.Active).symm.injective)
  · intro j hj
    by_contra h
    exact hj ⟨Fintype.equivFin c.Active ⟨j,h⟩, by simp [retain]⟩
  · exact fun _ => rfl

def trim : SOS Ax where
  n := c.n
  m := Fintype.card c.Active
  base := c.base
  mult i := c.mult (c.retain i)
  used i := c.used (c.retain i)
  ax i := c.ax (c.retain i)
  identity := by rw [c.retain_sum]; exact c.identity

variable {c}
theorem Charges.trimmed (h : c.Charges S) : c.trim.Charges S :=
  ⟨h.1, fun i => h.2.1 (c.retain i), fun i => h.2.2 (c.retain i)⟩

theorem ProductDegreeLE.trimmed (h : c.ProductDegreeLE D) : c.trim.DegreeLE D := by
  constructor
  · intro i
    change 2 * (c.base i).totalDegree ≤ D
    by_cases he : c.base i = 0
    · simp [he]
    rw [two_mul, ← totalDegree_mul_of_isDomain he he]
    exact h.1 i
  · intro i
    have hn := c.retain_ne i
    have hp := h.2 (c.retain i)
    rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at hp
    exact hp

theorem product_iff :
    (∃ c : SOS Ax, c.ProductDegreeLE D ∧ c.Charges S) ↔
    ∃ c : SOS Ax, c.DegreeLE D ∧ c.Charges S := by
  constructor
  · rintro ⟨c,hd,hS⟩
    exact ⟨c.trim, hd.trimmed, hS.trimmed⟩
  · rintro ⟨c,hd,hS⟩
    exact ⟨c, hd.product, hS⟩

theorem no_product (h : ∀ c : SOS Ax, ¬ c.DegreeLE D) (c : SOS Ax) :
    ¬ c.ProductDegreeLE D := fun e => h c.trim e.trimmed

end PersistentTrace.Fourier.SOS
