module
public import Proof.FourierCalculus
public import Mathlib.Combinatorics.SimpleGraph.Basic

@[expose] public section

/-! Ordinary edge and nonedge exclusions, without any colors. -/

set_option autoImplicit false
noncomputable section
namespace PersistentTrace.Fourier
open MvPolynomial
open scoped Classical
variable {A B : Type}

def GraphBad (G : SimpleGraph A) (H : SimpleGraph B) (S : Finset (A × B)) : Prop :=
  ∃ x y : A × B, S = {x,y} ∧ ¬ (G.Adj x.1 y.1 ↔ H.Adj x.2 y.2)

lemma PermAxiom.adjacency {F : Type*} [Field F] [Fintype A] [Fintype B]
    {G : SimpleGraph A} {H : SimpleGraph B} (x y : A × B)
    (h : ¬ (G.Adj x.1 y.1 ↔ H.Adj x.2 y.2)) :
    PermAxiom (F := F) (GraphBad G H) (X x * X y) := by
  rw [X, X, monomial_mul_monomial, one_mul]
  apply PermAxiom.forbidden
  refine ⟨x, y, ?_, h⟩
  rw [Finsupp.support_add_eq_union]
  ext j
  simp

end PersistentTrace.Fourier
