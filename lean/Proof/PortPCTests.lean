module
public import Proof.PortPCForms

@[expose] public section

/-! Degree-tight compilation of the three-row additivity test and the
one-row nonvanishing test. Repetitions of rows and assignment variables
are allowed in all products. -/

noncomputable section
namespace PersistentTrace.Tests
set_option autoImplicit false
open MvPolynomial Fourier
open scoped Classical
universe u
variable {F : Type u} [Field F] {A B I : Type} [Fintype I] {D : ℕ}

private theorem expand_tests (P : MvPolynomial (A × B) F)
    (r s t : I → A × B) (a b c : I → F) :
    P * (∑ i, X (r i)) * (∑ j, X (s j)) * form t c -
      P * form r a * (∑ j, X (s j)) * (∑ k, X (t k)) -
      P * (∑ i, X (r i)) * form s b * (∑ k, X (t k)) =
    ∑ i, ∑ j, ∑ k, C (c k - a i - b j) * (P * X (r i) * X (s j) * X (t k)) := by
  unfold form
  rw [triple_sum, triple_sum, triple_sum]
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  rw [map_sub, map_sub]
  ring

namespace Derive
variable [Fintype A] [Fintype B] {bad : Finset (A × B) → Prop} {g : Finset (A × B)}

theorem additivity (r s t : I → A × B) (a b c : I → F)
    (hr : Derive bad D ((∑ i, (X (r i) : MvPolynomial (A × B) F)) - 1))
    (hs : Derive bad D ((∑ i, (X (s i) : MvPolynomial (A × B) F)) - 1))
    (ht : Derive bad D ((∑ i, (X (t i) : MvPolynomial (A × B) F)) - 1))
    (hd : g.card + 3 ≤ D)
    (hc : ∀ i j k, c k ≠ a i + b j →
      Derive bad D (assignPoly F g * X (r i) * X (s j) * X (t k))) :
    Derive bad D (assignPoly F g * (form t c - form r a - form s b)) := by
  have H : Derive bad D
      (assignPoly F g * (∑ i, X (r i)) * (∑ j, X (s j)) * form t c -
        assignPoly F g * form r a * (∑ j, X (s j)) * (∑ k, X (t k)) -
        assignPoly F g * (∑ i, X (r i)) * form s b * (∑ k, X (t k))) := by
    rw [expand_tests]
    apply sum _ hr.zero
    intro i _
    apply sum _ hr.zero
    intro j _
    apply sum _ hr.zero
    intro k _
    by_cases he : c k = a i + b j
    · rw [he, add_sub_cancel_left, sub_self, map_zero, zero_mul]
      exact hr.zero
    · exact (hc i j k he).scale _
  have h₁ := complete_form s t r a hs ht hd
  have h₂ := complete_form r t s b hr ht hd
  have h₃ := complete_form r s t c hr hs hd
  convert ((H.sub h₃).add h₁).add h₂ using 1
  ring

/-- Pick a row entry using Booleanity for the chosen bit and row
conflicts for every other bit. -/
theorem pick (q : I → A × B) (c : I → F) (b : I) (hb : c b ≠ 0)
    (hbool : Derive bad D ((X (q b) : MvPolynomial (A × B) F) * X (q b) - X (q b)))
    (hconf : ∀ i, i ≠ b → Derive bad D ((X (q i) : MvPolynomial (A × B) F) * X (q b)))
    (hd : g.card + 2 ≤ D) (h : Derive bad D (assignPoly F g * form q c)) :
    Derive bad D (assignPoly F g * X (q b)) := by
  have hc : ∀ i : I, Derive bad D (assignPoly F g *
      (C (c i) * X (q i) * X (q b) - if i = b then C (c i) * X (q i) else 0)) := by
    intro i
    by_cases hi : i = b
    · subst i
      rw [ite_eq_left (rfl : b = b)]
      have h₀ := hbool.times_assignment g ((Nat.add_le_add_left (degree_bool _) _).trans hd)
      convert h₀.scale (c b) using 1
      ring
    · rw [ite_eq_right hi, sub_zero]
      have h₀ := (hconf i hi).times_assignment g ((Nat.add_le_add_left (degree_XX _ _) _).trans hd)
      convert h₀.scale (c i) using 1
      ring
  have hs := sum _ h.zero (fun i (_ : i ∈ Finset.univ) => hc i)
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_univ _)] at hs
  have hdeg := (totalDegree_mul _ _).trans (Nat.add_le_add (assign_degree F g) (degree_form q c))
  have hp := h.times_right (q b) ((Nat.succ_le_succ hdeg).trans hd)
  apply unscale _ hb
  convert hp.sub hs using 1
  unfold form
  ring

end Derive
end PersistentTrace.Tests
