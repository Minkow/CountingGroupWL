module
public import Proof.FourierCalculus

@[expose] public section

/-! Finite tests in the two permutation tables. A node is the set of
assignment bits required to be one. The parameter D bounds the number of
bits retained simultaneously, including any guard and every query. -/

noncomputable section
namespace PersistentTrace.Tests
set_option autoImplicit false
open MvPolynomial
open scoped Classical
universe u
variable {A B : Type}

def assignPoly (F : Type u) [Field F] (s : Finset (A × B)) : MvPolynomial (A × B) F :=
  ∏ i ∈ s, X i

inductive Exclude (bad : Finset (A × B) → Prop) (D : ℕ) : Finset (A × B) → Prop
  | rowConflict (a : A) (b c : B) (h : b ≠ c) (bound : 2 ≤ D) :
      Exclude bad D {(a,b), (a,c)}
  | columnConflict (b : B) (a c : A) (h : a ≠ c) (bound : 2 ≤ D) :
      Exclude bad D {(a,b), (c,b)}
  | forbidden {s} (h : bad s) (bound : s.card ≤ D) : Exclude bad D s
  | weaken {s t} (h : Exclude bad D s) (hst : s ⊆ t) (bound : t.card ≤ D) : Exclude bad D t
  | row {s} (a : A) (bound : s.card + 1 ≤ D)
      (h : ∀ b, Exclude bad D (insert (a,b) s)) : Exclude bad D s
  | column {s} (b : B) (bound : s.card + 1 ≤ D)
      (h : ∀ a, Exclude bad D (insert (a,b) s)) : Exclude bad D s

variable {bad : Finset (A × B) → Prop} {D D' : ℕ} {s : Finset (A × B)}

theorem Exclude.bound (h : Exclude bad D s) : s.card ≤ D := by
  cases h with
  | rowConflict _ _ _ _ bound | columnConflict _ _ _ _ bound =>
    exact Finset.card_le_two.trans bound
  | forbidden _ h | weaken _ _ h => exact h
  | row _ h _ | column _ h _ => omega

theorem Exclude.mono (h : Exclude bad D s) (hd : D ≤ D') : Exclude bad D' s := by
  induction h with
  | rowConflict a b c h e => exact .rowConflict a b c h (e.trans hd)
  | columnConflict b a c h e => exact .columnConflict b a c h (e.trans hd)
  | forbidden h e => exact .forbidden h (e.trans hd)
  | weaken _ h e ih => exact .weaken ih h (e.trans hd)
  | row a e _ ih => exact .row a (e.trans hd) ih
  | column b e _ ih => exact .column b (e.trans hd) ih

end PersistentTrace.Tests
