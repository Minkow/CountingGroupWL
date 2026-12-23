module
public import Proof.PortPCTests
public import Proof.Extension

@[expose] public section

/-! Additive extension in ordinary PC over the ground field. The additive
map `substitute` sends every separating functional to its linear polynomial
on the assignment bits, independently of any substitution rule for PC. -/

noncomputable section
namespace PersistentTrace.Tests
set_option autoImplicit false
open Fourier MvPolynomial
open scoped Classical

variable {K A B U V L : Type} [Field K] [AddCommGroup L] [Module K L]
    [Fintype A] [Fintype B]

def substitute (q : A → B → U × V) (π : B → L) :
    Module.Dual K (A → L) →+ MvPolynomial (U × V) K where
  toFun f := ∑ a, ∑ b, C (f (Pi.single a (π b))) * X (q a b)
  map_zero' := by simp
  map_add' f g := by simp [add_mul, Finset.sum_add_distrib]

def atPlace (a : A) (f : Module.Dual K L) : Module.Dual K (A → L) :=
  f.comp (LinearMap.proj a)

theorem substitute_at (q : A → B → U × V) (π : B → L) (a : A) (f : Module.Dual K L) :
    substitute q π (atPlace a f) = form (q a) (fun b => f (π b)) := by
  simp only [substitute, AddMonoidHom.coe_mk, ZeroHom.coe_mk, atPlace,
    LinearMap.comp_apply, LinearMap.proj_apply]
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
  · simp [form]
  · intro x _ hx
    simp [Pi.single_eq_of_ne (Ne.symm hx)]

variable [Mul A]

/-- Equality of linear functionals gives a polynomial identity, with no
appeal to equality of polynomial functions over a finite field. -/
theorem substitute_combination (q : A → B → U × V) (π : B → L) (a : A)
    (l : Module.Dual K L) (f : A → Module.Dual K L) (g : A × A → Module.Dual K L)
    (he : ∀ t : A → L, l (t a) = (∑ x, f x (t x)) +
      ∑ z : A × A, g z (t (z.1 * z.2) - t z.1 - t z.2)) :
    form (q a) (fun b => l (π b)) =
      (∑ x, form (q x) (fun b => f x (π b))) +
      ∑ z : A × A, (form (q (z.1 * z.2)) (fun b => g z (π b)) -
        form (q z.1) (fun b => g z (π b)) - form (q z.2) (fun b => g z (π b))) := by
  have h : atPlace a l = (∑ x, atPlace x (f x)) +
      ∑ z : A × A, (atPlace (z.1 * z.2) (g z) - atPlace z.1 (g z) - atPlace z.2 (g z)) := by
    apply LinearMap.ext
    intro t
    simpa only [atPlace, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.sub_apply,
      LinearMap.comp_apply, LinearMap.proj_apply, map_sub] using he t
  simpa only [map_add, map_sum, map_sub, substitute_at] using congrArg (substitute q π) h

variable [Fintype U] [Fintype V] {bad : Finset (U × V) → Prop} {D : ℕ}
    {G : Finset (U × V)}

/-- Local PC facts for the selected source rows and their possible
partners. This formulation also permits an embedded table. -/
structure ExtensionRows (K : Type) [Field K] (bad : Finset (U × V) → Prop) (D : ℕ)
    (G : Finset (U × V)) (q : A → B → U × V) (ok : A → B → Prop) (π : B → L) : Prop where
  row : ∀ a, Derive bad D ((∑ b, (X (q a b) : MvPolynomial (U × V) K)) - 1)
  bool : ∀ a b, Derive bad D ((X (q a b) : MvPolynomial (U × V) K) * X (q a b) - X (q a b))
  conflict : ∀ a b c, b ≠ c → Derive bad D ((X (q a b) : MvPolynomial (U × V) K) * X (q a c))
  exclude : ∀ a b, ¬ ok a b → Derive bad D (assignPoly K G * X (q a b))
  add : ∀ a c b d e, π e ≠ π b + π d →
    Derive bad D (assignPoly K G * X (q a b) * X (q c d) * X (q (a*c) e))

variable {q : A → B → U × V} {ok : A → B → Prop} {π : B → L}

theorem ExtensionRows.exclude_assignment (h : ExtensionRows K bad D G q ok π)
    (hd : G.card + 3 ≤ D) (a : A) (b : B)
    (hn : ¬ ∃ t, Extension.Solution K ok π t ∧ t a = π b) :
    Derive bad D (assignPoly K G * X (q a b)) := by
  obtain ⟨l, f, g, hl, hf, he⟩ := Extension.eliminate K ok π a b hn
  have h0 := (h.row a).zero
  have hc : ∀ x, Derive bad D (assignPoly K G * form (q x) (fun y => f x (π y))) := by
    intro x
    rw [form, Finset.mul_sum]
    apply Derive.sum _ h0
    intro y _
    by_cases hy : ok x y
    · rw [hf x y hy, map_zero, zero_mul, mul_zero]
      exact h0
    · rw [mul_left_comm]
      exact (h.exclude x y hy).scale _
  have ha : ∀ z : A × A, Derive bad D (assignPoly K G *
      (form (q (z.1 * z.2)) (fun y => g z (π y)) - form (q z.1) (fun y => g z (π y)) -
       form (q z.2) (fun y => g z (π y)))) := by
    intro z
    apply Derive.additivity _ _ _ _ _ _ (h.row _) (h.row _) (h.row _) hd
    intro u v w hn'
    exact h.add _ _ _ _ _ (fun hw => hn' (by rw [hw, map_add]))
  apply Derive.pick (q a) (fun y => l (π y)) b hl (h.bool _ _) (fun y => h.conflict a y b)
    (by omega)
  rw [substitute_combination q π a l f g he, mul_add, Finset.mul_sum, Finset.mul_sum]
  exact (Derive.sum _ h0 (fun x _ => hc x)).add (Derive.sum _ h0 (fun z _ => ha z))

end PersistentTrace.Tests
