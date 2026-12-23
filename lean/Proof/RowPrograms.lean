module
public import Proof.View

@[expose] public section

/-! Initial rows of the additive extension test. Every residue test is
pulled back to the original assignment bits. Queries to equal elements
use the same bit, since a live branch has a unique answer to each query. -/
noncomputable section
namespace PersistentTrace.RO
set_option autoImplicit false
open scoped Classical
open Fourier Tests PersistentTrace.RO.System

def unaryCost (m h : ℕ) := queryCost m h (branchCost m)
def productCost (m h : ℕ) := queryCost m h (queryCost m h (unaryCost m h))
def spanCost (m h a : ℕ) :=
  (1 + a * (unaryCost m h + 3)) + (1 + a*a * (productCost m h + 3)) + 3
def assignmentCost (m h a : ℕ) := spanCost m h a + 1 + branchCost m + 1
def eliminationCost (m h a : ℕ) := queryCost m h (assignmentCost m h a)

namespace View
variable {X F G H : Type} [Field F] [Group G] [Group H] [Fintype H] [Fintype X]
variable {C : System X F} {S : Pool X F} {D : ℕ}
variable {A L : Type} [Mul A] [AddCommGroup L] (K : Type) [Field K] [Module K L]
variable (V : View G H C S D)

def pull (π : H → L) (a : G) : (X → K) →ₗ[K] L :=
  ∑ b, (LinearMap.proj (V.index (a,b))).smulRight (π b)

theorem pull_apply (π : H → L) (a : G) (t : X → K) :
    V.pull K π a t = ∑ b, t (V.index (a,b)) • π b := by
  simp [pull, LinearMap.sum_apply]

theorem answer {s : Finset (G × H)} {u : X → Bool} (hu : V.Selected s u) (π : H → L)
    {a : G} {b : H} (hb : (a,b) ∈ s) : V.pull K π a (bit K u) = π b := by
  rw [pull_apply, Finset.sum_eq_single_of_mem b (Finset.mem_univ _)]
  · simp [bit, (hu a b hb b).mpr rfl]
  · intro c _ hc
    simp [bit, hu a b hb c, hc]

variable {g : Finset (G × H)} {x : A → G} {ok : A → H → Prop}

omit [Fintype H] [Mul A] in
private theorem live_ok {s : Finset (G × H)}
    (hex : ∀ a b, ¬ok a b → Exclude TableBad D (insert (x a,b) g))
    (hs : Live TableBad D s) (hg : g ⊆ s) {a : A} {b : H} (h : (x a,b) ∈ s) : ok a b := by
  by_contra hn
  exact (hs.restrict (Finset.insert_subset h hg)).openBranch (hex _ _ hn)

variable {K} [Fintype K] {π : H → L}

omit [Mul A] in
theorem unary_row (hv : room (Fintype.card K) ≤ C.width) (hd : g.card + 3 ≤ D)
    (hex : ∀ a b, ¬ok a b → Exclude TableBad D (insert (x a,b) g))
    (a : A) (f : Module.Dual K L) (hf : ∀ b, ok a b → f (π b) = 0) :
    C.Cost S (unaryCost (Fintype.card X) (Fintype.card H))
      (V.guard g * reject F (f.comp (V.pull K π (x a)))) := by
  have w := (room_bound _).1.trans hv
  apply V.remove (x a) (reject_width _ _) w
  intro b
  apply V.branch ((Finset.card_insert_le _ _).trans (by omega))
    (reject_width _ _) (by omega)
  intro hs u hu
  have hb := Finset.mem_insert_self (x a,b) g
  have ho := live_ok hex hs (Finset.subset_insert _ _) hb
  simp [reject, accepts, V.answer K hu π hb, hf b ho]

theorem product_row (hv : room (Fintype.card K) ≤ C.width) (hd : g.card + 3 ≤ D)
    (hex : ∀ a b, ¬ok a b → Exclude TableBad D (insert (x a,b) g))
    (hx : ∀ a c, x (a*c) = x a * x c) (hπ : Admissible ok π)
    (a c : A) (f : Module.Dual K L) :
    C.Cost S (productCost (Fintype.card X) (Fintype.card H))
      (V.guard g * reject F (f.comp
        (V.pull K π (x (a*c)) - V.pull K π (x a) - V.pull K π (x c)))) := by
  have w := (room_bound _).1.trans hv
  apply V.remove (x a) (reject_width _ _) w
  intro b
  apply V.remove (x c) (reject_width _ _) w
  intro d
  apply V.remove (x (a*c)) (reject_width _ _) w
  intro e
  let s := insert (x (a*c),e) (insert (x c,d) (insert (x a,b) g))
  have bound : s.card ≤ D := by
    have h₁ := Finset.card_insert_le (x a,b) g
    have h₂ := Finset.card_insert_le (x c,d) (insert (x a,b) g)
    exact (Finset.card_insert_le _ _).trans (by omega)
  apply V.branch bound (reject_width _ _) (by omega)
  intro hs u hu
  have ha : (x a,b) ∈ s := by simp [s]
  have hc : (x c,d) ∈ s := by simp [s]
  have he : (x (a*c),e) ∈ s := by simp [s]
  have hg : g ⊆ s := by
    intro j hj
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hj))
  have ep : b*d = e := (hs.table ha hc he).mp (hx a c).symm
  have good := hπ a c b d (live_ok hex hs hg ha) (live_ok hex hs hg hc)
    (ep.symm ▸ live_ok hex hs hg he)
  have heq : π e - π b - π d = 0 := by rw [← ep, good, add_sub_cancel_left, sub_self]
  simp only [reject, accepts, Pi.sub_apply, Pi.one_apply, LinearMap.comp_apply, LinearMap.sub_apply,
    V.answer K hu π he, V.answer K hu π ha, V.answer K hu π hc, heq, map_zero,
    ↓reduceIte, sub_self]


variable [Fintype A]

/-- Combine the rows given by linear algebra, with no expansion of the
span into Boolean assignments. -/
theorem separating_test (hv : room (Fintype.card K) ≤ C.width) (hd : g.card + 3 ≤ D)
    (hex : ∀ a b, ¬ok a b → Exclude TableBad D (insert (x a,b) g))
    (hx : ∀ a c, x (a*c) = x a * x c) (hπ : Admissible ok π)
    (a : A) (b : H) (hn : ¬∃ t, Extension.Solution K ok π t ∧ t a = π b) :
    ∃ l : Module.Dual K L, l (π b) ≠ 0 ∧
      C.Cost S (spanCost (Fintype.card X) (Fintype.card H) (Fintype.card A))
        (V.guard g * reject F (l.comp (V.pull K π (x a)))) := by
  obtain ⟨l, f, j, hl, hf, row⟩ := Extension.eliminate K ok π a b hn
  let P := fun y => V.pull K π (x y)
  let U := fun y => (f y).comp (P y)
  let T := fun z : A × A => (j z).comp (P (z.1*z.2) - P z.1 - P z.2)
  have e : l.comp (P a) = (∑ y, U y) + ∑ z, T z := by
    apply LinearMap.ext
    intro t
    simpa only [U, T, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sum_apply,
      LinearMap.sub_apply] using row (fun y => P y t)
  have h₁ := cost_sum_rows hv (V.guard_width g) Finset.univ U
    (fun y _ => V.unary_row hv hd hex y (f y) (hf y))
  have h₂ := cost_sum_rows hv (V.guard_width g) Finset.univ T
    (fun z _ => V.product_row hv hd hex hx hπ z.1 z.2 (j z))
  have hr := cost_add_rows hv (V.guard_width g) h₁ h₂
  rw [← e, Finset.card_univ, Finset.card_univ, Fintype.card_prod] at hr
  exact ⟨l,hl,hr⟩

theorem exclude_answer (hv : room (Fintype.card K) ≤ C.width) (hd : g.card + 3 ≤ D)
    (hex : ∀ a b, ¬ok a b → Exclude TableBad D (insert (x a,b) g))
    (hx : ∀ a c, x (a*c) = x a * x c) (hπ : Admissible ok π)
    (a : A) (b : H) (hn : ¬∃ t, Extension.Solution K ok π t ∧ t a = π b) :
    C.Cost S (assignmentCost (Fintype.card X) (Fintype.card H) (Fintype.card A))
      (V.guard (insert (x a,b) g)) := by
  obtain ⟨l, hl, h⟩ := V.separating_test hv hd hex hx hπ a b hn
  let t := insert (x a,b) g
  let r := l.comp (V.pull K π (x a))
  let f := accepts F (fun u => r (bit K u))
  have w := (room_bound _).1.trans hv
  have hbit := (width_lit (F := F) C.order (V.index (x a,b))).mono C.positive
  have eq : V.guard g * reject F r * lit F (V.index (x a,b)) = V.guard t * reject F r := by
    rw [show t = insert (x a,b) g by rfl, guard_insert]
    ac_rfl
  have he := h.mul hbit (by
    rw [eq]
    exact ((V.guard_width t).mul (reject_width _ r)).mono (by omega))
  rw [eq] at he
  have ha : C.Cost S (branchCost (Fintype.card X)) (V.guard t * f) := by
    apply V.branch ((Finset.card_insert_le _ _).trans (by omega)) (test_width _ r) (by omega)
    intro _ u hu
    have hb : (x a,b) ∈ t := Finset.mem_insert_self _ _
    simp [r, accepts, V.answer K hu π hb, hl]
  have id : V.guard t * reject F r + V.guard t * f = V.guard t := by
    change V.guard t * (1-f) + V.guard t * f = _
    rw [mul_sub, mul_one, sub_add_cancel]
  have hout := he.add ha (by rw [id]; exact (V.guard_width t).mono C.positive)
  rw [id] at hout
  exact hout

/-- The guarded additive-extension lemma, including the final row sum. -/
theorem eliminate (hv : room (Fintype.card K) ≤ C.width) (hd : g.card + 3 ≤ D)
    (hex : ∀ a b, ¬ok a b → Exclude TableBad D (insert (x a,b) g))
    (hx : ∀ a c, x (a*c) = x a * x c) (hπ : Admissible ok π)
    (a : A) (hn : ∀ b, ok a b → ¬∃ t, Extension.Solution K ok π t ∧ t a = π b) :
    C.Cost S (eliminationCost (Fintype.card X) (Fintype.card H) (Fintype.card A))
      (V.guard g) := by
  have hw := (room_bound _).1.trans hv
  have h (b : H) : C.Cost S
      (assignmentCost (Fintype.card X) (Fintype.card H) (Fintype.card A))
        (V.guard (insert (x a,b) g) * 1) := by
    rw [mul_one]
    by_cases hb : ok a b
    · exact V.exclude_answer hv hd hex hx hπ a b (hn b hb)
    exact (V.tests _ (hex a b hb)).cost.mono (Nat.zero_le _)
  simpa only [mul_one, eliminationCost] using V.remove (x a) (width_one _) (by omega) h

end View
end PersistentTrace.RO
