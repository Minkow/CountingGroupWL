module
public import Proof.PortDiffRODirections

@[expose] public section

/-! The additive projection on the whole local target is a homomorphism.
The unary rows use the previously derived direction masks. Product rows
need only the original table axioms and the homomorphism equation. -/

noncomputable section
namespace PersistentTrace.Differences.Programs
set_option autoImplicit false
open Fourier Tests RO RO.System
open scoped Classical
variable {X F G H K L : Type} [Field F] [Fintype X] [Group G] [Group H]
    [Fintype G] [Fintype H] [Field K] [Fintype K] [AddCommGroup L] [Module K L]
    {C : RO.System X F} {S : Pool X F} {D : ℕ}
    {ok : G → H → Prop} {π : H → L}
    (V : View G H C S D)

omit [Fintype G] in
theorem unary (hw : room (Fintype.card K) ≤ C.width) (hd : 3 ≤ D)
    (hex : ∀ a b, ¬ok a b → C.Derived S (V.guard {(a,b)}))
    (a : G) (f : Module.Dual K L) (hf : ∀ b, ok a b → f (π b) = 0) :
    C.Cost S (unaryCost (Fintype.card X) (Fintype.card H))
      (V.guard ∅ * reject F (f.comp (V.pull K π a))) := by
  have w := (room_bound _).1.trans hw
  apply V.remove a (reject_width _ _) w
  intro b
  rw [show insert (a,b) (∅ : Finset _) = {(a,b)} by simp]
  by_cases hb : ok a b
  · apply V.branch (by rw [Finset.card_singleton]; omega) (reject_width _ _) (by omega)
    intro _ u hu
    simp [reject, accepts, V.answer K hu π (Finset.mem_singleton_self _), hf b hb]
  exact ((hex a b hb).cost.mul ((reject_width _ _).mono (by omega))
    (((V.guard_width _).mul (reject_width _ _)).mono (by omega))).mono (by unfold branchCost; omega)

theorem separate (hw : room (Fintype.card K) ≤ C.width) (hd : 3 ≤ D)
    (hex : ∀ a b, ¬ok a b → C.Derived S (V.guard {(a,b)}))
    (hπ : ∀ b d, π (b*d) = π b + π d)
    (a : G) (b : H) (hn : ¬∃ t, Extension.Solution K ok π t ∧ t a = π b) :
    ∃ l : Module.Dual K L, l (π b) ≠ 0 ∧
      C.Cost S (spanCost (Fintype.card X) (Fintype.card H) (Fintype.card G))
        (V.guard ∅ * reject F (l.comp (V.pull K π a))) := by
  obtain ⟨l, f, j, hl, hf, row⟩ := Extension.eliminate K ok π a b hn
  let P := V.pull K π
  let U := fun y => (f y).comp (P y)
  let T := fun z : G × G => (j z).comp (P (z.1*z.2) - P z.1 - P z.2)
  have e : l.comp (P a) = (∑ y, U y) + ∑ z, T z := by
    apply LinearMap.ext
    intro t
    simpa only [U,T,LinearMap.comp_apply,LinearMap.add_apply,LinearMap.sum_apply,
      LinearMap.sub_apply] using row (fun y => P y t)
  have h₁ := cost_sum_rows hw (V.guard_width ∅) Finset.univ U
    (fun y _ => unary V hw hd hex y (f y) (hf y))
  have h₂ := cost_sum_rows hw (V.guard_width ∅) Finset.univ T
    (fun z _ => V.product_row (x := id) (ok := fun _ _ => True) hw
      (by simpa) (fun _ _ h => False.elim (h trivial)) (fun _ _ => rfl)
      (fun _ _ _ _ _ _ _ => hπ _ _) z.1 z.2 (j z))
  have hr := cost_add_rows hw (V.guard_width ∅) h₁ h₂
  rw [← e, Finset.card_univ, Finset.card_univ, Fintype.card_prod] at hr
  exact ⟨l,hl,hr⟩

theorem reject_answer (hw : room (Fintype.card K) ≤ C.width) (hd : 3 ≤ D)
    (hex : ∀ a b, ¬ok a b → C.Derived S (V.guard {(a,b)}))
    (hπ : ∀ b d, π (b*d) = π b + π d)
    (a : G) (b : H) (hn : ¬∃ t, Extension.Solution K ok π t ∧ t a = π b) :
    C.Cost S (assignmentCost (Fintype.card X) (Fintype.card H) (Fintype.card G))
      (V.guard {(a,b)}) := by
  obtain ⟨l, hl, h⟩ := separate V hw hd hex hπ a b hn
  let r := l.comp (V.pull K π a)
  let f := accepts F (fun u => r (bit K u))
  have w := (room_bound _).1.trans hw
  have hw₁ := (V.guard_width {(a,b)}).mono C.positive
  have eq : V.guard ∅ * reject F r * V.guard {(a,b)} = V.guard {(a,b)} * reject F r := by
    rw [V.guard_empty, one_mul, mul_comm]
  have he := h.mul hw₁ (by
    rw [eq]
    exact ((V.guard_width _).mul (reject_width _ r)).mono (by omega))
  rw [eq] at he
  have ha : C.Cost S (branchCost (Fintype.card X)) (V.guard {(a,b)} * f) := by
    apply V.branch (by rw [Finset.card_singleton]; omega) (test_width _ r) (by omega)
    intro _ u hu
    simp [r, accepts, V.answer K hu π (Finset.mem_singleton_self _), hl]
  have hsum : V.guard {(a,b)} * reject F r + V.guard {(a,b)} * f = V.guard {(a,b)} := by
    change V.guard {(a,b)} * (1-f) + V.guard {(a,b)} * f = _
    rw [mul_sub, mul_one, sub_add_cancel]
  have hout := he.add ha (by rwa [hsum])
  rw [hsum] at hout
  exact hout

theorem eliminate (hw : room (Fintype.card K) ≤ C.width) (hd : 3 ≤ D)
    (hex : ∀ a b, ¬ok a b → C.Derived S (V.guard {(a,b)}))
    (hπ : ∀ b d, π (b*d) = π b + π d)
    (a : G) (hn : ∀ b, ok a b → ¬∃ t, Extension.Solution K ok π t ∧ t a = π b) :
    C.Cost S (eliminationCost (Fintype.card X) (Fintype.card H) (Fintype.card G)) 1 := by
  have w := (room_bound _).1.trans hw
  have h (b : H) : C.Cost S
      (assignmentCost (Fintype.card X) (Fintype.card H) (Fintype.card G))
        (V.guard (insert (a,b) ∅) * 1) := by
    rw [mul_one,show insert (a,b) (∅ : Finset _) = {(a,b)} by simp]
    by_cases hb : ok a b
    · exact reject_answer V hw hd hex hπ a b (hn b hb)
    exact (hex a b hb).cost.mono (Nat.zero_le _)
  simpa only [V.guard_empty,mul_one,eliminationCost] using
    V.remove a (width_one _) (by omega) h

end PersistentTrace.Differences.Programs
