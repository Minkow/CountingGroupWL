module
public import Proof.PortDiffROGuard

@[expose] public section

/-! Both orientations of a subgroup chart in the guarded system.
The masks for the subgroup table use the original coordinates of the
ambient table or graph. All queried images outside the relevant chart
are discharged by its two membership tests. -/

noncomputable section
namespace PersistentTrace.Differences.Programs
set_option autoImplicit false
open Fourier Tests RO RO.System
open scoped Classical

variable {A B G H X F : Type} [Field F] [Fintype X] [Group G] [Group H] [Fintype G] [Fintype H]
    [Group A] [Group B] [Fintype A] [Fintype B] {C : RO.System X F} {S : Pool X F}
    {D : ℕ} {g : Finset (G × H)} {x : A →* G} {y : B →* H}

omit [Fintype G] [Fintype H] [Fintype A] [Fintype B] in
theorem reverse_chart (h : Guarded x y D g) : Guarded y x D (Tests.flip g) where
  src := h.tgt
  tgt := h.src
  forward b z hz := by
    have he := (h.backward b z hz).switch table_flip
    rwa [flip_insert, Prod.swap_prod_mk] at he
  backward a z hz := by
    have he := (h.forward a z hz).switch table_flip
    rwa [flip_insert, Prod.swap_prod_mk] at he

def rowBudget (m : ℕ) := m + 4 + m + 3

theorem rowBudget_pos (m : ℕ) : 1 ≤ rowBudget m := by unfold rowBudget; omega

omit [Fintype G] [Fintype A] in
theorem row_under (V : View G H C S D) (h : Guarded x y D g)
    (hw : 3 ≤ C.width) (a : A) :
    C.Cost S (rowBudget (Fintype.card X))
      (V.guard g * ((∑ b, lit F (V.index (x a,y b))) - 1)) := by
  have hi : Function.Injective (fun z => V.index (x a,z)) :=
    fun _ _ he => congrArg Prod.snd (V.inj he)
  apply restrict_row y h.tgt _ hi hw (V.guard_width _) (V.row (x a))
  intro b hb
  rw [mul_comm, ← V.guard_insert]
  exact V.tests _ (h.forward a b hb)

omit [Fintype G] [Fintype A] in
theorem conditioned_row (V : View G H C S D) (h : Guarded x y D g) (hw : 3 ≤ C.width)
    (a : A) (P : Pool X F) :
    (condition C S (V.guard g) (rowBudget_pos (Fintype.card X))).Cost P (Fintype.card X + 4)
      ((∑ b, lit F (V.index (x a,y b))) - 1) := by
  have hi : Function.Injective (fun b => V.index (x a,y b)) :=
    fun _ _ he => h.tgt (congrArg Prod.snd (V.inj he))
  apply Cost.mono (n := 1) _ (by omega)
  apply Cost.ax
  · exact row_under V h hw a
  exact ((width_sum_index C.order hi).sub (width_one _)).mono hw

omit [Fintype G] [Fintype A] [Fintype B] in
theorem guarded_image (V : View G H C S D) (x : A →* G) (y : B →* H)
    (s : Finset (A × B)) :
    V.guard g * mask F (s.image (V.index ∘ embedded x y)) =
      V.guard (g ∪ s.image (embedded x y)) := by
  rw [View.guard,View.guard,Finset.image_union,Finset.image_image,mask_union]

theorem chart_view (V : Duplex G H C S D) (h : Guarded x y D g)
    (hw : 3 ≤ C.width) (hd : g.card + 5 ≤ D) :
    ∃ P : Pool X F, P.card ≤ (Fintype.card X + 1)^5 ∧ Nonempty
      (Duplex A B (condition C S (V.fwd.guard g) (rowBudget_pos (Fintype.card X))) P 5) := by
  let j := V.fwd.index ∘ embedded x y
  let U := condition C S (V.fwd.guard g) (rowBudget_pos (Fintype.card X))
  let P := (assignments A B 5).image (fun s => mask F (s.image j))
  have hj : Function.Injective j := by
    intro a b he
    have hp := V.fwd.inj he
    exact Prod.ext (h.src (congrArg Prod.fst hp)) (h.tgt (congrArg Prod.snd hp))
  have hv : ∀ t, Exclude TableBad 5 t → U.Derived P (mask F (t.image j)) := by
    intro t ht
    have hm := Finset.mem_image_of_mem (fun s => mask F (s.image j)) (listed ht.bound)
    refine Derived.node hm (Rule.ax (deps := ∅) ?_ ((width_mask U.order _).mono U.positive)) (by simp)
    change C.Cost S (rowBudget (Fintype.card X)) (V.fwd.guard g * mask F (t.image j))
    rw [guarded_image]
    exact (V.fwd.tests _ (h.transfer hd ht)).cost.mono (Nat.zero_le _)
  let W : View A B U P 5 :=
    ⟨j,hj,fun a => conditioned_row V.fwd h hw a P,hv,by decide⟩
  refine ⟨P,?_,⟨⟨W,⟨j ∘ Prod.swap,hj.comp Prod.swap_injective,?_,
    reversed_tests W,by decide⟩,fun _ _ => rfl⟩⟩⟩
  · have hb := Nat.succ_le_succ (Fintype.card_le_of_injective j hj)
    exact Finset.card_image_le.trans ((list_size _ _ _).trans (Nat.pow_le_pow_left hb _))
  · intro b
    have he := conditioned_row V.rev (reverse_chart h) hw b P
    rw [V.reverse_guard] at he
    simp only [V.agree] at he
    exact he

end PersistentTrace.Differences.Programs
