module
public import Proof.GroupWitnessCostGram
public import Proof.PermPrograms

@[expose] public section

/-!
# Local script cost of the original Gram test

We share all exclusions on at most five assignments. At a terminal
it suffices to multiply one of these by the terminal mask. Every
internal node uses one row or column elimination. This charges a single
central-pair exclusion in the dynamic Boolean model.
-/
noncomputable section
namespace PersistentTrace.Tests.GramSearch
set_option autoImplicit false
open Encoding Fourier RO RO.System
open scoped Classical

section General
variable {A B I T L : Type} [Field L]
    {ask : I → T → A × B} {D : ℕ} {done : Finset (A × B) → Prop}
    {r : Finset I} {s : Finset (A × B)} {bad : Finset (A × B) → Prop}
    [Fintype A] [Fintype B] [Fintype T]

/-- Four new lines plus one partial sum per child at a query, at
most one new line at a leaf. The bound counts extra lines after
the premise pool has been prepared. -/
theorem Tree.mask_cost {C : RO.System (A × B) L} {S : Pool (A × B) L}
    (tree : Tree ask D done r s) (hw : 3 ≤ C.width) (hi : ∀ i, Function.Injective (ask i))
    (input : ∀ i, C.Cost S 1 ((∑ b, lit L (ask i b)) - 1))
    (last : ∀ a, done a → ∃ t, t ⊆ a ∧ C.Derived S (mask L t)) :
    C.Cost S (5 * Tree.total (Fintype.card T) r.card - 1) (mask L s) := by
  induction tree with
  | @leaf a _ h =>
    obtain ⟨t,ht,hp⟩ := last a h
    have ha : C.Fits (mask L a) := (width_mask C.order a).mono C.positive
    have p := hp.cost.mul ha (by rwa [mask_weaken ht])
    rw [mask_weaken ht] at p
    exact p.mono (by simp [Tree.total])
  | @query r s i h _ child ih =>
    let n := 5 * Tree.total (Fintype.card T) r.card - 1
    have he := cost_eliminate (C := C) (n := n) (ask i) (hi i)
      (width_mask C.order s) (by simpa using hw) (input i)
      (fun b => by rw [← mask_insert]; exact ih b)
    apply he.mono
    rw [Finset.card_insert_of_notMem h,Tree.total]
    have hp : 1 ≤ Tree.total (Fintype.card T) r.card := by
      cases r.card <;> simp [Tree.total]
    rw [show n + 1 = 5 * Tree.total (Fintype.card T) r.card by unfold n; omega, mul_add,
      mul_one,mul_left_comm]
    omega

/-- An actual single-order script containing the required assignment
exclusion. Its input pool has width-three lines and uses only
five-assignment exclusions. -/
theorem Tree.script [Nonempty A] [Nonempty B] (L : Type) [Field L] (o : RO.Order (A × B))
    (tree : Tree ask D done r s) (hi : ∀ i, Function.Injective (ask i))
    (input : ∀ (S : Pool (A × B) L) i,
      (permutation L o 3 (by decide) bad).Cost S 1 ((∑ b, lit L (ask i b)) - 1))
    (last : ∀ a, done a → ∃ t, t ⊆ a ∧ Exclude bad 5 t) :
    ∃ p, (permutation L o 3 (by decide) bad).Script p ∧
      p.length ≤ testsBudget A B 5 + 5 * tree.nodes ∧ mask L s ∈ p := by
  obtain ⟨S,hS,hp⟩ := compile_tests L o (w := 3) (by decide) le_rfl bad 5
  have h := tree.mask_cost le_rfl hi (input S) (by
    intro a ha
    obtain ⟨t,ht,he⟩ := last a ha
    exact ⟨t,ht,hp t he⟩)
  obtain ⟨p,hs,hl,hm⟩ := h.toScript
  exact ⟨p,hs,by rw [tree.node_count]; omega,hm⟩

end General

section Gram
variable {K I X D Y : Type} [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup D] [Module K D] [AddCommGroup Y] [Module K Y]
    {F : Frame K I X} {l l' : Label K X D} [DecidableEq I]
    {i : I} {r : K} {z : F.G Y l'} [NeZero (2 : K)]

theorem close_piece (hK : Form.NaturalScalars K) (hr : r ≠ 0)
    (hn : ¬ Admits i z) (u : Index F i → F.G Y l') (l : Label K X D) :
    ∃ t, t ⊆ up F Y l i r z u ∧ Exclude TableBad 5 t := by
  obtain ⟨k,t,_,h⟩ := local_conflict hK hr hn u l
  exact ⟨_,Finset.insert_subset (Finset.mem_union_left _ (Finset.mem_singleton_self _))
    (Finset.insert_subset (up_mem _ _ _ _ _ _ _ k)
      (Finset.singleton_subset_iff.mpr (up_mem _ _ _ _ _ _ _ t))),h⟩

variable [Fintype (F.G Y l)] [Fintype (F.G Y l')] {w : ℕ}

theorem rows_script (L : Type) [Field L] (o : RO.Order (F.G Y l × F.G Y l'))
    (hK : Form.NaturalScalars K) (hr : r ≠ 0) (hn : ¬ Admits i z)
    (tree : Rows F Y l i r z w) :
    ∃ p, (permutation L o 3 (by decide) TableBad).Script p ∧
      p.length ≤ testsBudget (F.G Y l) (F.G Y l') 5 + 5 * tree.nodes ∧
      lit L (axisPoint F Y l i r,z) ∈ p := by
  rw [← mask_single]
  apply Tree.script L o tree
  · intro _ _ _ he
    exact congrArg Prod.snd he
  · intro S k
    exact row_input le_rfl _
  · rintro _ ⟨u,rfl⟩
    exact close_piece hK hr hn u l

theorem columns_script (L : Type) [Field L] (o : RO.Order (F.G Y l' × F.G Y l))
    (hK : Form.NaturalScalars K) (hr : r ≠ 0) (hn : ¬ Admits i z)
    (tree : Columns F Y l i r z w) :
    ∃ p, (permutation L o 3 (by decide) TableBad).Script p ∧
      p.length ≤ testsBudget (F.G Y l') (F.G Y l) 5 + 5 * tree.nodes ∧
      lit L (z,axisPoint F Y l i r) ∈ p := by
  rw [← mask_single]
  apply Tree.script L o tree
  · intro _ _ _ he
    exact congrArg Prod.fst he
  · intro S k
    exact column_input le_rfl _
  · rintro _ ⟨u,rfl⟩
    obtain ⟨t,ht,he⟩ := close_piece hK hr hn u l
    rw [← flip_up]
    exact ⟨flip t,Finset.image_mono Prod.swap ht,he.switch table_flip⟩

end Gram
end PersistentTrace.Tests.GramSearch
