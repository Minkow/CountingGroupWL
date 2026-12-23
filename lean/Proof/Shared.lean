module
public import Proof.BooleanProof

@[expose] public section

/-! Sharing the short assignment tests. The saturation lemma is insensitive
to the depth of the derivation and charges each possible conclusion once. -/
noncomputable section
namespace PersistentTrace.RO.System
set_option autoImplicit false
open scoped Classical
variable {X F ι : Type} [Field F] {C : System X F}
variable {n : ℕ} {S : Pool X F}

theorem Cost.pool {I : Finset ι} {f : ι → Fn X F}
    (h : ∀ i ∈ I, C.Cost S n (f i)) :
    ∃ T : Pool X F, T.card ≤ S.card + I.card * n ∧ S ⊆ T ∧
      ∀ i ∈ I, C.Derived T (f i) := by
  induction I using Finset.induction_on with
  | empty => exact ⟨S, by simp, Finset.Subset.refl _, by simp⟩
  | @insert i I hi ih =>
    obtain ⟨T, ht, hs, hp⟩ := ih fun j hj => h _ (Finset.mem_insert_of_mem hj)
    obtain ⟨E, he, hd⟩ := h _ (Finset.mem_insert_self i I)
    refine ⟨T ∪ E, ?_, hs.trans Finset.subset_union_left, ?_⟩
    · rw [Finset.card_insert_of_notMem hi, Nat.add_mul, one_mul]
      exact (Finset.card_union_le _ _).trans (by omega)
    · intro j hj
      obtain rfl|h' := Finset.mem_insert.mp hj
      · exact hd.mono (Finset.union_subset_union hs (Finset.Subset.refl _))
      exact (hp _ h').mono Finset.subset_union_left

theorem saturate (C : System X F) (I : Finset ι) (P : ι → Prop) (f : ι → Fn X F) (n : ℕ)
    (bounded : ∀ i, P i → i ∈ I)
    (progress : ∀ S : Pool X F, (∃ i, P i ∧ ¬ C.Derived S (f i)) →
      ∃ j, P j ∧ ¬ C.Derived S (f j) ∧ C.Cost S n (f j)) :
    ∃ S : Pool X F, S.card ≤ I.card * n ∧ ∀ i, P i → C.Derived S (f i) := by
  let result := ∃ S : Pool X F, S.card ≤ I.card * n ∧ ∀ i, P i → C.Derived S (f i)
  suffices aux : ∀ r : ℕ, ∀ (D : Finset ι) (S : Pool X F),
      D ⊆ I → S.card ≤ D.card * n → I.card ≤ r + D.card →
      (∀ i ∈ D, C.Derived S (f i)) → result from
    aux I.card ∅ ∅ (by simp) (by simp) (by simp) (by simp)
  intro r
  induction r with
  | zero =>
    intro D S hd hs hr hp
    have e := Finset.eq_of_subset_of_card_le hd (by omega)
    subst D
    exact ⟨S,hs,fun i hi => hp i (bounded _ hi)⟩
  | succ r ih =>
    intro D S hd hs hr hp
    by_cases he : ∃ i, P i ∧ ¬ C.Derived S (f i)
    · obtain ⟨i, h, hn, E, hc, p⟩ := progress S he
      have hi : i ∉ D := fun h' => hn (hp i h')
      apply ih (insert i D) (S ∪ E) (Finset.insert_subset (bounded i h) hd)
      · rw [Finset.card_insert_of_notMem hi, Nat.add_mul, one_mul]
        exact (Finset.card_union_le _ _).trans (Nat.add_le_add hs hc)
      · rw [Finset.card_insert_of_notMem hi]; omega
      · intro j hj
        obtain rfl|h' := Finset.mem_insert.mp hj
        · exact p
        exact (hp _ h').mono Finset.subset_union_left
    · exact ⟨S, hs.trans (Nat.mul_le_mul_right _ (Finset.card_le_card hd)),
        fun i h => by_contra fun H => he ⟨i,h,H⟩⟩

/-- Row and column elimination, carrying any fixed factor representable
in a small width. The partial sums have a width-two factor. -/
theorem cost_eliminate [Fintype X] [Fintype ι] {v r : ℕ} (i : ι → X)
    (hi : Function.Injective i) {p : Fn X F} (hw : Width C.order v p)
    (hv : 3*v ≤ C.width)
    (hrow : C.Cost S r ((∑ j, lit F (i j)) - 1))
    (h : ∀ j, C.Cost S n (lit F (i j) * p)) :
    C.Cost S (1 + Fintype.card ι * (n+1) + (r+1) + 1) p := by
  have part (s : Finset ι) : Width C.order 2 (∑ j ∈ s, lit F (i j)) := by
    have hh := width_partial (F := F) C.order (s.image i)
    rwa [partialSum, Finset.sum_image hi.injOn] at hh
  have hlin : C.Fits p := hw.mono (by omega)
  have hsum := Cost.sum Finset.univ (fun j => lit F (i j) * p) (fun j _ => h j)
    (fun s _ => by rw [← Finset.sum_mul]; exact ((part s).mul hw).mono (by omega))
  rw [Finset.card_univ, ← Finset.sum_mul] at hsum
  have hr := hrow.mul hlin ((((part _).sub (width_one C.order)).mul hw).mono (by omega))
  have eq : (∑ j, lit F (i j)) * p - ((∑ j, lit F (i j)) - 1) * p = p := by
    rw [sub_mul, one_mul, sub_sub_cancel]
  exact eq ▸ hsum.sub hr (by rwa [eq])

end PersistentTrace.RO.System
