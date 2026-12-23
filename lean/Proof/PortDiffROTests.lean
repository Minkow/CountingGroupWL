module
public import Proof.PortDiffTests
public import Proof.PortDiffROCost

@[expose] public section

/-! Shared compilation of assignment tests with derived rank leaves.
Each assignment is charged once above a pre-existing pool. The two
views must use the same variable in opposite orientations. -/

noncomputable section
namespace PersistentTrace.Differences.Programs
set_option autoImplicit false
open Fourier Tests RO RO.System
open scoped Classical

variable {G H X F : Type} [Field F] [Fintype X] [Group G] [Group H] [Fintype G] [Fintype H]
    {C : RO.System X F} {S : Pool X F} {D : ℕ}

/-- Two orientations of exactly the same table bits. -/
structure Duplex (G H : Type) [Group G] [Group H] [Fintype G] [Fintype H]
    (C : RO.System X F) (S : Pool X F) (D : ℕ) where
  fwd : View G H C S D
  rev : View H G C S D
  agree : ∀ a b, rev.index (b,a) = fwd.index (a,b)

theorem Duplex.reverse_guard (V : Duplex G H C S D) (s : Finset (G × H)) :
    V.rev.guard (Tests.flip s) = V.fwd.guard s := by
  unfold View.guard Tests.flip
  rw [Finset.image_image]
  apply congrArg (mask F)
  exact Finset.image_congr fun x _ => V.agree x.1 x.2

theorem Duplex.sizes (V : Duplex G H C S D) :
    Fintype.card (G × H) ≤ Fintype.card X ∧
    Fintype.card G ≤ Fintype.card X ∧ Fintype.card H ≤ Fintype.card X := by
  have h := Fintype.card_le_of_injective _ V.fwd.inj
  refine ⟨h,?_⟩
  rw [Fintype.card_prod] at h
  exact ⟨(Nat.le_mul_of_pos_right _ Fintype.card_pos).trans h,
    (Nat.le_mul_of_pos_left _ Fintype.card_pos).trans h⟩

omit [Fintype X] in
theorem above {I : Type} (P : I → Prop) (f : I → Fn X F) (n : ℕ) (A : Finset I)
    (hb : ∀ i, P i → i ∈ A)
    (step : ∀ T : Extension S, (∃ i, P i ∧ ¬ C.Derived T.val (f i)) →
      ∃ j, P j ∧ ¬ C.Derived T.val (f j) ∧ C.Cost T.val n (f j)) :
    ∃ T : Extension S, T.val.card ≤ S.card + A.card * n ∧
      ∀ i, P i → C.Derived T.val (f i) := by
  let goal := ∃ T : Extension S, T.val.card ≤ S.card + A.card * n ∧
      ∀ i, P i → C.Derived T.val (f i)
  suffices aux : ∀ k : ℕ, ∀ J : Finset I, ∀ T : Extension S, J ⊆ A →
      T.val.card ≤ S.card + J.card * n → A.card ≤ J.card + k →
      (∀ i ∈ J, C.Derived T.val (f i)) → goal from
    aux A.card ∅ ⟨S, Finset.Subset.refl _⟩ (by simp) (by simp) (by simp) (by simp)
  intro k
  induction k with
  | zero =>
    intro J T hj ht hk hd
    have he := Finset.eq_of_subset_of_card_le hj (by omega)
    subst J
    exact ⟨T,ht,fun i h => hd i (hb i h)⟩
  | succ k ih =>
    intro J T hj ht hk hd
    by_cases h : ∃ i, P i ∧ ¬ C.Derived T.val (f i)
    · obtain ⟨j,hj',hn,E,he,hp⟩ := step T h
      have hm : j ∉ J := fun hm => hn (hd _ hm)
      refine ih (insert j J) ⟨T.val ∪ E,T.property.trans Finset.subset_union_left⟩
        (Finset.insert_subset (hb _ hj') hj) ?_ ?_ ?_
      · rw [Finset.card_insert_of_notMem hm,Nat.succ_mul]
        exact (Finset.card_union_le _ _).trans (by omega)
      · rw [Finset.card_insert_of_notMem hm]; omega
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl|hi
        · exact hp
        exact (hd _ hi).mono Finset.subset_union_left
    exact ⟨T,ht.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Finset.card_le_card hj)) _),
      fun i hi => by_contra fun hn => h ⟨i,hi,hn⟩⟩

def assignments (G H : Type) [Fintype G] [Fintype H] (D : ℕ) :=
  (monomials (G × H) D).image Finsupp.support

private theorem small_monomial {x : X →₀ ℕ} (h : x.degree ≤ D) : x ∈ monomials X D := by
  obtain ⟨u,hu⟩ := exponent_word _ h
  exact Finset.mem_image.mpr ⟨u,Finset.mem_univ _,hu⟩

omit [Group G] [Group H] in
theorem listed {s : Finset (G × H)} (hs : s.card ≤ D) : s ∈ assignments G H D := by
  have he : (Tests.exponent s).degree = s.card := by simp [Tests.exponent]
  exact Finset.mem_image.mpr ⟨_,small_monomial (he.le.trans hs),exponent_support s⟩

omit [Group G] [Group H] in
theorem list_size (G H : Type) [Fintype G] [Fintype H] (D : ℕ) :
    (assignments G H D).card ≤ (Fintype.card (G × H)+1)^D :=
  Finset.card_image_le.trans (monomials_card _ _)

def testStep (x r : ℕ) := r + queryCost x x 0 + 1

theorem more_tests (V : Duplex G H C S D) (hw : 3 ≤ C.width) {r : ℕ}
    (rank : ∀ c d, c ∈ Subgroup.center G → d ∈ Subgroup.center H →
      Encoding.rowCount c ≠ Encoding.rowCount d → C.Cost S r (V.fwd.guard {(c,d)})) :
    ∃ T : Extension S, T.val.card ≤ S.card +
        (Fintype.card X+1)^D * testStep (Fintype.card X) r ∧
      ∀ s, Exclude Enhanced D s → C.Derived T.val (V.fwd.guard s) := by
  let n := testStep (Fintype.card X) r
  have hs := V.sizes
  have step (T : Extension S)
      (h : ∃ s, Exclude Enhanced D s ∧ ¬ C.Derived T.val (V.fwd.guard s)) :
      ∃ s, Exclude Enhanced D s ∧ ¬ C.Derived T.val (V.fwd.guard s) ∧
        C.Cost T.val n (V.fwd.guard s) := by
    obtain ⟨s,he,hn⟩ := h
    have skip {t : Finset (G × H)} (ht : Exclude TableBad D t) :
        C.Derived T.val (V.fwd.guard t) := (V.fwd.tests _ ht).mono T.property
    induction he with
    | rowConflict a b c hn' hd => exact False.elim (hn (skip (.rowConflict _ _ _ hn' hd)))
    | columnConflict b a c hn' hd => exact False.elim (hn (skip (.columnConflict _ _ _ hn' hd)))
    | forbidden ht hd =>
      rcases ht with ht|⟨c,d,rfl,hc,hd',hr⟩
      · exact False.elim (hn (skip (.forbidden ht hd)))
      exact ⟨_,.forbidden (.inr ⟨c,d,rfl,hc,hd',hr⟩) hd,hn,
        (enlarge (rank _ _ hc hd' hr) T).mono (by unfold n testStep; omega)⟩
    | @weaken s t he hst hb ih =>
      by_cases hd : C.Derived T.val (V.fwd.guard s)
      · have h₀ := (V.fwd.guard_width t).mono C.positive
        have e : V.fwd.guard s * V.fwd.guard t = V.fwd.guard t :=
          mask_weaken (Finset.image_mono V.fwd.index hst)
        have hp := hd.cost.mul h₀ (by rwa [e])
        rw [e] at hp
        exact ⟨_,.weaken he hst hb,hn,hp.mono (by unfold n testStep; omega)⟩
      exact ih hd
    | @row s a hb hp ih =>
      by_cases h : ∀ b : H, C.Derived T.val (V.fwd.guard (insert (a,b) s))
      · have he := (grow V.fwd T).remove (s := s) (n := 0) a (width_one _) (by omega)
          (fun b => by rw [mul_one]; exact (h b).cost)
        rw [mul_one] at he
        exact ⟨_,.row a hb hp,hn,he.mono (by unfold n testStep queryCost; omega)⟩
      obtain ⟨b,hb'⟩ := not_forall.mp h
      exact ih b hb'
    | @column s b hb hp ih =>
      by_cases h : ∀ a : G, C.Derived T.val (V.fwd.guard (insert (a,b) s))
      · have h' (a : G) : C.Cost T.val 0 (V.rev.guard (insert (b,a) (Tests.flip s)) * 1) := by
          rw [mul_one, ← show Tests.flip (insert (a,b) s) = insert (b,a) (Tests.flip s) from flip_insert (a,b) s,
            V.reverse_guard]
          exact (h a).cost
        have he := (grow V.rev T).remove (s := Tests.flip s) b (width_one _) (by omega) h'
        rw [mul_one] at he
        change C.Cost _ _ (V.rev.guard (Tests.flip s)) at he
        rw [V.reverse_guard] at he
        exact ⟨_,.column b hb hp,hn,he.mono (by unfold n testStep queryCost; omega)⟩
      obtain ⟨a,ha'⟩ := not_forall.mp h
      exact ih a ha'
  obtain ⟨T,hT,h⟩ := above (Exclude Enhanced D) V.fwd.guard n (assignments G H D)
    (fun _ he => listed he.bound) step
  have hb := (list_size G H D).trans (Nat.pow_le_pow_left (Nat.succ_le_succ hs.1) D)
  exact ⟨T,hT.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hb) _),h⟩

end PersistentTrace.Differences.Programs
