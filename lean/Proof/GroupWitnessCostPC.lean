module
public import Proof.GroupWitnessCostPCBasics
public import Proof.GroupWitnessCostGram

@[expose] public section

/-!
# The PC derivation following the row or column tree
-/
noncomputable section
namespace PersistentTrace.Tests.GramSearch
set_option autoImplicit false
open Fourier Fourier.PC MvPolynomial PCWork
open scoped Classical

section General
variable {A B I T L : Type} [Field L]
    {ask : I → T → A × B} {D : ℕ} {done : Finset (A × B) → Prop}
    {r : Finset I} {s : Finset (A × B)} {bad : Finset (A × B) → Prop}
    [Fintype A] [Fintype B] [Fintype T]

/-- With all child assignments available, one input, at most D
multiplications, a sum and one subtraction remove a query. -/
theorem PCWork.eliminate {l : List (MvPolynomial (A × B) L)}
    (h : Script (PermAxiom bad) D l) (hs : s.card + 1 ≤ D)
    (q : T → A × B) (hi : Function.Injective q)
    (ha : PermAxiom bad ((∑ t, (X (q t) : MvPolynomial (A × B) L)) - 1))
    (hp : ∀ t, assignPoly L (insert (q t) s) ∈ l) :
    Adds (PermAxiom bad) D l (Fintype.card T + D + 4) (assignPoly L s) := by
  by_cases he : ∃ t, q t ∈ s
  · obtain ⟨t,ht⟩ := he
    exact ⟨l,h,List.Subset.refl _,by omega,by simpa only [Finset.insert_eq_of_mem ht] using hp t⟩
  let R := (∑ t, (X (q t) : MvPolynomial (A × B) L)) - 1
  let m := assignPoly L s
  have hR : R.totalDegree ≤ 1 := degree_sum_sub_one q
  have hl : Script (PermAxiom bad) D (R::l) := .cons h (.ax ha (hR.trans (by omega)))
  obtain ⟨t,ht,hsub,hk,hP⟩ := times hl List.mem_cons_self s (by omega)
  let v := fun i => m * X (q i)
  have hv (i : T) : v i ∈ t := by
    unfold v m
    rw [mul_comm,← assign_insert L _ _ (fun h => he ⟨i,h⟩)]
    exact hsub (List.mem_cons_of_mem _ (hp i))
  have hinj : Function.Injective v := by
    have hm : m ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun _ _ => X_ne_zero _)
    intro i j hij
    exact hi (X_injective (mul_left_cancel₀ hm hij))
  let Z := Finset.univ.image v
  have hz : ∀ p ∈ Z, p ∈ t := by
    intro p h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact hv i
  obtain ⟨u,hu,hts,hn⟩ := extend_sum ht hP Z hz (fun _ => 1)
  have e : ∑ i ∈ Z, (1:L) • i = m * ∑ j, X (q j) := by
    rw [Finset.mul_sum]
    unfold Z
    rw [Finset.sum_image hinj.injOn]
    simp [v]
  rw [e] at hu hn
  have er : (1:L) • (m * ∑ j, X (q j)) + (-1:L) • (m * R) = m := by
    simp [R,mul_sub]
  have hm : Degree D m := (assign_degree L s).trans (by omega)
  have step := Step.lin (Ax := PermAxiom bad) (D := D) 1 (-1)
    (List.mem_cons_self (a := m * ∑ j, X (q j)) (l := u))
    (List.mem_cons_of_mem _ (hts hP)) (by rw [er]; exact hm)
  rw [er] at step
  refine ⟨_,.cons hu step,fun _ hh => List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (hts (hsub (List.mem_cons_of_mem _ hh)))),?_,List.mem_cons_self⟩
  have hZ : Z.card = Fintype.card T := by
    rw [show Z = _ from rfl,Finset.card_image_of_injective _ hinj,Finset.card_univ]
  rw [List.length_cons]
  rw [List.length_cons] at hk
  omega

theorem Tree.pc_add {l : List (MvPolynomial (A × B) L)}
    (tree : Tree ask D done r s) (hi : ∀ i, Function.Injective (ask i))
    (input : ∀ i, PermAxiom bad ((∑ b, (X (ask i b) : MvPolynomial (A × B) L)) - 1))
    (h : Script (PermAxiom bad) D l)
    (last : ∀ a, done a → ∃ t, t ⊆ a ∧ assignPoly L t ∈ l) :
    Adds (PermAxiom bad) D l ((D+5) * Tree.total (Fintype.card T) r.card - 1)
      (assignPoly L s) := by
  induction tree generalizing l with
  | leaf hd ha =>
    obtain ⟨t,ht,hp⟩ := last _ ha
    exact (weaken h hp ht hd).mono (by rw [Finset.card_empty,Tree.total,mul_one]; omega)
  | @query r s i hnot hs child ih =>
    let n := (D+5) * Tree.total (Fintype.card T) r.card - 1
    let f := fun y => assignPoly L (insert (ask i y) s)
    have step : ∀ y ∈ (Finset.univ : Finset T), ∀ t, Script (PermAxiom bad) D t →
        l ⊆ t → Adds (PermAxiom bad) D t n (f y) := by
      intro y _ t ht ht'
      apply ih y ht
      intro a ha
      obtain ⟨u,hu,hp⟩ := last a ha
      exact ⟨u,hu,ht' hp⟩
    obtain ⟨t,ht,hsub,hk,hp⟩ := collect _ _ h step
    obtain ⟨u,hu,hts,hn,hm⟩ := PCWork.eliminate ht hs (ask i) (hi i) (input i)
      (fun y => hp y (Finset.mem_univ _))
    refine ⟨u,hu,fun _ hh => hts (hsub hh),?_,hm⟩
    rw [Finset.card_univ] at hk
    rw [Finset.card_insert_of_notMem hnot,Tree.total,mul_add,mul_one,mul_left_comm]
    have hpos : 1 ≤ Tree.total (Fintype.card T) r.card := by
      cases r.card <;> simp [Tree.total]
    have hmul : 1 ≤ (D+5) * Tree.total (Fintype.card T) r.card :=
      Nat.mul_pos (by omega) hpos
    rw [← show n + 1 = (D+5) * Tree.total (Fintype.card T) r.card by unfold n; omega,
      mul_add,mul_one]
    omega

theorem Tree.pc_script (L : Type) [Field L]
    (tree : Tree ask D done r s) (hd : 5 ≤ D) (hi : ∀ i, Function.Injective (ask i))
    (input : ∀ i, PermAxiom bad ((∑ b, (X (ask i b) : MvPolynomial (A × B) L)) - 1))
    (last : ∀ a, done a → Small bad a) :
    ∃ p, Script (PermAxiom (F := L) bad) D p ∧
      p.length ≤ poolCost (Fintype.card (A × B)) + (D+5) * tree.nodes ∧ assignPoly L s ∈ p := by
  obtain ⟨l,hl,hc,ha⟩ := library bad L hd
  obtain ⟨p,hp,_,hk,hm⟩ := tree.pc_add hi input hl (fun a h => ha a (last a h))
  exact ⟨p,hp,by rw [tree.node_count]; omega,hm⟩

end General
section Gram
open Encoding
variable {K I X D Y : Type} [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup D] [Module K D] [AddCommGroup Y] [Module K Y]
    {F : Frame K I X} {l l' : Label K X D} [DecidableEq I]
    {i : I} {r : K} {z : F.G Y l'} [NeZero (2 : K)]

theorem small_up (hK : Form.NaturalScalars K) (hr : r ≠ 0)
    (hn : ¬ Admits i z) (u : Index F i → F.G Y l') (l : Label K X D) :
    Small TableBad (up F Y l i r z u) := by
  obtain ⟨k,t,_,h⟩ := local_conflict hK hr hn u l
  exact ⟨_,_,_,Finset.insert_subset (Finset.mem_union_left _ (Finset.mem_singleton_self _))
    (Finset.insert_subset (up_mem _ _ _ _ _ _ _ k)
      (Finset.singleton_subset_iff.mpr (up_mem _ _ _ _ _ _ _ t))),h⟩

variable [Fintype (F.G Y l)] [Fintype (F.G Y l')] {w : ℕ}

theorem rows_pc (L : Type) [Field L] (hK : Form.NaturalScalars K)
    (hr : r ≠ 0) (hn : ¬ Admits i z) (hd : 5 ≤ w) (tree : Rows F Y l i r z w) :
    ∃ p, Script (PermAxiom (F := L) TableBad) w p ∧
      p.length ≤ poolCost (Fintype.card (F.G Y l × F.G Y l')) + (w+5) * tree.nodes ∧
      MvPolynomial.X (axisPoint F Y l i r,z) ∈ p := by
  rw [← assign_singleton]
  apply Tree.pc_script L tree hd
  · intro _ _ _ he
    exact congrArg Prod.snd he
  · exact fun _ => .row _
  · rintro _ ⟨u,rfl⟩
    exact small_up hK hr hn u l

theorem columns_pc (L : Type) [Field L] (hK : Form.NaturalScalars K)
    (hr : r ≠ 0) (hn : ¬ Admits i z) (hd : 5 ≤ w) (tree : Columns F Y l i r z w) :
    ∃ p, Script (PermAxiom (F := L) TableBad) w p ∧
      p.length ≤ poolCost (Fintype.card (F.G Y l' × F.G Y l)) + (w+5) * tree.nodes ∧
      MvPolynomial.X (z,axisPoint F Y l i r) ∈ p := by
  rw [← assign_singleton]
  apply Tree.pc_script L tree hd
  · intro _ _ _ he
    exact congrArg Prod.fst he
  · exact fun _ => .column _
  · rintro _ ⟨u,rfl⟩
    obtain ⟨a,b,c,ht,he⟩ := small_up hK hr hn u l
    rw [← flip_up]
    refine ⟨a.swap,b.swap,c.swap,?_,?_⟩
    · rw [← flip_singleton,← flip_insert,← flip_insert]
      exact Finset.image_mono Prod.swap ht
    · simpa only [flip_insert,flip_singleton] using he.switch table_flip

end Gram
end PersistentTrace.Tests.GramSearch
