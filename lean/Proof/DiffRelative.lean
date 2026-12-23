module
public import Proof.DiffRelativeCharts
public import Proof.DiffRelativeDerivation

@[expose] public section

/-!
# Ordinary PC with a separate degree bound after membership tests

Scripts store the latest line first. For an initial script t, a suffix
l therefore forms the complete script l ++ t. Every new step in l uses
the original input axioms or earlier lines with the ordinary PC rules.
-/
noncomputable section
namespace PersistentTrace.Differences.Relative
set_option autoImplicit false
open Encoding MvPolynomial Fourier Tests Module Native
open scoped Classical
universe u

section Suffix
variable {X : Type} {F : Type u} [Field F] {Ax : MvPolynomial X F → Prop}
    {D E : ℕ} {l t : List (MvPolynomial X F)} {P : MvPolynomial X F}

/-- The degree restriction applies to the added steps only. -/
inductive Suffix (Ax : MvPolynomial X F → Prop) (D : ℕ) (t : List (MvPolynomial X F)) :
    List (MvPolynomial X F) → Prop
  | nil : Suffix Ax D t []
  | cons {l : List (MvPolynomial X F)} {P : MvPolynomial X F} (prev : Suffix Ax D t l) (step : PC.Step Ax D (l ++ t) P) :
      Suffix Ax D t (P :: l)

theorem Suffix.degree (h : Suffix Ax D t l) (hp : P ∈ l) : Degree D P := by
  induction h with
  | nil => cases hp
  | cons _ step ih =>
    rcases List.mem_cons.mp hp with rfl|hp
    · exact step.degree
    exact ih hp

private theorem raise_step (h : PC.Step Ax D l P) (hd : D ≤ E) : PC.Step Ax E l P := by
  cases h with
  | ax ha hp => exact .ax ha (Nat.le_trans hp hd)
  | lin a b ha hb hp => exact .lin a b ha hb (Nat.le_trans hp hd)
  | mul i ha hp => exact .mul i ha (Nat.le_trans hp hd)

theorem Suffix.attach (h : Suffix Ax D t l) (ht : PC.Script Ax E t) (hd : D ≤ E) :
    PC.Script Ax E (l ++ t) := by
  induction h with
  | nil => exact ht
  | cons _ step ih => exact .cons ih (raise_step step hd)

private theorem append_script (h : PC.Script Ax D l) (ht : PC.Script Ax E t) (hd : D ≤ E) :
    PC.Script Ax E (l ++ t) := by
  induction h with
  | nil => exact ht
  | cons _ step ih =>
    apply PC.Script.cons ih
    cases raise_step step hd with
    | ax ha hp => exact .ax ha hp
    | lin a b ha hb hp =>
      exact .lin a b (List.mem_append.mpr (.inl ha)) (List.mem_append.mpr (.inl hb)) hp
    | mul i ha hp => exact .mul i (List.mem_append.mpr (.inl ha)) hp

end Suffix

variable {G H : Type} [Group G] [Group H] [Fintype G] [Fintype H]
    {c : G} {d : H} {g : Finset (G × H)}
    {F : Type u} [Field F] {D : ℕ} {l t : List (MvPolynomial (G × H) F)}

/-- Every guarded membership exclusion is already present in t. -/
def Contains (c : G) (d : H) (g : Finset (G × H)) (t : List (MvPolynomial (G × H) F)) :
    Prop := ∀ P, Previous c d g P → P ∈ t

omit [Fintype G] [Fintype H] in
private theorem membership_test (hc : (c,d) ∈ g) {a : G} {b : H}
    (hn : ¬ Matches c d a b) (hd : 5 ≤ D) (hg : g.card + 1 ≤ D) :
    Exclude TableBad D (insert (a,b) g) := by
  apply exclude_of_live ((Finset.card_insert_le _ _).trans hg)
  intro h
  have h₁ : (c,d) ∈ insert (a,b) g := Finset.mem_insert_of_mem hc
  have h₂ := Finset.mem_insert_self (a,b) g
  have hj := h.J_test hd h₁ h₂
  exact hn ⟨hj,and_congr hj (radical_test h hd h₁ h₂)⟩

/-- Prepare all membership tests on the literal uncolored input.
There are at most as many tests as assignment bits. -/
theorem prepare (F : Type u) [Field F] (hc : (c,d) ∈ g) (hd : 5 ≤ D) (hg : g.card + 1 ≤ D) :
    ∃ t, PC.Script (Tables G H F) D t ∧ Contains c d g t ∧
      t.length ≤ Fintype.card (G × H) * PC.budget (Fintype.card (G × H)) D := by
  let n := PC.budget (Fintype.card (G × H)) D
  have aux (s : Finset (G × H)) :
      ∃ t, PC.Script (Tables G H F) D t ∧
        (∀ x ∈ s, ¬ Matches c d x.1 x.2 → assignPoly F (insert x g) ∈ t) ∧
        t.length ≤ s.card * n := by
    induction s using Finset.induction_on with
    | empty => exact ⟨[],.nil,by simp,by simp⟩
    | @insert x s hx ih =>
      obtain ⟨t,ht,hp,hl⟩ := ih
      rw [Finset.card_insert_of_notMem hx,Nat.succ_mul]
      by_cases hm : Matches c d x.1 x.2
      · refine ⟨t,ht,?_,hl.trans (Nat.le_add_right _ _)⟩
        intro y hy h
        rcases Finset.mem_insert.mp hy with rfl|hy
        · exact False.elim (h hm)
        exact hp y hy h
      have e := membership_test hc hm hd hg
      have h := (tables_exact.pc (by omega)).mpr (e.pc F)
      obtain ⟨u,hu,hu'⟩ := PC.compress h
      refine ⟨_,append_script hu ht le_rfl,?_,?_⟩
      · intro y hy hy'
        rcases Finset.mem_insert.mp hy with rfl|hy
        · exact List.mem_append.mpr (.inl List.mem_cons_self)
        exact List.mem_append.mpr (.inr (hp _ hy hy'))
      rw [List.length_append,Nat.add_comm]
      exact Nat.add_le_add hl hu'
  obtain ⟨t,ht,hp,hl⟩ := aux Finset.univ
  rw [Finset.card_univ] at hl
  refine ⟨t,ht,?_,hl⟩
  rintro _ ⟨_,⟨a,b,hn,rfl⟩,rfl⟩
  exact hp (a,b) (Finset.mem_univ _) hn

private theorem classify {P : MvPolynomial (G × H) F} (h : Input (extra c d g) P) :
    Tables G H F P ∨ Previous c d g P := by
  cases h with
  | boolean i => exact .inl (.boolean i)
  | row a => exact .inl (.row a)
  | column b => exact .inl (.column b)
  | rowConflict a hn => exact .inl (.rowConflict a hn)
  | columnConflict b hn => exact .inl (.columnConflict b hn)
  | forbidden h => exact Or.imp_left (fun x => Input.forbidden x) h

/-- Replace a reference to a stored exclusion by an ordinary binary
linear combination of its earlier occurrence with itself. -/
theorem discharge (h : PC.Script (Input (extra c d g)) D l) (ht : Contains c d g t) :
    Suffix (Tables G H F) D t l := by
  induction h with
  | nil => exact .nil
  | @cons P u _ step ih =>
    apply Suffix.cons ih
    cases step with
    | ax ha hp =>
      rcases classify ha with ha|ha
      · exact .ax ha hp
      have hm : P ∈ u ++ t := List.mem_append.mpr (.inr (ht P ha))
      have hs : PC.Step (Tables G H F) D (u ++ t) ((1:F) • P + (0:F) • P) :=
        .lin 1 0 hm hm (by simpa using hp)
      simpa using hs
    | lin a b ha hb hp =>
      exact .lin a b (List.mem_append.mpr (.inl ha)) (List.mem_append.mpr (.inl hb)) hp
    | mul i ha hp => exact .mul i (List.mem_append.mpr (.inl ha)) hp

section Rank
variable {A B : Type} [AddCommGroup A] [AddCommGroup B] {p : ℕ} [Fact p.Prime]
    [Module (ZMod p) A] [Module (ZMod p) B]
    [FiniteDimensional (ZMod p) A] [FiniteDimensional (ZMod p) B] [Fintype A] [Fintype B]
    [CharP F p]

/-- Any existing membership prefix suffices. The proof field may be
an arbitrary extension of the prime field. -/
theorem after_membership (P : Chart c A) (Q : Chart d B)
    (hr : finrank (ZMod p) A ≠ finrank (ZMod p) B) (ht : Contains c d g t) :
    ∃ u, Suffix (Tables G H F) (g.card + 3) t (assignPoly F g :: u) ∧
      (assignPoly F g :: u).length ≤ PC.budget (Fintype.card (G × H)) (g.card + 3) := by
  obtain ⟨u,hu,hl⟩ := relative_script F P Q g hr
  exact ⟨u,discharge hu ht,hl⟩

end Rank

/-- The initial membership budget can be smaller than the overall bound. -/
def preparationDegree (g : Finset (G × H)) := max 5 (g.card + 1)

section Frame
variable {p : ℕ} [Fact p.Prime] [NeZero (2 : ZMod p)] {I X L Y : Type} [DecidableEq I]
    [AddCommGroup X] [AddCommGroup L] [AddCommGroup Y]
    [Module (ZMod p) X] [Module (ZMod p) L] [Module (ZMod p) Y]
    {M : Frame (ZMod p) I X} {l l' : Label (ZMod p) X L}
    [Fintype (M.G Y l)] [Fintype (M.G Y l')]
    {g : Finset (M.G Y l × M.G Y l')} {c : M.G Y l} {d : M.G Y l'}

local notation "N" => Fintype.card (M.G Y l × M.G Y l')
local notation "Ax" => Tables (M.G Y l) (M.G Y l')

/-- A complete ordinary PC script with a genuine degree-(g+3) suffix.
This includes central lines of rank zero in either orientation. -/
theorem native_pc (k : Type u) [Field k] [CharP k p] (hc : (c,d) ∈ g)
    (hz : c.x = 0) (hz' : d.x = 0) (hr : rowCount c ≠ rowCount d) :
    ∃ t u,
      PC.Script (Ax k) (preparationDegree g) t ∧ Contains c d g t ∧
      Suffix (Ax k) (g.card + 3) t (assignPoly k g :: u) ∧
      PC.Script (Ax k) (max 5 (g.card + 3)) ((assignPoly k g :: u) ++ t) ∧
      t.length ≤ N * PC.budget N (preparationDegree g) ∧
      (assignPoly k g :: u).length ≤ PC.budget N (g.card + 3) := by
  have hK := Form.naturalScalars_zmod p
  obtain ⟨a,ha,⟨P⟩⟩ := central_chart hK hz
  obtain ⟨b,hb,⟨Q⟩⟩ := central_chart hK hz'
  have hd : finrank (ZMod p) (Plane (ZMod p) a) ≠ finrank (ZMod p) (Plane (ZMod p) b) :=
    fun he => hr (ha.trans ((congrArg (Nat.card (ZMod p) ^ ·) he).trans hb.symm))
  obtain ⟨t,ht,hs,hl⟩ := prepare k hc (D := preparationDegree g) (le_max_left _ _) (le_max_right _ _)
  obtain ⟨u,hu,hu'⟩ := after_membership P Q hd hs
  have ht' : PC.Script (Ax k) (max 5 (g.card + 3)) t := by
    simpa only [List.append_nil] using append_script ht .nil
      (show preparationDegree g ≤ max 5 (g.card + 3) by unfold preparationDegree; omega)
  exact ⟨t,u,ht,hs,hu,hu.attach ht' (le_max_right _ _),hl,hu'⟩

end Frame
end PersistentTrace.Differences.Relative
