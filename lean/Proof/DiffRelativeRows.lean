module
public import Proof.PortDiffPC
public import Proof.PortDiffPolynomial

@[expose] public section

/-!
# The rank comparison after membership has been checked

The only stored exclusions in this calculation concern membership in
the central-line subgroup and in its center. They carry the full guard.
One image is temporary. The two-row comparison uses two further
positions, even if some assignment bits coincide.
-/
noncomputable section
namespace PersistentTrace.Differences.Relative
set_option autoImplicit false
open Encoding MvPolynomial Fourier Tests Module
open scoped Classical
universe u

variable {G H A B U V K : Type} [Group G] [Group H] [AddCommGroup A] [AddCommGroup B]
    {c : G} {d : H} {g : Finset (G × H)}

/-- The second equivalence tests the centers of the two subgroups.
The explicit membership conjunct restricts the radical test to the subgroup. -/
def Matches (c : G) (d : H) (x : G) (y : H) : Prop :=
  (Encoding.J c x ↔ Encoding.J d y) ∧ ((Encoding.J c x ∧ Radical c x) ↔ (Encoding.J d y ∧ Radical d y))

theorem Matches.symm {x : G} {y : H} (h : Matches c d x y) : Matches d c y x :=
  ⟨h.1.symm,h.2.symm⟩

variable (P : Chart c A) (Q : Chart d B)

theorem member {x : P.group} {y : H} (h : Matches c d x.val y) : y ∈ Q.group :=
  (Q.mem _).mpr (h.1.mp ((P.mem _).mp x.property))

theorem same_zero (x : P.group) (y : Q.group) (h : Matches c d x.val y.val) :
    P.q x = 0 ↔ Q.q y = 0 := by
  rw [P.kernel,Q.kernel]
  exact ⟨fun hx => (h.2.mp ⟨(P.mem _).mp x.property,hx⟩).2,
    fun hy => (h.2.mpr ⟨(Q.mem _).mp y.property,hy⟩).2⟩

variable [Fintype U] [Fintype V] [Fintype H] [Field K] {F : Type u} [Field F]
    {D : ℕ} {bad : Finset (U × V) → Prop}
    (I : PCIndex G H F bad D) (σ : K →+* F)

/-- These assumptions are guarded assignment monomials, one per
membership mismatch. -/
def Prepared (I : PCIndex G H F bad D) (c : G) (d : H) (g : Finset (G × H)) : Prop :=
  ∀ x y, ¬ Matches c d x y → Derive bad D (I.guard (insert (x,y) g))

section Local
variable (saved : Prepared I c d g) (hg : g.card + 3 ≤ D)

include saved hg in
theorem initial (x : P.group) :
    I.proved σ g
      (pull P Q I.index (deltaZero K B) x -
        deltaZero K A (P.q x) • linear I.index (1:G) (fun _ => 1)) := by
  rw [← linear_smul]
  unfold PCIndex.proved PCIndex.guard
  change Derive bad D (_ * poly σ (linear I.index x.val (weight Q (deltaZero K B)) - _))
  rw [map_sub, poly_linear, poly_linear]
  apply pc_pair _ _ _ _ (I.row x.val) (I.row 1)
    ((Nat.add_le_add_right Finset.card_image_le 2).trans (by omega))
  intro y z hn
  by_cases h : Matches c d x.val y
  · have hy := member P Q (x := x) h
    have e := same_zero P Q x ⟨y,hy⟩ h
    exact False.elim (hn (by simp only [Function.comp_apply,weight_mem Q _ hy,mul_one,deltaZero,e]))
  rw [← Finset.image_insert,← Finset.image_insert]
  apply (saved _ _ h).weaken (Finset.image_mono _ (Finset.subset_insert _ _))
  apply Finset.card_image_le.trans
  exact (Finset.card_insert_le _ _).trans ((Nat.succ_le_succ (Finset.card_insert_le _ _)).trans
    (by omega))

include saved hg in
theorem move (h : P.group) (b : Q.group) (x : P.group) (f : B → K) :
    I.proved σ (insert (h.val,b.val) g)
      (pull P Q I.index f (x*h) - pull P Q I.index (translate (Q.q b) f) x) := by
  let t := insert (h.val,b.val) g
  have ht : t.card + 2 ≤ D := (Nat.add_le_add_right (Finset.card_insert_le _ _) 2).trans hg
  unfold PCIndex.proved PCIndex.guard
  change Derive bad D (_ * poly σ (linear I.index (x*h).val (weight Q f) -
    linear I.index x.val (weight Q (translate (Q.q b) f))))
  rw [map_sub,poly_linear,poly_linear]
  apply pc_pair _ _ _ _ (I.row (x*h).val) (I.row x.val)
    ((Nat.add_le_add_right Finset.card_image_le 2).trans ht)
  intro z y hn
  rw [← Finset.image_insert,← Finset.image_insert]
  let s := insert (x.val,y) (insert ((x*h).val,z) t)
  have hs : s.card ≤ D := (Finset.card_insert_le _ _).trans
    ((Nat.succ_le_succ (Finset.card_insert_le _ _)).trans ht)
  by_cases hy : Matches c d x.val y
  · by_cases he : y*b.val = z
    · subst z
      have hy' := member P Q (x := x) hy
      have hz := Q.group.mul_mem hy' b.property
      apply False.elim
      apply hn
      simp only [Function.comp_apply,weight_mem Q _ hy',weight_mem Q _ hz,translate_apply,← Q.additive]
      rfl
    apply I.tests
    have hbad : TableBad {(x.val,y),(h.val,b.val),((x*h).val,z)} :=
      ⟨(x.val,y),(h.val,b.val),((x*h).val,z),rfl,fun e => he (e.mp rfl)⟩
    have hsub : ({(x.val,y),(h.val,b.val),((x*h).val,z)} : Finset _) ⊆ s := by
      exact Finset.insert_subset (by simp [s]) (Finset.insert_subset (by simp [s,t])
        (Finset.singleton_subset_iff.mpr (by simp [s])))
    exact .weaken (.forbidden hbad ((Finset.card_le_card hsub).trans hs)) hsub hs
  apply (saved _ _ hy).weaken _ (Finset.card_image_le.trans hs)
  apply Finset.image_mono
  exact Finset.insert_subset (Finset.mem_insert_self _ _)
    (((Finset.subset_insert _ _).trans (Finset.subset_insert _ _)).trans (Finset.subset_insert _ _))

end Local

/-- The cost parameter of this engine is unused. The actual script
length follows from compression of ordinary degree-bounded PC. -/
def engine (saved : Prepared I c d g) (hg : g.card + 3 ≤ D) :
    Engine K P.group Q.group (LinearRow K (U × V)) Unit where
  cost _ _ t r := I.proved σ (guarded P Q g t) r
  size _ := 0
  removeCost _ := 0
  mono h _ := h
  zero _ _ := by
    unfold PCIndex.proved
    rw [map_zero,mul_zero]
    exact (I.row 1).zero
  add h k := by
    unfold PCIndex.proved at *
    rw [map_add,mul_add]
    exact h.add k
  scale a h := by
    unfold PCIndex.proved at *
    rw [poly_scale,mul_left_comm]
    exact h.scale _
  weaken h b hx := I.weaken σ (Nat.le_trans (Nat.le_succ _) hg) (h.val,b.val) _ hx
  remove h hr := by
    apply I.remove σ (show g.card + 2 ≤ D by omega) h.val
    intro y
    by_cases hy : y ∈ Q.group
    · exact hr ⟨y,hy⟩
    have he := saved h.val y (fun h' => hy (member P Q (x := h) h'))
    have hc := Finset.card_insert_le (h.val,y) g
    exact he.times_form id _ ((Nat.succ_le_succ ((assign_degree F _).trans
      Finset.card_image_le)).trans (by omega))
  batch _ _ _ _ _ h := ⟨(),Nat.zero_le _,h⟩

def inputs (saved : Prepared I c d g) (hg : g.card + 3 ≤ D) :
    Inputs (engine P Q I σ saved hg) P.q Q.q where
  P := pull P Q I.index
  ref := linear I.index 1 (fun _ => 1)
  localCost := 0
  initial _ := initial P Q I σ saved hg
  move _ := move P Q I σ saved hg

variable [Fintype G] [Fintype B] {p : ℕ} [Fact p.Prime]
    [Module (ZMod p) A] [Module (ZMod p) B]
    [FiniteDimensional (ZMod p) A] [FiniteDimensional (ZMod p) B]

include P Q in
theorem larger (σ : ZMod p →+* F) (saved : Prepared I c d g) (hg : g.card + 3 ≤ D) (hr : finrank (ZMod p) B < finrank (ZMod p) A) :
    Derive bad D (I.guard g) := by
  let T := inputs P Q I σ saved hg
  obtain ⟨_,_,h⟩ := T.collapse_by_degree P.additive P.onto hr () 1
  exact I.finish σ hg h

end PersistentTrace.Differences.Relative
