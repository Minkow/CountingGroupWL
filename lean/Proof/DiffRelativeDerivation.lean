module
public import Proof.DiffRelativeRows
public import Proof.NativeInput
public import Proof.PortPCCompress

@[expose] public section

/-!
# Relative PC scripts over the literal table inputs

The extra premises are precisely the previously derived guarded
membership exclusions. Both orientations read the same variables.
-/
noncomputable section
namespace PersistentTrace.Differences.Relative
set_option autoImplicit false
open MvPolynomial Fourier Tests Module Native
open scoped Classical
universe u

variable {G H A B : Type} [Group G] [Group H] {F : Type u} [Field F]
    {c : G} {d : H} {g : Finset (G × H)} {D : ℕ}

/-- The repeated occurrence of a bit already in the guard is removed. -/
def Stored (c : G) (d : H) (g : Finset (G × H)) (s : Finset (G × H)) : Prop :=
  ∃ a b, ¬ Matches c d a b ∧ s = insert (a,b) g

def AllowedLeaf (c : G) (d : H) (g : Finset (G × H)) (s : Finset (G × H)) : Prop :=
  TableBad s ∨ Stored c d g s

def Previous (c : G) (d : H) (g : Finset (G × H)) (P : MvPolynomial (G × H) F) : Prop :=
  ∃ s, Stored c d g s ∧ P = assignPoly F s

def extra (c : G) (d : H) (g : Finset (G × H)) (P : MvPolynomial (G × H) F) : Prop :=
  triple P ∨ Previous c d g P

variable [Fintype G] [Fintype H]

theorem exact_leaves :
    Exact (extra (F := F) c d g) (AllowedLeaf c d g) (g.card + 3) where
  sub := by
    rintro P (⟨x,y,z,h,rfl⟩ | ⟨s,hs,rfl⟩)
    · rw [X,X,X,monomial_mul_monomial,monomial_mul_monomial,one_mul,one_mul]
      apply PermAxiom.forbidden
      left
      refine ⟨x,y,z,?_,h⟩
      rw [Finsupp.support_add_eq_union,Finsupp.support_add_eq_union,Finset.union_assoc]
      ext i
      simp [or_left_comm]
    · rw [assign_monomial]
      exact .forbidden _ (.inr (by simpa using hs))
  rep := by
    rintro s (ht|hs)
    · obtain ⟨m,hm,hd,hx⟩ := (tables_exact (F := F)).rep _ ht
      exact ⟨m,hm,hd.trans (by omega),.inl hx⟩
    · refine ⟨exponent s,exponent_support s,?_,.inr ⟨s,hs,(assign_monomial F s).symm⟩⟩
      rw [← mono_degree F,← assign_monomial]
      obtain ⟨a,b,_,rfl⟩ := hs
      exact (assign_degree F _).trans ((Finset.card_insert_le _ _).trans (by omega))

omit [Fintype G] [Fintype H] in
theorem promote {s : Finset (G × H)} (h : Exclude TableBad D s) :
    Exclude (AllowedLeaf c d g) D s := by
  have h' := (h.switch table_flip).switch (bad' := AllowedLeaf c d g)
    (fun t ht => .inl (table_flip t ht))
  simpa only [Tests.flip_flip] using h'

def forward (F : Type u) [Field F] (c : G) (d : H) (g : Finset (G × H)) (hd : 1 ≤ D) :
    PCIndex G H F (AllowedLeaf c d g) D where
  index := id
  row a := .ax (.row a) ((degree_sum_sub_one _).trans hd)
  tests _ ht := by simpa only [Finset.image_id] using (promote (c := c) (d := d) (g := g) ht).pc F

def backward (F : Type u) [Field F] (c : G) (d : H) (g : Finset (G × H)) (hd : 1 ≤ D) :
    PCIndex H G F (AllowedLeaf c d g) D where
  index := Prod.swap
  row a := .ax (.column a) ((degree_sum_sub_one _).trans hd)
  tests _ ht := (promote (ht.switch table_flip)).pc F

theorem stored_derivation (F : Type u) [Field F] {a : G} {b : H}
    (hm : ¬ Matches c d a b) (hd : g.card + 1 ≤ D) :
    Derive (AllowedLeaf c d g) D (assignPoly F (insert (a,b) g)) :=
  (Exclude.forbidden (bad := AllowedLeaf c d g) (.inr ⟨a,b,hm,rfl⟩)
    ((Finset.card_insert_le _ _).trans hd)).pc F

theorem prepared_forward (F : Type u) [Field F] (hd : 1 ≤ D) (hg : g.card + 1 ≤ D) :
    Prepared (forward F c d g hd) c d g := by
  intro a b hn
  simpa only [PCIndex.guard, forward, Finset.image_id] using stored_derivation F hn hg

theorem prepared_backward (F : Type u) [Field F] (hd : 1 ≤ D) (hg : g.card + 1 ≤ D) :
    Prepared (backward F c d g hd) d c (Tests.flip g) := by
  intro b a hn
  change Derive (AllowedLeaf c d g) D
    (assignPoly F (Tests.flip (insert (b,a) (Tests.flip g))))
  rw [Tests.flip_insert,Tests.flip_flip]
  exact stored_derivation F (fun h => hn h.symm) hg

section CompareRanks
variable {p : ℕ} [Fact p.Prime] [AddCommGroup A] [AddCommGroup B]
    [Module (ZMod p) A] [Module (ZMod p) B]
    [FiniteDimensional (ZMod p) A] [FiniteDimensional (ZMod p) B] [Fintype A] [Fintype B]

theorem comparison (F : Type u) [Field F] [CharP F p] (P : Chart c A) (Q : Chart d B)
    (g : Finset (G × H)) (hr : finrank (ZMod p) A ≠ finrank (ZMod p) B) :
    PC (Input (extra c d g)) (Degree (g.card + 3)) (assignPoly F g) := by
  apply (exact_leaves.pc le_rfl).mpr
  let σ := ZMod.castHom (dvd_refl p) F
  have hd : 1 ≤ g.card + 3 := by omega
  have hg : g.card + 1 ≤ g.card + 3 := by omega
  rcases lt_or_gt_of_ne hr with hr|hr
  · have h := larger Q P (backward F c d g hd) σ (prepared_backward F hd hg)
      (by rw [Tests.flip_card]) hr
    change Derive _ _ (assignPoly F (Tests.flip (Tests.flip g))) at h
    rwa [Tests.flip_flip] at h
  · have h := larger P Q (forward F c d g hd) σ (prepared_forward F hd hg) le_rfl hr
    change Derive _ _ (assignPoly F (g.image id)) at h
    rwa [Finset.image_id] at h

/-- In particular, a singleton guard requires degree four in this script. -/
theorem relative_script (F : Type u) [Field F] [CharP F p] (P : Chart c A) (Q : Chart d B)
    (g : Finset (G × H)) (hr : finrank (ZMod p) A ≠ finrank (ZMod p) B) :
    ∃ t, PC.Script (Input (extra c d g)) (g.card + 3) (assignPoly F g :: t) ∧
      (assignPoly F g :: t).length ≤ PC.budget (Fintype.card (G × H)) (g.card + 3) :=
  PC.compress (comparison F P Q g hr)

end CompareRanks
end PersistentTrace.Differences.Relative
