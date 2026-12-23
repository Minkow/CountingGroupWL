module
public import Proof.PortDiffPCForms

@[expose] public section

/-! A table view on the original polynomial variables. Its reverse
orientation uses the column axioms and the symmetric form of the tests.
This permits either rank to be larger with no change of indeterminates. -/

noncomputable section
namespace PersistentTrace.Differences
set_option autoImplicit false
open MvPolynomial Fourier Tests Module
open scoped Classical
universe u

variable {K G H U V A B : Type} {F : Type u} [Field K] [Field F]
    [Fintype U] [Fintype V] [Group G] [Group H] [Fintype H]
    {D : ℕ} {bad : Finset (U × V) → Prop}

structure PCIndex (G H : Type) [Group G] [Group H] [Fintype H]
    (F : Type u) [Field F] (bad : Finset (U × V) → Prop) (D : ℕ) where
  index : G × H → U × V
  row : ∀ a : G, Derive bad D ((∑ b, (X (index (a,b)) : MvPolynomial (U × V) F)) - 1)
  tests : ∀ t, Exclude TableBad D t → Derive bad D (assignPoly F (t.image index))

namespace PCIndex
variable (I : PCIndex G H F bad D) (σ : K →+* F)

def forward (G H : Type) [Group G] [Group H] [Fintype G] [Fintype H]
    (F : Type u) [Field F] (hd : 1 ≤ D) : PCIndex G H F (U := G) (V := H) TableBad D where
  index := id
  row a := .ax (.row a) ((degree_sum_sub_one _).trans hd)
  tests _t ht := by simpa using ht.pc F

def backward (G H : Type) [Group G] [Group H] [Fintype G] [Fintype H]
    (F : Type u) [Field F] (hd : 1 ≤ D) : PCIndex H G F (U := G) (V := H) TableBad D where
  index := Prod.swap
  row a := .ax (.column a) ((degree_sum_sub_one _).trans hd)
  tests _t ht := (ht.switch table_flip).pc F

variable {g : Finset (G × H)}

def guard (g : Finset (G × H)) := assignPoly F (g.image I.index)

def proved (g : Finset (G × H)) (r : LinearRow K (U × V)) : Prop :=
  Derive bad D (I.guard g * poly σ r)

theorem proved_of_exclusion (h : Exclude TableBad D g) (hd : g.card + 1 ≤ D)
    (r : LinearRow K (U × V)) : I.proved σ g r :=
  (I.tests g h).times_form id _ ((Nat.succ_le_succ
    ((assign_degree F _).trans Finset.card_image_le)).trans hd)

theorem pair (hd : g.card + 2 ≤ D) (a a' : G) (w w' : H → K)
    (he : ∀ r : Finset (G × H), Live TableBad D r → g ⊆ r →
      ∀ b b', (a,b) ∈ r → (a',b') ∈ r → w b = w' b') :
    I.proved σ g (linear I.index a w - linear I.index a' w') := by
  unfold proved guard
  rw [map_sub, poly_linear, poly_linear]
  apply pc_pair _ _ _ _ (I.row a) (I.row a') ((Nat.add_le_add_right Finset.card_image_le 2).trans hd)
  intro b b' hn
  rw [← Finset.image_insert, ← Finset.image_insert]
  apply I.tests
  apply exclude_of_live
    ((Finset.card_insert_le _ _).trans ((Nat.succ_le_succ (Finset.card_insert_le _ _)).trans hd))
  intro hl
  exact hn (congrArg σ (he _ hl ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _))
    b b' (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) (Finset.mem_insert_self _ _)))

theorem weaken (hd : g.card + 2 ≤ D) (z : G × H) (r : LinearRow K (U × V)) (hr : I.proved σ g r) :
    I.proved σ (insert z g) r := by
  unfold proved guard at *
  rw [Finset.image_insert]
  by_cases hz : I.index z ∈ g.image I.index
  · rwa [Finset.insert_eq_of_mem hz]
  rw [assign_insert F _ _ hz, mul_assoc]
  exact hr.times _ ((Nat.succ_le_succ ((totalDegree_mul _ _).trans
    (Nat.add_le_add ((assign_degree _ _).trans Finset.card_image_le)
      (poly_degree _ _)))).trans hd)

theorem remove (hd : g.card + 2 ≤ D) (a : G) (r : LinearRow K (U × V))
    (hr : ∀ b, I.proved σ (insert (a,b) g) r) : I.proved σ g r := by
  let q := fun b => I.index (a,b)
  let t := g.image I.index
  have ht : t.card + 2 ≤ D := (Nat.add_le_add_right Finset.card_image_le 2).trans hd
  by_cases hn : ∃ b, q b ∈ t
  · obtain ⟨b,hb⟩ := hn
    have h := hr b
    unfold proved guard at h
    rw [Finset.image_insert, Finset.insert_eq_of_mem hb] at h
    exact h
  have h₁ : ∀ b, Derive bad D (assignPoly F t * poly σ r * X (q b)) := by
    intro b
    have h := hr b
    unfold proved guard at h
    rw [Finset.image_insert, assign_insert _ _ _ (fun hb => hn ⟨b,hb⟩), mul_assoc, mul_comm] at h
    exact h
  have h₂ := Derive.sum _ (I.row a).zero (fun b (_ : b ∈ Finset.univ) => h₁ b)
  rw [← Finset.mul_sum] at h₂
  have h₃ := complete_row q (I.row a) ht id (fun i => σ (r (Pi.single i (1 : K))))
  change Derive bad D (assignPoly F t * poly σ r * (∑ b, X (q b)) - assignPoly F t * poly σ r) at h₃
  unfold proved guard
  simpa using h₂.sub h₃

end PCIndex
end PersistentTrace.Differences
