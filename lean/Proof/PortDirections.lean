module
public import Proof.PortWords
public import Proof.GroupIntrinsic

@[expose] public section

/-! Bounded membership tests for a central line and its associated
direction. These lemmas use only multiplication-table tests on the three
fixed words: powers, commutators, and centralizers. -/

noncomputable section
namespace PersistentTrace.Tests
set_option autoImplicit false
open Fourier Encoding
open scoped Classical commutatorElement

section Membership
variable {K I X D Y : Type} [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup D] [Module K D] [AddCommGroup Y] [Module K Y]
    {F : Frame K I X} {l l' : Label K X D}

/-- All the direction checks used to restrict assignment partners. -/
def FrameOK (a : F.G Y l) (b : F.G Y l') : Prop :=
  (∀ i, a.x.1 ∈ (F.U i).dualAnnihilator ↔ b.x.1 ∈ (F.U i).dualAnnihilator) ∧
  (a.x.1 ∈ l.dir.dualAnnihilator ↔ b.x.1 ∈ l'.dir.dualAnnihilator)

end Membership

namespace Live
variable {A B : Type} [Group A] [Group B] {D : ℕ} {s : Finset (A × B)}
    {a c : A} {b d : B}

private theorem J_fwd (hs : Live TableBad D s) (hd : 5 ≤ D)
    (hc : (c,d) ∈ s) (ha : (a,b) ∈ s) (h : Encoding.J c a) : Encoding.J d b := by
  intro y
  have h₀ := hs.restrict (Finset.insert_subset hc (Finset.singleton_subset_iff.mpr ha))
  obtain ⟨x,hx⟩ := h₀.extend_column ((Nat.succ_le_succ Finset.card_le_two).trans (by omega)) y
  obtain ⟨n,hn⟩ := h x
  exact ⟨n, (hx.comm_power (a := a) (b := b) (u := c) (v := d) hd (by simp)
    (Finset.mem_insert_self _ _) (by simp) n).mp hn⟩

theorem J_test (hs : Live TableBad D s) (hd : 5 ≤ D)
    (hc : (c,d) ∈ s) (ha : (a,b) ∈ s) : Encoding.J c a ↔ Encoding.J d b :=
  ⟨hs.J_fwd hd hc ha, hs.reverseTable.J_fwd hd (mem_flip.mpr hc) (mem_flip.mpr ha)⟩

theorem comm_one (hs : Live TableBad D s) (hd : 3 ≤ D)
    (ha : (a,b) ∈ s) (hc : (c,d) ∈ s) : ⁅a,c⁆ = 1 ↔ ⁅b,d⁆ = 1 := by
  rw [commutatorElement_eq_one_iff_mul_comm, commutatorElement_eq_one_iff_mul_comm]
  exact hs.commute hd ha hc

private theorem direction_fwd (hs : Live TableBad D s) (hd : 5 ≤ D)
    (hc : (c,d) ∈ s) (ha : (a,b) ∈ s) (h : direction c a) : direction d b := by
  obtain ⟨u,hu,hcomm⟩ := h
  have h₀ := hs.restrict (Finset.insert_subset hc (Finset.singleton_subset_iff.mpr ha))
  obtain ⟨v,hv⟩ := h₀.extend_row ((Nat.succ_le_succ Finset.card_le_two).trans (by omega)) u
  refine ⟨v, (hv.J_test (c := c) (d := d) hd (by simp) (Finset.mem_insert_self _ _)).mp hu, ?_⟩
  intro y hy
  have ht := hv.keep_mul (a := a) (b := b)
    ((Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two))).trans
      (by omega)) (by simp) (Finset.mem_insert_self _ _)
  have h₁ := ht.restrict (Finset.insert_subset (show (c,d) ∈ _ from
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
    (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)))
  obtain ⟨x,hx⟩ := h₁.extend_column ((Nat.succ_le_succ Finset.card_le_two).trans (by omega)) y
  have hj := (hx.J_test (c := c) (d := d) hd (by simp) (Finset.mem_insert_self _ _)).mpr hy
  exact (hx.comm_one (a := a*u) (b := b*v) (by omega) (by simp)
    (Finset.mem_insert_self _ _)).mp (hcomm _ hj)

theorem direction_test (hs : Live TableBad D s) (hd : 5 ≤ D)
    (hc : (c,d) ∈ s) (ha : (a,b) ∈ s) : direction c a ↔ direction d b :=
  ⟨hs.direction_fwd hd hc ha,
   hs.reverseTable.direction_fwd hd (mem_flip.mpr hc) (mem_flip.mpr ha)⟩

end Live
end PersistentTrace.Tests
