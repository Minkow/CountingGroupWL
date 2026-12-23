module
public import Proof.PortGuarded
public import Proof.PortWords
public import Proof.GroupGuard

@[expose] public section

/-! Certification of the order-three guard and its selected subgroup by
ordinary table word tests. The subgroup charts supplied by the group
construction are used only through their image descriptions. -/

noncomputable section
namespace PersistentTrace.Tests
set_option autoImplicit false
open Fourier Encoding.Synch
open scoped Classical
variable {A B G H : Type} [Group A] [Group B] [Group G] [Group H]
    {D p r : ℕ} {y a : G} {z b : H}

namespace Live
variable {s : Finset (G × H)}

private theorem keep_guard_word (hs : Live TableBad D s) (hd : s.card + 3 ≤ D)
    (hy : (y,z) ∈ s) (ha : (a,b) ∈ s) (r : ℕ) :
    Live TableBad D (insert (y*a*y⁻¹*(a^r)⁻¹,z*b*z⁻¹*(b^r)⁻¹) s) := by
  have hm := hs.keep_mul (by omega) hy ha
  have hv := hm.keep_div ((Nat.succ_le_succ (Finset.card_insert_le _ _)).trans (by omega))
    (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hy)
  have h := hv.restrict (Finset.insert_subset_insert _ (Finset.subset_insert _ _))
  have hp := h.keep_pow ((Nat.add_le_add_right (Finset.card_insert_le _ _) 2).trans hd)
    (Finset.mem_insert_of_mem ha) r
  have ht := hp.keep_div ((Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
    (Nat.succ_le_succ (Finset.card_insert_le _ _)))).trans hd)
    (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) (Finset.mem_insert_self _ _)
  exact ht.restrict (Finset.insert_subset_insert _ ((Finset.subset_insert _ _).trans
    (Finset.subset_insert _ _)))

private theorem guard_fwd (hs : Live TableBad D s) (hd : 5 ≤ D)
    (hy : (y,z) ∈ s) (ha : (a,b) ∈ s) (h : Guard p r y a) : Guard p r z b := by
  refine ⟨(hs.power_one (by omega) ha p).mp h.1, ?_⟩
  intro w hw
  have h₀ := hs.restrict (Finset.insert_subset hy (Finset.singleton_subset_iff.mpr ha))
  have h₁ := h₀.keep_guard_word ((Nat.add_le_add_right Finset.card_le_two 3).trans hd)
    (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) r
  have h₂ := h₁.restrict (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))
  obtain ⟨v,hv⟩ := h₂.extend_column (by rw [Finset.card_singleton]; omega) w
  have hp := (hv.power_one (by omega) (Finset.mem_insert_self _ _) p).mpr hw
  exact (hv.commute (by omega) (Finset.mem_insert_self _ _)
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).mp (h.2 v hp)

theorem guard_test (hs : Live TableBad D s) (hd : 5 ≤ D) (hy : (y,z) ∈ s)
    (ha : (a,b) ∈ s) (p r : ℕ) : Guard p r y a ↔ Guard p r z b :=
  ⟨hs.guard_fwd hd hy ha,
    hs.reverseTable.guard_fwd hd (mem_flip.mpr hy) (mem_flip.mpr ha)⟩

theorem order_three (hs : Live TableBad D s) (hd : 3 ≤ D) (hy : (y,z) ∈ s)
    (h₃ : y^3 = 1) (hne : y ≠ 1) : z^3 = 1 ∧ z ≠ 1 :=
  ⟨(hs.power_one hd hy 3).mp h₃, fun he => hne ((hs.one_iff hy).mpr he)⟩

end Live

theorem guarded_charts (c : Chart p r y A) (d : Chart p r z B) (hd : 5 ≤ D) :
    Guarded c.emb d.emb D {(y,z)} where
  src := c.inj
  tgt := d.inj
  forward a b hb := by
    apply exclude_of_live (Finset.card_le_two.trans (by omega))
    intro hs
    have h := hs.guard_test hd (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      (Finset.mem_insert_self _ _) p r
    exact hb ((d.range b).mp (h.mp ((c.range _).mpr ⟨a,rfl⟩)))
  backward b a ha := by
    apply exclude_of_live (Finset.card_le_two.trans (by omega))
    intro hs
    have h := hs.guard_test hd (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      (Finset.mem_insert_self _ _) p r
    exact ha ((c.range a).mp (h.mpr ((d.range _).mpr ⟨b,rfl⟩)))

end PersistentTrace.Tests
