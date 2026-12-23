module
public import Proof.PortPCView
public import Proof.PortTransfer

@[expose] public section

/-! Ordinary table and graph rows as concrete instances of the degree
bounded extension derivation. The graph version keeps the vertex variables
throughout, even when some elements of a multiplication triple coincide. -/

noncomputable section
namespace PersistentTrace
set_option autoImplicit false
open Fourier Tests Port Port.Vertex MvPolynomial
open scoped Classical

namespace Tests
variable {U V : Type} [Fintype U] [Fintype V] {D : ℕ} {bad : Finset (U × V) → Prop}

/-- Restore multiplicity when two positions give the same bit. -/
theorem Exclude.pc_pair (K : Type) [Field K] (x y : U × V) (h : Exclude bad D {x,y})
    (hd : 2 ≤ D) : Derive bad D ((X x : MvPolynomial (U × V) K) * X y) := by
  have hp := h.pc K
  by_cases hn : x = y
  · subst x
    rw [Finset.insert_eq_of_mem (Finset.mem_singleton_self _), assign_singleton] at hp
    exact hp.times_right _ (by rw [totalDegree_X]; exact hd)
  · rw [assign_insert K _ _ (by simp [hn]), assign_singleton] at hp
    exact hp

theorem Exclude.pc_three (K : Type) [Field K] (x y z : U × V) (h : Exclude bad D {x,y,z})
    (hd : 3 ≤ D) : Derive bad D ((X x : MvPolynomial (U × V) K) * X y * X z) := by
  by_cases hx : x ∈ ({y,z} : Finset _)
  · rw [Finset.insert_eq_of_mem hx] at h
    rw [mul_assoc]
    exact (h.pc_pair K y z (by omega)).times _ ((Nat.succ_le_succ (degree_XX y z)).trans hd)
  by_cases hy : y = z
  · subst z
    rw [Finset.insert_eq_of_mem (Finset.mem_singleton_self _)] at h
    exact (h.pc_pair K x y (by omega)).times_right _ ((Nat.succ_le_succ (degree_XX x y)).trans hd)
  have hp := h.pc K
  rw [assign_insert K _ _ hx, assign_insert K _ _ (by simp [hy]), assign_singleton,
    ← mul_assoc] at hp
  exact hp

end Tests

variable {A G H L : Type} [Mul A] [Group G] [Group H] [Fintype G] [Fintype H] {D : ℕ}
    (K : Type) [Field K]

theorem Tests.tableView (x : A → G) (hx : ∀ a c, x (a*c) = x a * x c) (hd : 3 ≤ D) :
    PCView K TableBad D x (id : H → H) where
  inj := Function.injective_id
  row a := .ax (.row _) ((degree_sum_sub_one _).trans (by omega))
  mismatch a c b d e hn := by
    rw [hx]
    exact .ax (.table_mismatch _ _ _ _ _ hn) ((degree_XXX _ _ _).trans hd)

namespace Port

local instance (priority := high) vertexEq : DecidableEq (Vertex G) :=
  Classical.typeDecidableEq _

theorem element_row (hc : Fintype.card G = Fintype.card H)
    (hg : 2 < Fintype.card G) (hd : 8 ≤ D) (a : G) :
    Derive (Forbidden G H) D
      ((∑ b : H, (X (elem a, elem b) : MvPolynomial (Vertex G × Vertex H) K)) - 1) := by
  apply Derive.restrict_row (elem a) elem (fun _ _ h => Vertex.elem.inj h)
  · exact .ax (.row _) ((degree_sum_sub_one _).trans (by omega))
  · intro v hv
    have he : Exclude (Forbidden G H) D {(elem a,v)} := by
      apply exclude_of_live (by rw [Finset.card_singleton]; omega)
      intro hs
      obtain ⟨b, hb⟩ := live_element hc hg hd hs (Finset.mem_singleton_self _)
      exact hv ⟨b,hb.symm⟩
    simpa using he.pc K

theorem element_column (hc : Fintype.card G = Fintype.card H)
    (hg : 2 < Fintype.card G) (hd : 8 ≤ D) (b : H) :
    Derive (Forbidden G H) D
      ((∑ a : G, (X (elem a, elem b) : MvPolynomial (Vertex G × Vertex H) K)) - 1) := by
  let s := Finset.univ.image (elem : G → Vertex G)
  have hrow : Derive (Forbidden G H) D
      ((∑ v : Vertex G, (X (v, elem b) : MvPolynomial (Vertex G × Vertex H) K)) - 1) :=
    .ax (.column _) ((degree_sum_sub_one _).trans (by omega))
  have hh : ∀ v ∈ Finset.univ \ s,
      Derive (Forbidden G H) D (X (v, elem b) : MvPolynomial (Vertex G × Vertex H) K) := by
    intro v hv
    have he : Exclude (Forbidden G H) D {(v,elem b)} := by
      apply exclude_of_live (by rw [Finset.card_singleton]; omega)
      intro hs
      obtain ⟨a, rfl⟩ := live_element hc.symm (hg.trans_eq hc) hd hs.reverseGraph
        (mem_flip.mpr (Finset.mem_singleton_self _))
      exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩)
    simpa using he.pc K
  have hsub := Derive.sum _ hrow.zero hh
  rw [Finset.sum_sdiff_eq_sub (Finset.subset_univ s)] at hsub
  unfold s at hsub
  rw [Finset.sum_image (show Set.InjOn (elem : G → Vertex G) _ from
    fun _ _ _ _ h => Vertex.elem.inj h)] at hsub
  convert hrow.sub hsub using 1
  ring

theorem graphView (hc : Fintype.card G = Fintype.card H)
    (hg : 2 < Fintype.card G) (hd : 8 ≤ D)
    (x : A → G) (hx : ∀ a c, x (a*c) = x a * x c) :
    PCView K (Forbidden G H) D (fun a => elem (x a)) (elem : H → Vertex H) where
  inj := fun _ _ h => Vertex.elem.inj h
  row a := element_row K hc hg hd (x a)
  mismatch a c b d e hn := by
    let t : Finset (G × H) := {(x a,b), (x c,d), (x (a*c),e)}
    have hb : TableBad t :=
      ⟨(x a,b), (x c,d), (x (a*c),e), rfl, fun he => hn (he.mp (hx a c).symm)⟩
    have ht : t.card ≤ 3 := (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
    have he := transfer hc hg hd (.forbidden hb (ht.trans (by omega)))
    unfold t at he
    rw [Finset.image_insert, Finset.image_insert, Finset.image_singleton] at he
    exact Exclude.pc_three K _ _ _ he (by omega)

end Port

attribute [local instance high] Port.vertexDecEq

namespace Tests
variable [Fintype A] [AddCommGroup L] [Module K L]
  {ok : A → H → Prop} {π : H → L} {g : Finset (G × H)}

/-- The guard can be empty. Allowed targets are restricted by bounded
tests on the *original* group variables. -/
theorem table_eliminate (x : A → G) (hx : ∀ a c, x (a*c) = x a * x c)
    (hd : g.card + 3 ≤ D)
    (hex : ∀ a b, ¬ ok a b → Exclude TableBad D (insert (x a,b) g))
    (hπ : Admissible ok π) (a : A)
    (hn : ∀ b, ok a b → ¬ ∃ t, Extension.Solution K ok π t ∧ t a = π b) :
    Derive TableBad D (assignPoly K g) :=
  (tableView K x hx (H := H) (D := D) (by omega)).exclude_guard hd
    (fun i j h => (hex i j h).pc_insert K (by omega)) hπ a hn

theorem graph_eliminate (hc : Fintype.card G = Fintype.card H)
    (hg : 2 < Fintype.card G)
    (x : A → G) (hx : ∀ a c, x (a*c) = x a * x c)
    (hd : g.card + 3 ≤ D)
    (hex : ∀ a b, ¬ ok a b → Exclude TableBad D (insert (x a,b) g))
    (hπ : Admissible ok π) (a : A)
    (hn : ∀ b, ok a b → ¬ ∃ t, Extension.Solution K ok π t ∧ t a = π b) :
    Derive (Forbidden G H) (max D 8) (assignPoly K (g.image elemPair)) := by
  have hb : (g.image elemPair).card + 3 ≤ max D 8 :=
    ((Nat.add_le_add_right Finset.card_image_le _).trans hd).trans (le_max_left _ _)
  apply (graphView K hc hg (le_max_right D 8) x hx).exclude_guard hb _ hπ a hn
  intro i j h
  have hw := transfer_max hc hg (hex i j h)
  rw [Finset.image_insert] at hw
  exact hw.pc_insert K (by omega)

end Tests
end PersistentTrace
