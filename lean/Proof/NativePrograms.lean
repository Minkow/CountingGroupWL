module
public import Proof.RowPrograms

@[expose] public section

/-! From the original table or graph axioms to a view for the residue
calculus. No precoloring and no derived equation is assumed as an input. -/
noncomputable section
namespace PersistentTrace.RO
set_option autoImplicit false
open scoped Classical
open PersistentTrace.RO.System Fourier Tests Port Port.Vertex
variable {F G H : Type} [Field F] [Group G] [Group H] [Fintype G] [Fintype H]
variable {w D : ℕ}

theorem table_view (F : Type) [Field F] (o : Order (G × H))
    (hw : 1 ≤ w) (hw' : 3 ≤ w) (hd : 2 ≤ D) :
    ∃ S : Pool (G × H) F, S.card ≤ testsBudget G H D ∧
      Nonempty (View G H (permutation F o w hw TableBad) S D) := by
  obtain ⟨S,hS,h⟩ := compile_tests F o hw hw' TableBad D
  refine ⟨S,hS,⟨⟨id,Function.injective_id,?_,?_,hd⟩⟩⟩
  · intro a
    exact (row_input hw' a).mono (by omega)
  · intro t ht
    simpa using h _ ht

section
attribute [local instance high] Port.vertexDecEq
local instance hasVertex {U : Type} [Group U] : Nonempty (Vertex U) := ⟨elem 1⟩

variable {o : Order (Vertex G × Vertex H)} {hw : 1 ≤ w} {S : Pool (Vertex G × Vertex H) F}

theorem port_row (hc : Fintype.card G = Fintype.card H) (hg : 2 < Fintype.card G)
    (hd : 8 ≤ D) (hw' : 3 ≤ w)
    (ht : ∀ t, Exclude (Forbidden G H) D t →
      (permutation F o w hw (Forbidden G H)).Derived S (mask F t)) (a : G) :
    (permutation F o w hw (Forbidden G H)).Cost S
      (Fintype.card (Vertex G × Vertex H) + 4)
      ((∑ b : H, lit F (elem a,elem b)) - 1) := by
  let C := permutation F o w hw (Forbidden G H)
  let U := Finset.univ.image (elem : H → Vertex H)
  let Q := Finset.univ \ U
  let e := fun z : Vertex H => (elem a,z)
  have hi : Function.Injective e := fun _ _ h => congrArg Prod.snd h
  have hq (z : Vertex H) (hz : z ∈ Q) : C.Cost S 0 (lit F (e z)) := by
    have he : Exclude (Forbidden G H) D {(elem a,z)} := by
      apply exclude_of_live (by simp; omega)
      intro hl
      obtain ⟨b, rfl⟩ := live_element hc hg hd hl (Finset.mem_singleton_self _)
      exact (Finset.mem_sdiff.mp hz).2 (Finset.mem_image_of_mem _ (Finset.mem_univ b))
    simpa only [mask_single, e] using (ht _ he).cost
  have hsum := Cost.sum Q (fun z => lit F (e z)) hq (fun t _ => by
    have hh := width_partial (F := F) o (t.image e)
    rw [partialSum, Finset.sum_image hi.injOn] at hh
    exact hh.mono (by change 2 ≤ w; omega))
  have hr : C.Cost S 1 ((∑ z, lit F (e z)) - 1) := row_input hw' (elem a)
  have heq : ((∑ z, lit F (e z)) - 1) - ∑ z ∈ Q, lit F (e z) =
      (∑ b : H, lit F (elem a,elem b)) - 1 := by
    unfold Q
    rw [Finset.sum_sdiff_eq_sub (Finset.subset_univ _)]
    unfold U
    rw [Finset.sum_image (show Function.Injective (elem : H → Vertex H)
      from fun _ _ h => Vertex.elem.inj h).injOn]
    unfold e
    abel
  have hb : Function.Injective (fun b : H => (elem a, elem b)) :=
    fun _ _ h => Vertex.elem.inj (congrArg Prod.snd h)
  have ps := hr.sub hsum (by
    rw [heq]
    exact ((width_sum_index o hb).sub (width_one o)).mono hw')
  rw [heq] at ps
  have hq' := Finset.card_le_univ Q
  have hG := Fintype.card_pos (α := Vertex G)
  have hle : Fintype.card (Vertex H) ≤ Fintype.card (Vertex G × Vertex H) := by
    rw [Fintype.card_prod]
    exact Nat.le_mul_of_pos_left _ hG
  exact ps.mono (by omega)

private theorem same_image {U V : Type} (f : U → V) (s : Finset U)
    (d₁ d₂ : DecidableEq V) :
    @Finset.image U V d₁ f s = @Finset.image U V d₂ f s := by
  rw [Subsingleton.elim d₁ d₂]

theorem graph_view (F : Type) [Field F] (o : Order (Vertex G × Vertex H))
    (hw : 1 ≤ w) (hw' : 3 ≤ w)
    (hc : Fintype.card G = Fintype.card H) (hg : 2 < Fintype.card G) (hd : 8 ≤ D) :
    ∃ S : Pool (Vertex G × Vertex H) F,
      S.card ≤ testsBudget (Vertex G) (Vertex H) D ∧
      Nonempty (View G H (permutation F o w hw (Forbidden G H)) S D) := by
  obtain ⟨S,hS,h⟩ := compile_tests F o hw hw' (Forbidden G H) D
  have hi : Function.Injective (elemPair (G := G) (H := H)) :=
    fun _ _ he => Prod.ext (Vertex.elem.inj (congrArg Prod.fst he))
      (Vertex.elem.inj (congrArg Prod.snd he))
  refine ⟨S,hS,⟨⟨elemPair, hi, port_row hc hg hd hw' h, ?_, by omega⟩⟩⟩
  intro s he
  have hh := h _ (transfer hc hg hd he)
  rw [same_image elemPair s _ (fun a b => Classical.propDecidable (a = b))] at hh
  exact hh

end
end PersistentTrace.RO
