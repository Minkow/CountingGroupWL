module
public import Proof.PortDiffROEliminate
public import Proof.PortDiffNative

@[expose] public section

/-! Opposite table views on the original group or graph bits.
Restriction of a row is also used below inside a quotient guard. -/

noncomputable section
namespace PersistentTrace.Differences.Programs
set_option autoImplicit false
open Fourier Tests RO RO.System Port Port.Vertex
open scoped Classical

variable {G H X F : Type} [Field F] [Fintype X] [Group G] [Group H] [Fintype G] [Fintype H]
    {C : RO.System X F} {S : Pool X F} {D w : ℕ}

theorem restrict_row {A B : Type} [Fintype A] [Fintype B] {r : ℕ}
    (j : A → B) (hj : Function.Injective j) (i : B → X) (hi : Function.Injective i)
    (hw : 3 ≤ C.width) {M : Fn X F} (hm : Width C.order 1 M)
    (h : C.Cost S r ((∑ b, lit F (i b)) - 1))
    (he : ∀ b, b ∉ Set.range j → C.Derived S (M * lit F (i b))) :
    C.Cost S (r + Fintype.card X + 3) (M * ((∑ a, lit F (i (j a))) - 1)) := by
  let Y := Finset.univ.image j
  let Q := Finset.univ \ Y
  have hq (b : B) (hb : b ∈ Q) : C.Cost S 0 (M * lit F (i b)) := by
    apply Derived.cost
    apply he
    rintro ⟨a,rfl⟩
    exact (Finset.mem_sdiff.mp hb).2 (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have ps := Cost.sum Q (fun b => M * lit F (i b)) hq (fun t _ => by
    rw [← Finset.mul_sum]
    have hh := width_partial (F := F) C.order (t.image i)
    rw [partialSum,Finset.sum_image hi.injOn] at hh
    exact (hm.mul hh).mono (by omega))
  rw [← Finset.mul_sum] at ps
  have p := h.mul (hm.mono C.positive)
    ((((width_sum_index C.order hi).sub (width_one _)).mul hm).mono (by omega))
  have eq : ((∑ b, lit F (i b)) - 1) * M - M * (∑ b ∈ Q, lit F (i b)) =
      M * ((∑ a, lit F (i (j a))) - 1) := by
    unfold Q
    rw [Finset.sum_sdiff_eq_sub (Finset.subset_univ _)]
    unfold Y
    rw [Finset.sum_image hj.injOn]
    ring
  have out := p.sub ps (by
    rw [eq]
    exact (hm.mul ((width_sum_index _ (hi.comp hj)).sub (width_one _))).mono (by omega))
  rw [eq] at out
  have hb := (Finset.card_le_univ Q).trans (Fintype.card_le_of_injective i hi)
  exact out.mono (by omega)

private theorem norm_image {U V : Type} (f : U → V) (s : Finset U)
    (d₁ d₂ : DecidableEq V) :
    @Finset.image U V d₁ f s = @Finset.image U V d₂ f s := by
  rw [Subsingleton.elim d₁ d₂]

theorem table_views (F : Type) [Field F] (o : RO.Order (G × H)) (hw : 1 ≤ w)
    (hv : 3 ≤ w) (hd : 2 ≤ D) :
    ∃ S, S.card ≤ testsBudget G H D ∧
      Nonempty (Duplex G H (permutation F o w hw TableBad) S D) := by
  obtain ⟨S,hS,h⟩ := compile_tests F o hw hv TableBad D
  refine ⟨S,hS,⟨⟨⟨id,Function.injective_id,?_,?_,hd⟩,⟨Prod.swap,Prod.swap_injective,
    ?_,?_,hd⟩,fun _ _ => rfl⟩⟩⟩
  · exact fun a => (row_input hv a).mono (by omega)
  · intro s hs
    simpa using h _ hs
  · exact fun b => (column_input hv b).mono (by omega)
  · intro s hs
    have ht := h _ (hs.switch table_flip)
    unfold Tests.flip at ht
    rw [norm_image Prod.swap s _ (fun a b => Classical.propDecidable (a = b))] at ht
    exact ht

omit [Fintype G] in
theorem reversed_tests (V : View G H C S D) (s : Finset (H × G)) (hs : Exclude TableBad D s) :
    C.Derived S (mask F (s.image (V.index ∘ Prod.swap))) := by
  have ht := V.tests _ (hs.switch table_flip)
  rw [Tests.flip, Finset.image_image] at ht
  exact ht

section Graph
attribute [local instance high] Port.vertexDecEq

theorem port_column {o : RO.Order (Vertex G × Vertex H)} {hw : 1 ≤ w}
    {S : Pool (Vertex G × Vertex H) F} (hc : Fintype.card G = Fintype.card H)
    (hg : 2 < Fintype.card G) (hd : 8 ≤ D) (hv : 3 ≤ w)
    (h : ∀ s, Exclude (Forbidden G H) D s →
      (permutation F o w hw (Forbidden G H)).Derived S (mask F s)) (b : H) :
    (permutation F o w hw (Forbidden G H)).Cost S (Fintype.card (Vertex G × Vertex H) + 4)
      ((∑ a : G, lit F (elem a,elem b)) - 1) := by
  let C := permutation F o w hw (Forbidden G H)
  have he (z : Vertex G) (hz : z ∉ Set.range elem) : C.Derived S (1 * lit F (z,elem b)) := by
    have ht : Exclude (Forbidden G H) D {(z,elem b)} := by
      apply exclude_of_live (by rw [Finset.card_singleton]; omega)
      intro hl
      obtain ⟨a,ha⟩ := live_element hc.symm (hg.trans_eq hc) hd hl.reverseGraph
        (mem_flip.mpr (Finset.mem_singleton_self _))
      exact hz ⟨a,ha.symm⟩
    simpa only [one_mul,mask_single] using h _ ht
  have p := restrict_row (C := C) elem (fun _ _ he => elem.inj he)
    (fun z => (z,elem b)) (fun _ _ he => congrArg Prod.fst he) hv (width_one _)
    (column_input hv _) he
  rw [one_mul] at p
  exact p.mono (by omega)

theorem graph_views (F : Type) [Field F] (o : RO.Order (Vertex G × Vertex H)) (hw : 1 ≤ w)
    (hv : 3 ≤ w) (hc : Fintype.card G = Fintype.card H)
    (hg : 2 < Fintype.card G) (hd : 8 ≤ D) :
    ∃ S, S.card ≤ testsBudget (Vertex G) (Vertex H) D ∧
      Nonempty (Duplex G H (permutation F o w hw (Forbidden G H)) S D) := by
  obtain ⟨S,hS,h⟩ := compile_tests F o hw hv (Forbidden G H) D
  have hi : Function.Injective (elemPair (G := G) (H := H)) :=
    fun _ _ he => Prod.ext (elem.inj (congrArg Prod.fst he)) (elem.inj (congrArg Prod.snd he))
  let V : View G H (permutation F o w hw (Forbidden G H)) S D := {
    index := elemPair
    inj := hi
    row := port_row hc hg hd hv h
    tests := fun s hs => by
      have ht := h _ (Port.transfer hc hg hd hs)
      rw [norm_image elemPair s _ (fun a b => Classical.propDecidable (a = b))] at ht
      exact ht
    two := by omega }
  refine ⟨S,hS,⟨⟨V,⟨V.index ∘ Prod.swap, V.inj.comp Prod.swap_injective,
    port_column hc hg hd hv h, ?_,by omega⟩,fun _ _ => rfl⟩⟩⟩
  exact reversed_tests V

end Graph
end PersistentTrace.Differences.Programs
