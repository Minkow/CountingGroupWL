module
public import Proof.PortGram

@[expose] public section

/-! Native direction certification. The private tests work even with
an extra elementary abelian central factor. The private span is recovered
one product at a time, without keeping all summands simultaneously. -/

noncomputable section
namespace PersistentTrace.Tests
set_option autoImplicit false
open Fourier Encoding
open scoped Classical commutatorElement

variable {K I X D Y : Type} [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup D] [Module K D] [AddCommGroup Y] [Module K Y]
    {F : Frame K I X} {l l' : Label K X D} [DecidableEq I] [NeZero (2 : K)]
    {w : ℕ} {s : Finset (F.G Y l × F.G Y l')} {a : F.G Y l} {b : F.G Y l'}

namespace Live

theorem private_direction (hK : Form.NaturalScalars K) (hd : 5 ≤ w)
    (htag : ∀ i, 1 + 2 * F.tag i ≤ w) (hs : Live TableBad w s)
    (ha : (a,b) ∈ s) (i : I) :
    a.x.1 ∈ (F.U i).dualAnnihilator ↔ b.x.1 ∈ (F.U i).dualAnnihilator := by
  have h := hs.restrict (Finset.singleton_subset_iff.mpr ha)
  obtain ⟨z,hz⟩ := h.extend_row (by rw [Finset.card_singleton]; omega) (axisPoint F Y l i 1)
  obtain ⟨t,ht,rfl⟩ := hz.private_axis hK hd htag one_ne_zero (Finset.mem_insert_self _ _)
  have he := hz.direction_test hd (Finset.mem_insert_self _ _)
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  rw [Frame.direction_iff hK rfl (i := i) one_ne_zero rfl,
    Frame.direction_iff hK rfl (i := i) ht rfl] at he
  exact he

variable [Fintype I]

theorem private_span (hK : Form.NaturalScalars K) (hd : 5 ≤ w)
    (htag : ∀ i, 1 + 2 * F.tag i ≤ w) (hs : Live TableBad w s)
    {c : I → K} (hc : ((F.form Y l).central (c,0,0),b) ∈ s) :
    ∃ d : I → K, b = (F.form Y l').central (d,0,0) := by
  let P := fun u : F.G Y l =>
    ∀ (t : Finset (F.G Y l × F.G Y l')) (v : F.G Y l'), Live TableBad w t → (u,v) ∈ t →
      ∃ d : I → K, v = (F.form Y l').central (d,0,0)
  have h1 : P 1 := by
    intro t v ht h
    exact ⟨0,(ht.one_iff h).mp rfl⟩
  have hm : ∀ u u', P u → P u' → P (u*u') := by
    intro u u' hu hu' t v ht h
    have h₀ := ht.restrict (Finset.singleton_subset_iff.mpr h)
    obtain ⟨x,hx⟩ := h₀.extend_row (by rw [Finset.card_singleton]; omega) u
    obtain ⟨y,hy⟩ := hx.extend_row ((Nat.succ_le_succ Finset.card_le_two).trans (by omega)) u'
    have hxy : x*y = v := (hy.table
      (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) (Finset.mem_insert_self _ _)
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))).mp rfl
    obtain ⟨e,he⟩ := hu _ x hx (Finset.mem_insert_self _ _)
    obtain ⟨f,hf⟩ := hu' _ y hy (Finset.mem_insert_self _ _)
    refine ⟨e + f, ?_⟩
    rw [← hxy, he, hf, ← Form.central_add]
    simp
  have ha : ∀ i r, P ((F.form Y l).central (Frame.axis Y i r)) := by
    intro i r
    by_cases hr : r = 0
    · subst r
      rw [Frame.axis_zero, Form.central_zero]
      exact h1
    intro t v ht h
    obtain ⟨u,_,e⟩ := ht.private_axis hK hd htag hr h
    exact ⟨Pi.single i u,e⟩
  exact F.axis_induction Y l P h1 hm ha c s b hs hc

variable [Nontrivial D]

private theorem label_fwd (hK : Form.NaturalScalars K) (hd : 5 ≤ w)
    (htag : ∀ i, 1 + 2 * F.tag i ≤ w) (hs : Live TableBad w s)
    (ha : (a,b) ∈ s) (hx : a.x.1 ∈ l.dir.dualAnnihilator) :
    b.x.1 ∈ l'.dir.dualAnnihilator := by
  apply (Frame.label_iff b).mp
  intro y
  have h₀ := hs.restrict (Finset.singleton_subset_iff.mpr ha)
  obtain ⟨x,hx'⟩ := h₀.extend_column (by rw [Finset.card_singleton]; omega) y
  have h₁ := hx'.keep_commutator ((Nat.add_le_add_right Finset.card_le_two 3).trans hd)
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) (Finset.mem_insert_self _ _)
  obtain ⟨c,he⟩ := (Frame.label_iff a).mpr hx x
  rw [he] at h₁
  exact h₁.private_span hK hd htag (Finset.mem_insert_self _ _)

theorem frame_ok (hK : Form.NaturalScalars K) (hd : 5 ≤ w)
    (htag : ∀ i, 1 + 2 * F.tag i ≤ w) (hs : Live TableBad w s)
    (ha : (a,b) ∈ s) : FrameOK a b :=
  ⟨hs.private_direction hK hd htag ha,
    hs.label_fwd hK hd htag ha,
    hs.reverseTable.label_fwd hK hd htag (mem_flip.mpr ha)⟩

end Live

variable [Fintype I] [Nontrivial D]

/-- Two-way membership in every required direction is derivable using
the ordinary uncoloured table axioms alone. -/
theorem frame_exclusion (hK : Form.NaturalScalars K) (hd : 5 ≤ w)
    (htag : ∀ i, 1 + 2 * F.tag i ≤ w) (hn : ¬ FrameOK a b) :
    Exclude TableBad w {(a,b)} :=
  exclude_of_live (by rw [Finset.card_singleton]; omega)
    (fun hs => hn (hs.frame_ok hK hd htag (Finset.mem_singleton_self _)))

end PersistentTrace.Tests
