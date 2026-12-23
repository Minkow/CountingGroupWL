module
public import Proof.GroupWitnessCostBasis
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Push

@[expose] public section

/-!
# A local closing certificate at each enumerated leaf

The certificate keeps the central assignment and at most two of the
chosen partners. Its word tests take place at width five regardless of
the number of basis vectors in the plane.
-/
noncomputable section
namespace PersistentTrace.Tests.GramSearch
set_option autoImplicit false
open Encoding Fourier Module
open scoped Classical commutatorElement

variable {K I X D Y : Type} [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup D] [Module K D] [AddCommGroup Y] [Module K Y]
    {F : Frame K I X} {l l' : Label K X D} [DecidableEq I]
    {i j : I} {r s : K} {z : F.G Y l'}

/-- A possible destination must have at least the source half-rank. -/
def Admits (i : I) (z : F.G Y l') : Prop :=
  ∃ j : I, ∃ s : K, s ≠ 0 ∧ z = axisPoint F Y l' j s ∧ F.tag i ≤ F.tag j

theorem too_small (hs : s ≠ 0) (h : F.tag j < F.tag i) :
    ¬ Admits i (axisPoint F Y l' j s) := by
  rintro ⟨j',s',_,he,h'⟩
  have e : j = j' := Frame.axis_index (D := D) (Y := Y) hs (congrArg Form.Point.c he)
  subst j'
  exact (Nat.not_le_of_gt h) h'

variable [NeZero (2 : K)]

/-- All tests in an ordered pair of basis positions. A zero power also
tests whether the two chosen elements commute. -/
def Entry (l : Label K X D) (r : K) (z : F.G Y l')
    (u : Index F i → F.G Y l') (k t : Index F i) : Prop :=
  z.x = 0 ∧ Encoding.J z (u k) ∧
    ∀ n : ℕ, ⁅witness F Y l i k,witness F Y l i t⁆ = axisPoint F Y l i r ^ n ↔
      ⁅u k,u t⁆ = z ^ n

def triple (l : Label K X D) (r : K) (z : F.G Y l')
    (u : Index F i → F.G Y l') (k t : Index F i) : Finset (F.G Y l × F.G Y l') :=
  {(axisPoint F Y l i r,z),(witness F Y l i k,u k),(witness F Y l i t,u t)}

theorem live_entry (hK : Form.NaturalScalars K) (hr : r ≠ 0)
    {u : Index F i → F.G Y l'} {k t : Index F i}
    (ha : Live TableBad 5 (triple l r z u k t)) : Entry l r z u k t := by
  have hc : (axisPoint F Y l i r,z) ∈ triple l r z u k t := Finset.mem_insert_self _ _
  have hk : (witness F Y l i k,u k) ∈ triple l r z u k t :=
    Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have ht : (witness F Y l i t,u t) ∈ triple l r z u k t := by simp [triple]
  exact ⟨(F.center_eq Y l' z).mp ((ha.central (by decide) hc).mp
    ((F.form Y l).central_mem _)), (ha.J_test le_rfl hc hk).mp (tag_J hK hr _),
    ha.comm_power le_rfl hk ht hc⟩

/-- Without a target private line every internal bracket vanishes.
The nondegenerate source Gram matrix rules this out. -/
theorem entries_force_axis {u : Index F i → F.G Y l'}
    (h : ∀ k t, Entry l r z u k t) :
    ∃ j : I, ∃ s : K, s ≠ 0 ∧ z = axisPoint F Y l' j s := by
  by_cases he : ∃ k j, (u k).x.2.2 j ≠ 0
  · obtain ⟨k,j,hj⟩ := he
    obtain ⟨s,hs,ez⟩ := Frame.J_tag (h k k).2.1 hj
    exact ⟨j,s,hs,Form.Point.ext (h k k).1 ez⟩
  push Not at he
  exfalso
  apply Nat.not_le_of_gt (F.tag_pos i)
  apply gram_bound (finBasis K (Plane K (F.tag i))) (fun _ => (0 : Plane K 0))
    (one_ne_zero : (1:K) ≠ 0)
  intro k t
  have hm : ⁅u k,u t⁆ = 1 := by
    rw [Form.comm_eq_one,Frame.pair_eq]
    have hp : F.priv (u k).x (u t).x = 0 := by
      ext j
      simp [Frame.priv,Frame.J_no_X (h k t).2.1,Frame.J_no_X (h t k).2.1,he]
    rw [hp,Frame.J_no_X (h k t).2.1,Label.zero_wedge]
    rfl
  have hw := ((h k t).2.2 0).mpr (by simpa using hm)
  rw [witness,witness,tag_comm,pow_zero,axisPoint,Form.central_eq_one,Frame.axis_eq_zero] at hw
  rw [Plane.ω_self,one_mul,hw]

theorem admits_of_entries (hK : Form.NaturalScalars K) (hr : r ≠ 0)
    {u : Index F i → F.G Y l'} (h : ∀ k t, Entry l r z u k t) :
    Admits i z := by
  obtain ⟨j,s,hs,rfl⟩ := entries_force_axis h
  refine ⟨j,s,hs,rfl,?_⟩
  let β := finBasis K (Plane K (F.tag i))
  apply gram_bound β (fun k => (u k).x.2.2 j) (mul_ne_zero (inv_ne_zero hr) hs)
  intro k t
  obtain ⟨n,hn⟩ := hK (Plane.ω (β k) (β t) / r)
  have hx := ((h k t).2.2 n).mp (by
    rw [witness,witness,tag_comm,axis_pow,hn,div_mul_cancel₀ _ hr])
  rw [Frame.J_internal (h k t).2.1 (h t k).2.1 (i := j) (r := s) rfl,axis_pow] at hx
  have he := Frame.axis_injective (D := D) (Y := Y) j ((F.form Y l').central_injective hx)
  rw [he,hn,div_eq_mul_inv]
  ring

/-- If the destination has insufficient rank, every leaf contains a
failing entry and a width-five exclusion for that very triple. -/
theorem local_conflict (hK : Form.NaturalScalars K) (hr : r ≠ 0)
    (hn : ¬ Admits i z) (u : Index F i → F.G Y l') (l : Label K X D) :
    ∃ k t, ¬ Entry l r z u k t ∧ Exclude TableBad 5 (triple l r z u k t) := by
  have he : ¬ ∀ k t, Entry l r z u k t := fun hh => hn (admits_of_entries hK hr hh)
  push Not at he
  obtain ⟨k,t,ht⟩ := he
  refine ⟨k,t,ht,exclude_of_live ?_ (fun h => ht (live_entry hK hr h))⟩
  exact (Finset.card_insert_le _ _).trans ((Nat.succ_le_succ Finset.card_le_two).trans (by decide))

variable {w : ℕ}

theorem close_up (hK : Form.NaturalScalars K) (hr : r ≠ 0)
    (hn : ¬ Admits i z) (hd : 5 ≤ w) (u : Index F i → F.G Y l')
    (hb : (up F Y l i r z u).card ≤ w) :
    Exclude TableBad w (up F Y l i r z u) := by
  obtain ⟨k,t,_,h⟩ := local_conflict hK hr hn u l
  apply (h.mono hd).weaken _ hb
  exact Finset.insert_subset (Finset.mem_union_left _ (Finset.mem_singleton_self _))
    (Finset.insert_subset (up_mem _ _ _ _ _ _ _ k)
      (Finset.singleton_subset_iff.mpr (up_mem _ _ _ _ _ _ _ t)))

theorem rows_exclude (hK : Form.NaturalScalars K) (hr : r ≠ 0)
    (hn : ¬ Admits i z) (hd : 5 ≤ w) (tree : Rows F Y l i r z w) :
    Exclude TableBad w {(axisPoint F Y l i r,z)} := by
  apply Tree.rows (witness F Y l i) tree
  rintro _ hb ⟨u,rfl⟩
  exact close_up hK hr hn hd u hb

theorem columns_exclude (hK : Form.NaturalScalars K) (hr : r ≠ 0)
    (hn : ¬ Admits i z) (hd : 5 ≤ w) (tree : Columns F Y l i r z w) :
    Exclude TableBad w {(z,axisPoint F Y l i r)} := by
  apply Tree.columns (witness F Y l i) tree
  rintro _ hb ⟨u,rfl⟩
  rw [← flip_up] at hb ⊢
  rw [flip_card] at hb
  exact (close_up hK hr hn hd u hb).switch table_flip

end PersistentTrace.Tests.GramSearch
