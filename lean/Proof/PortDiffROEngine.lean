module
public import Proof.PortDiffModel
public import Proof.View

@[expose] public section

/-! Interpret the shared row derivation by Boolean zero-residue tests.
The temporary assumption adds just one literal to the mask. Pooling
retains the completed stage for all uses at the following stage. -/

noncomputable section
namespace PersistentTrace.Differences.Programs
set_option autoImplicit false
open Fourier Tests RO RO.System
open scoped Classical

variable {K G H A B X F : Type} [Field K] [Fintype K] [Field F] [Fintype X]
    [Group G] [Group H] [Fintype H] [AddCommGroup A] [AddCommGroup B]
    {D : ℕ} {S : Pool X F} {C : RO.System X F}

abbrev Extension (S : Pool X F) := {T : Pool X F // S ⊆ T}

omit [Fintype X] in
theorem enlarge {f : Fn X F} {n : ℕ} (h : C.Cost S n f) (T : Extension S) :
    C.Cost T.val n f := by
  obtain ⟨E,he,p⟩ := h
  exact ⟨E,he,p.mono (Finset.union_subset_union T.property (Finset.Subset.refl _))⟩

def grow (V : View G H C S D) (T : Extension S) : View G H C T.val D where
  index := V.index
  inj := V.inj
  row a := enlarge (V.row a) T
  tests t ht := (V.tests t ht).mono T.property
  two := V.two

variable {c : G} {d : H} {g : Finset (G × H)}
    (V : View G H C S D) (P : Chart c A) (Q : Chart d B)

omit [Fintype X] [Fintype K] in
theorem reject_zero : reject F (0 : LinearRow K X) = 0 := by
  ext; simp [reject, accepts]

omit [Fintype X] [Fintype K] in
theorem reject_scale (L : LinearRow K X) {a : K} (ha : a ≠ 0) :
    reject F (a • L) = reject F L := by
  ext; simp [reject, accepts, ha]

def engine (hv : room (Fintype.card K) ≤ C.width) (hd : 5 ≤ D) (hc : (c,d) ∈ g)
    (hg : g.card + 3 ≤ D) :
    Engine K P.group Q.group (LinearRow K X) (Extension S) where
  cost T n t L := C.Cost T.val n (V.guard (guarded P Q g t) * reject F L)
  size T := T.val.card
  removeCost n := queryCost (Fintype.card X) (Fintype.card H) (n+1)
  mono h ha := h.mono ha
  zero T _ := by
    rw [reject_zero, mul_zero]
    exact Cost.zero C T.val
  add h k := cost_add_rows hv (V.guard_width _) h k
  scale := by
    intro T n t L a h
    by_cases ha : a = 0
    · rw [ha, zero_smul, reject_zero, mul_zero]
      exact (Cost.zero C _).mono (by omega)
    rw [reject_scale L ha]
    exact h.mono (by omega)
  weaken := by
    intro T n L a b h
    have w := (room_bound _).1.trans hv
    let z := V.index (a.val,b.val)
    let t := insert (a.val,b.val) g
    have eq : V.guard g * reject F L * lit F z = V.guard t * reject F L := by
      unfold t z
      rw [V.guard_insert]
      ac_rfl
    have h₁ := h.mul ((width_lit C.order z).mono C.positive) (by
      rw [guarded,eq]
      exact ((V.guard_width t).mul (reject_width _ _)).mono (by omega))
    rw [guarded,eq] at h₁
    exact h₁
  remove := by
    intro T n L a h
    have w := (room_bound _).1.trans hv
    apply (grow V T).remove (n := n+1) a.val (reject_width _ L) w
    intro b
    by_cases hb : b ∈ Q.group
    · exact (h ⟨b,hb⟩).mono (by omega)
    have hcard := Finset.card_insert_le (a.val,b) g
    have he : Exclude TableBad D (insert (a.val,b) g) := exclude_of_live (by omega)
      (fun hs => hb (membership P Q hs hd (Finset.mem_insert_of_mem hc)
        (Finset.mem_insert_self _ _)))
    let W := grow V T
    have hp := (W.tests _ he).cost.mul ((reject_width C.order (F := F) L).mono (by omega))
      (((W.guard_width _).mul (reject_width _ _)).mono (by omega))
    exact hp.mono (m := n+1) (by omega)
  batch := by
    intro I _ T n r h
    let f := fun i => V.guard (guarded P Q g none) * reject F (r i)
    obtain ⟨U,hu,ht,hf⟩ := Cost.pool (I := Finset.univ) (C := C) (f := f)
      (fun i _ => h i)
    rw [Finset.card_univ] at hu
    exact ⟨⟨U,T.property.trans ht⟩,hu,fun i => (hf i (Finset.mem_univ _)).cost⟩

end PersistentTrace.Differences.Programs
