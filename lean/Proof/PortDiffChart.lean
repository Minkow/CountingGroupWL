module
public import Proof.PortGram
public import Proof.PortDiffEngine

@[expose] public section

/-! Quotient charts for the finite-difference certificate. The kernel
condition identifies the quotient intrinsically using only the group
operation. The projection in a private chart reads the symplectic pair
of coordinates, so its dimension is exactly twice the tag. -/

noncomputable section
namespace PersistentTrace.Differences
set_option autoImplicit false
open Encoding Fourier Tests Module
open scoped Classical commutatorElement

variable {G H V W : Type} [Group G] [Group H] [AddCommGroup V] [AddCommGroup W]

def Radical (c a : G) : Prop := ∀ d, Encoding.J c d → ⁅a,d⁆ = 1

/-- The underlying subgroup is the central-line preimage and the
quotient has kernel its center. -/
structure Chart (c : G) (V : Type) [AddCommGroup V] where
  group : Subgroup G
  mem : ∀ x, x ∈ group ↔ Encoding.J c x
  q : group → V
  additive : ∀ a b, q (a*b) = q a + q b
  onto : Function.Surjective q
  kernel : ∀ a, q a = 0 ↔ Radical c a.val

variable {c a : G} {d b : H} {D : ℕ} {s : Finset (G × H)}

private theorem radical_fwd (hs : Live TableBad D s) (hd : 5 ≤ D)
    (hc : (c,d) ∈ s) (ha : (a,b) ∈ s) (hr : Radical c a) : Radical d b := by
  intro y hy
  have h₀ := hs.restrict (Finset.insert_subset hc (Finset.singleton_subset_iff.mpr ha))
  obtain ⟨x,hx⟩ := h₀.extend_column ((Nat.succ_le_succ Finset.card_le_two).trans (by omega)) y
  have hj := (hx.J_test (c := c) (d := d) hd (by simp) (Finset.mem_insert_self _ _)).mpr hy
  exact (hx.comm_one (a := a) (b := b) (by omega) (by simp)
    (Finset.mem_insert_self _ _)).mp (hr _ hj)

theorem radical_test (hs : Live TableBad D s) (hd : 5 ≤ D)
    (hc : (c,d) ∈ s) (ha : (a,b) ∈ s) : Radical c a ↔ Radical d b :=
  ⟨radical_fwd hs hd hc ha, radical_fwd hs.reverseTable hd (mem_flip.mpr hc) (mem_flip.mpr ha)⟩

theorem membership (P : Chart c V) (Q : Chart d W) (hs : Live TableBad D s)
    (hd : 5 ≤ D) (hc : (c,d) ∈ s) {x : P.group} (ha : (x.val,b) ∈ s) :
    b ∈ Q.group :=
  (Q.mem _).mpr ((hs.J_test hd hc ha).mp ((P.mem _).mp x.property))

theorem null_test (P : Chart c V) (Q : Chart d W) (hs : Live TableBad D s)
    (hd : 5 ≤ D) (hc : (c,d) ∈ s) {x : P.group} {y : Q.group}
    (ha : (x.val,y.val) ∈ s) : P.q x = 0 ↔ Q.q y = 0 :=
  (P.kernel x).trans ((radical_test hs hd hc ha).trans (Q.kernel y).symm)

section Frame
variable {K I X L Y : Type} [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup L] [Module K L] [AddCommGroup Y] [Module K Y]
    {F : Frame K I X} {l : Label K X L} [DecidableEq I] [NeZero (2 : K)]

def axisGroup (F : Frame K I X) (Y : Type) [AddCommGroup Y] [Module K Y]
    (l : Label K X L) (i : I) : Subgroup (F.G Y l) where
  carrier := {a | F.Supported i a.x}
  one_mem' := ⟨rfl, fun _ _ => ⟨rfl,rfl⟩⟩
  mul_mem' := by
    intro a b ha hb
    change F.Supported i (a.x+b.x)
    refine ⟨by rw [Prod.fst_add, ha.1, hb.1, zero_add], fun j hj => ?_⟩
    simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply, (ha.2 _ hj).1, (ha.2 _ hj).2,
      (hb.2 _ hj).1, (hb.2 _ hj).2, zero_add, and_self]
  inv_mem' := by
    intro a ha
    change F.Supported i (-a.x)
    refine ⟨by rw [Prod.fst_neg, ha.1, neg_zero], fun j hj => ?_⟩
    simp only [Prod.snd_neg, Prod.fst_neg, Pi.neg_apply, (ha.2 _ hj).1, (ha.2 _ hj).2,
      neg_zero, and_self]

def axisChart (F : Frame K I X) (Y : Type) [AddCommGroup Y] [Module K Y]
    (l : Label K X L) (i : I) {r : K} (hr : r ≠ 0) (hK : Form.NaturalScalars K) :
    Chart (axisPoint F Y l i r) (Plane K (F.tag i)) where
  group := axisGroup F Y l i
  mem a := ⟨fun ha => Frame.J_of_supported hK rfl hr rfl ha,
    fun ha => Frame.J_supported ha (i := i) (r := r) rfl⟩
  q a := a.val.x.2.2 i
  additive _ _ := rfl
  onto v := ⟨⟨tagPoint F Y l i v, F.atH_supported i v⟩, by simp [tagPoint, Frame.atH]⟩
  kernel a := by
    have ha : Encoding.J (axisPoint F Y l i r) a.val := Frame.J_of_supported hK rfl hr rfl a.property
    constructor
    · intro h d hd
      rw [Frame.J_internal ha hd (i := i) (r := r) rfl, Form.central_eq_one,
        Frame.axis_eq_zero, h, Plane.ω_swap, Plane.ω_zero, neg_zero]
    · intro h
      apply Plane.radical
      intro v
      have he := h _ (tag_J hK hr v)
      rw [Frame.J_internal ha (tag_J hK hr v) (i := i) (r := r) rfl, Form.central_eq_one,
        Frame.axis_eq_zero] at he
      simpa [tagPoint, Frame.atH] using he

end Frame
end PersistentTrace.Differences
