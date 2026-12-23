module
public import Proof.PortDiffFrame

@[expose] public section

/-!
# Quotient coordinates for every central line

The zero-dimensional quotient is useful when exactly one of the lines
has positive rank. It keeps the relative proof independent of any
preliminary exclusion based on a rank comparison.
-/
noncomputable section
namespace PersistentTrace.Differences.Relative
set_option autoImplicit false
open Encoding Tests Module
open scoped Classical commutatorElement

variable {K I X L Y : Type} [Field K] [NeZero (2 : K)] [DecidableEq I]
    [AddCommGroup X] [Module K X] [AddCommGroup L] [Module K L]
    [AddCommGroup Y] [Module K Y] {M : Frame K I X} {l : Label K X L}

section Zero

variable (c : M.G Y l)

def lineSubgroup : Subgroup (M.G Y l) where
  carrier := {x | Encoding.J c x}
  one_mem' := J_one c
  mul_mem' := by
    intro x y hx hy z
    obtain ⟨a,ha⟩ := hx z
    obtain ⟨b,hb⟩ := hy z
    refine ⟨a+b,?_⟩
    rw [pow_add,← ha,← hb,Form.comm_eq,Form.comm_eq,Form.comm_eq,
      Form.x_mul,LinearMap.map_add₂,Form.central_add]
  inv_mem' := by
    intro x hx z
    obtain ⟨a,ha⟩ := hx z⁻¹
    refine ⟨a,?_⟩
    rw [← ha,Form.comm_eq,Form.comm_eq,Form.x_inv,Form.x_inv,map_neg,LinearMap.neg_apply,map_neg]

theorem other_radical (hn : ∀ i r, r ≠ 0 → c.c ≠ Frame.axis Y i r)
    {x : M.G Y l} (hx : Encoding.J c x) : Radical c x := by
  intro y hy
  have hh (i : I) : x.x.2.2 i = 0 := by
    by_contra h
    obtain ⟨r,hr,e⟩ := Frame.J_tag hx h
    exact hn i r hr e
  rw [Form.comm_eq_one,Frame.pair_eq]
  have hp : M.priv x.x y.x = 0 := by
    ext i
    simp [Frame.priv,Frame.J_no_X hx,Frame.J_no_X hy,hh]
  rw [hp,Frame.J_no_X hx,Label.zero_wedge]
  rfl

def zeroChart (hn : ∀ i r, r ≠ 0 → c.c ≠ Frame.axis Y i r) :
    Chart c (Plane K 0) where
  group := lineSubgroup c
  mem _ := Iff.rfl
  q _ := 0
  additive _ _ := (zero_add _).symm
  onto _ := ⟨1,Subsingleton.elim _ _⟩
  kernel x := ⟨fun _ => other_radical c hn x.property,fun _ => rfl⟩

end Zero

/-- In a central chart the number of distinct commutator rows is the
field order raised to the dimension of the chart. -/
theorem central_chart (hK : Form.NaturalScalars K) {c : M.G Y l} (hc : c.x = 0) :
    ∃ n : ℕ, rowCount c = Nat.card K ^ finrank K (Plane K n) ∧
      Nonempty (Chart c (Plane K n)) := by
  by_cases h : Private c
  · obtain ⟨i,r,hr,rfl⟩ := h
    refine ⟨M.tag i,?_,⟨axisChart M Y l i hr hK⟩⟩
    rw [Frame.rowCount_axis hK hc (i := i) hr rfl]
    simp only [Plane,finrank_prod,finrank_pi,Fintype.card_fin,two_mul]
  have hn : ∀ i r, r ≠ 0 → c.c ≠ Frame.axis Y i r := by
    intro i r hr he
    exact h ⟨i,r,hr,Form.Point.ext hc he⟩
  refine ⟨0,?_,⟨zeroChart c hn⟩⟩
  rw [Frame.rowCount_other hn]
  simp [Plane]

end PersistentTrace.Differences.Relative
