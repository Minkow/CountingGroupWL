module
public import Proof.GroupLaw
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

/-!
# The private alternating blocks and the label

An element of the dual of the private copy of the space with basis
`uᵢⱼ` is stored as the corresponding vector in `U i`. This eliminates a
choice of basis from the construction. Each central coordinate then
reads the natural evaluation pairing and a symplectic form.
-/
noncomputable section
set_option autoImplicit false
namespace PersistentTrace.Encoding
open Module

variable {K I D X : Type} [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup D] [Module K D]

/-- Private tags have distinct nonzero half-ranks. Two copies of the
whole space will prevent accidental extra private lines. -/
structure Frame (K I X : Type) [Field K] [AddCommGroup X] [Module K X] where
  U : I → Submodule K X
  tag : I → ℕ
  tag_pos : ∀ i, 0 < tag i
  tag_inj : Function.Injective tag
  full : ∃ i j, i ≠ j ∧ U i = ⊤ ∧ U j = ⊤

/-- In the concrete construction the two projections below are the
`z` and `X₀` coordinates. -/
structure Label (K X D : Type) [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup D] [Module K D] where
  z : X
  v : D →ₗ[K] X
  zz : Dual K X
  proj : X →ₗ[K] D
  zz_z : zz z = 1
  zz_v : ∀ x, zz (v x) = 0
  proj_z : proj z = 0
  proj_v : ∀ x, proj (v x) = x

abbrev Plane (K : Type) (s : ℕ) := (Fin s → K) × (Fin s → K)

namespace Plane
variable {s : ℕ}
def ω (x y : Plane K s) : K := ∑ j, (x.1 j * y.2 j - y.1 j * x.2 j)

@[simp] theorem ω_self (x : Plane K s) : ω x x = 0 := by simp [ω]
@[simp] theorem ω_zero (x : Plane K s) : ω x 0 = 0 := by simp [ω]
@[simp] theorem zero_ω (x : Plane K s) : ω 0 x = 0 := by simp [ω]
theorem ω_swap (x y : Plane K s) : ω x y = - ω y x := by
  simp [ω]
theorem ω_add (x y z : Plane K s) : ω (x+y) z = ω x z + ω y z := by
  simp only [ω, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, mul_add,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by abel
theorem ω_smul (r : K) (x z : Plane K s) : ω (r • x) z = r * ω x z := by
  simp only [ω, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring
theorem nondegenerate (x y : Plane K s) (h : ∀ z, ω x z = ω y z) : x = y := by
  apply Prod.ext
  · funext j
    simpa [ω, Pi.single_apply] using h (0, Pi.single j 1)
  · funext j
    simpa [ω, Pi.single_apply] using h (Pi.single j 1, 0)

theorem radical (x : Plane K s) (h : ∀ z, ω x z = 0) : x = 0 :=
  nondegenerate x 0 fun z => (h z).trans (zero_ω z).symm

theorem hit (hs : 0 < s) (r : K) : ∃ x y : Plane K s, ω x y = r := by
  let j : Fin s := ⟨0,hs⟩
  exact ⟨(Pi.single j r,0), (0,Pi.single j 1), by simp [ω, Pi.single_apply]⟩
end Plane

namespace Label
variable (l : Label K X D)
def dir : Submodule K X := Submodule.span K {l.z} ⊔ LinearMap.range l.v

def wedge (x y : Dual K X) : Dual K D :=
  y l.z • (x.comp l.v) - x l.z • (y.comp l.v)

theorem wedge_apply (x y : Dual K X) (w : D) :
    l.wedge x y w = y l.z * x (l.v w) - x l.z * y (l.v w) := rfl

@[simp] theorem wedge_self (x : Dual K X) : l.wedge x x = 0 := by simp [wedge]
@[simp] theorem wedge_zero (x : Dual K X) : l.wedge x 0 = 0 := by simp [wedge]
@[simp] theorem zero_wedge (x : Dual K X) : l.wedge 0 x = 0 := by simp [wedge]
theorem wedge_swap (x y : Dual K X) : l.wedge x y = -l.wedge y x := by simp [wedge]
theorem wedge_add (x y z : Dual K X) : l.wedge (x+y) z = l.wedge x z + l.wedge y z := by
  ext d
  simp [wedge_apply]
  ring
theorem wedge_smul (r : K) (x z : Dual K X) : l.wedge (r • x) z = r • l.wedge x z := by
  ext d
  simp [wedge_apply]
  ring

theorem wedge_hit (w : Dual K D) : l.wedge (w.comp l.proj) l.zz = w := by
  ext x
  simp [wedge_apply, l.zz_z, l.zz_v, l.proj_z, l.proj_v]

theorem wedge_radical [Nontrivial D] (x : Dual K X) :
    (∀ y, l.wedge x y = 0) ↔ x ∈ l.dir.dualAnnihilator := by
  constructor
  · intro h
    have hxv (d : D) : x (l.v d) = 0 := by
      simpa [l.wedge_apply, l.zz_z, l.zz_v] using LinearMap.congr_fun (h l.zz) d
    have hxz : x l.z = 0 := by
      obtain ⟨d, hd⟩ := exists_ne (0 : D)
      obtain ⟨w, hw⟩ := Module.Projective.exists_dual_ne_zero K hd
      have k := LinearMap.congr_fun (h (w.comp l.proj)) d
      simp [l.wedge_apply, l.proj_z, l.proj_v] at k
      exact k.resolve_right hw
    rw [Submodule.mem_dualAnnihilator]
    intro z hz
    obtain ⟨u, hu, v, ⟨a, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hz
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
    simp [hxz, hxv]
  · intro hx y
    have h := (Submodule.mem_dualAnnihilator x).mp hx
    have hz := h l.z (Submodule.mem_sup_left (Submodule.subset_span (Set.mem_singleton _)))
    have hv (d : D) := h (l.v d) (Submodule.mem_sup_right (LinearMap.mem_range_self _ d))
    ext d
    simp [wedge_apply, hz, hv]
end Label

namespace Frame
variable (F : Frame K I X) (Y : Type) [AddCommGroup Y] [Module K Y]
abbrev Private := ∀ i, F.U i
abbrev Tags := ∀ i, Plane K (F.tag i)
abbrev Input := Dual K X × F.Private × F.Tags
abbrev Output (K I D Y : Type) [Field K] [AddCommGroup D] [Module K D] :=
  (I → K) × Dual K D × Y

def priv (x y : F.Input) (i : I) : K :=
  x.1 (y.2.1 i).val - y.1 (x.2.1 i).val + Plane.ω (x.2.2 i) (y.2.2 i)

theorem priv_swap (x y : F.Input) : F.priv x y = - F.priv y x := by
  ext i
  simp [priv, Plane.ω_swap (x.2.2 i)]
  abel

theorem priv_add (x y z : F.Input) :
    F.priv (x + y) z = F.priv x z + F.priv y z := by
  ext i
  simp [priv, Plane.ω_add]
  abel

theorem priv_smul (r : K) (x z : F.Input) : F.priv (r • x) z = r • F.priv x z := by
  ext i
  simp [priv, Plane.ω_smul]
  ring

variable (l : Label K X D)
def cross (x y : F.Input) : Output K I D Y := (F.priv x y, l.wedge x.1 y.1, 0)

omit [Module K Y] in
theorem cross_swap (x y : F.Input) : F.cross Y l x y = -F.cross Y l y x := by
  simp [cross, priv_swap F x y, l.wedge_swap x.1 y.1]

omit [Module K Y] in
theorem cross_add (x y z : F.Input) :
    F.cross Y l (x + y) z = F.cross Y l x z + F.cross Y l y z := by
  simp [cross, priv_add, l.wedge_add]

theorem cross_smul (r : K) (x z : F.Input) :
    F.cross Y l (r • x) z = r • F.cross Y l x z := by
  simp [cross, priv_smul, l.wedge_smul]

def form : Form K F.Input (Output K I D Y) where
  pair := LinearMap.mk₂ K (F.cross Y l) (F.cross_add Y l) (F.cross_smul Y l)
    (fun x y z => by rw [cross_swap, cross_add, neg_add, ← cross_swap, ← cross_swap])
    (fun a x y => by rw [cross_swap, cross_smul, F.cross_swap Y l x y, smul_neg])
  alt := by
    intro x
    change F.cross Y l x x = 0
    have h : F.priv x x = 0 := by ext i; simp [priv]
    simp [cross, h]

abbrev G := (F.form Y l).Point
theorem pair_eq (x y : F.Input) :
    (F.form Y l).pair x y = (F.priv x y, l.wedge x.1 y.1, 0) := rfl

def atX (φ : Dual K X) : F.Input := (φ, 0, 0)
variable [DecidableEq I]
def atF (i : I) (v : F.U i) : F.Input := (0, Pi.single i v, 0)
def atH (i : I) (v : Plane K (F.tag i)) : F.Input := (0, 0, Pi.single i v)

def axis (i : I) (r : K) : Output K I D Y := (Pi.single i r, 0, 0)

omit [Module K Y] in
@[simp] theorem axis_zero (i : I) : axis (D := D) Y i (0 : K) = 0 := by
  simp [axis]
@[simp] theorem axis_smul (i : I) (r s : K) :
    r • axis (D := D) Y i s = axis (D := D) Y i (r * s) := by
  simp [axis]
  ext j
  simp [Pi.single_apply]
omit [Module K Y] in
theorem axis_eq_zero (i : I) (r : K) :
    axis (D := D) Y i r = 0 ↔ r = 0 := by
  constructor
  · intro h
    simpa [axis] using congrArg (fun a : Output K I D Y => a.1 i) h
  · rintro rfl; simp

theorem pair_F (x : F.Input) (i : I) (v : F.U i) :
    (F.form Y l).pair x (F.atF i v) = axis Y i (x.1 v) := by
  rw [pair_eq]
  apply Prod.ext
  · funext j
    by_cases h : j = i
    · subst j; simp [priv, atF, axis]
    · simp [priv, atF, axis, Pi.single_eq_of_ne h]
  · simp [axis, atF]

theorem pair_H (x : F.Input) (i : I) (v : Plane K (F.tag i)) :
    (F.form Y l).pair x (F.atH i v) = axis Y i (Plane.ω (x.2.2 i) v) := by
  rw [pair_eq]
  apply Prod.ext
  · funext j
    by_cases h : j = i
    · subst j; simp [priv, atH, axis]
    · simp [priv, atH, axis, Pi.single_eq_of_ne h]
  · simp [axis, atH]

theorem pair_HH (i : I) (v w : Plane K (F.tag i)) :
    (F.form Y l).pair (F.atH i v) (F.atH i w) = axis Y i (Plane.ω v w) := by
  rw [pair_H]
  simp [atH]

omit [DecidableEq I] in
theorem pair_XX (φ ψ : Dual K X) :
    (F.form Y l).pair (F.atX φ) (F.atX ψ) = (0,l.wedge φ ψ,0) := by
  rw [pair_eq]
  have h : F.priv (F.atX φ) (F.atX ψ) = 0 := by ext i; simp [priv, atX]
  rw [h]; rfl

theorem radical (x : F.Input) (h : ∀ y, (F.form Y l).pair x y = 0) : x = 0 := by
  have hx : x.1 = 0 := by
    obtain ⟨i, _, _, hi, _⟩ := F.full
    apply LinearMap.ext
    intro u
    have a := h (F.atF i ⟨u, by rw [hi]; trivial⟩)
    rw [pair_F, axis_eq_zero] at a
    exact a
  have hh : x.2.2 = 0 := by
    funext i
    apply Plane.radical
    intro v
    have a := h (F.atH i v)
    rw [pair_H, axis_eq_zero] at a
    exact a
  have hf : x.2.1 = 0 := by
    funext i
    apply Subtype.ext
    change (x.2.1 i).val = 0
    by_contra hn
    obtain ⟨φ, hφ⟩ := Projective.exists_dual_ne_zero K hn
    have a := congrArg (fun w : Output K I D Y => w.1 i) (h (F.atX φ))
    simp [pair_eq, priv, atX] at a
    exact hφ a
  exact Prod.ext hx (Prod.ext hf hh)

open scoped commutatorElement
variable [NeZero (2 : K)]

theorem center_eq (a : F.G Y l) :
    a ∈ Subgroup.center (F.G Y l) ↔ a.x = 0 := by
  rw [Form.mem_center]
  exact ⟨F.radical Y l a.x, fun hx _ => by simp [hx]⟩

theorem axis_comm (i : I) (r : K) :
    ∃ a b : F.G Y l, ⁅a,b⁆ = (F.form Y l).central (axis Y i r) := by
  obtain ⟨v,w,e⟩ := Plane.hit (F.tag_pos i) r
  exact ⟨⟨F.atH i v, 0⟩, ⟨F.atH i w, 0⟩,
    by rw [Form.comm_eq]; exact congrArg (F.form Y l).central ((F.pair_HH Y l i v w).trans (by rw [e]))⟩

omit [DecidableEq I] in
theorem label_comm (φ : Dual K D) :
    ∃ a b : F.G Y l, ⁅a,b⁆ = (F.form Y l).central (0, φ, 0) := by
  refine ⟨⟨F.atX (φ.comp l.proj), 0⟩, ⟨F.atX l.zz, 0⟩, ?_⟩
  rw [Form.comm_eq]
  exact congrArg (F.form Y l).central ((F.pair_XX Y l _ _).trans (by rw [l.wedge_hit]))

omit [NeZero (2 : K)] in
theorem axis_induction [Fintype I] (P : F.G Y l → Prop)
    (h1 : P 1) (hm : ∀ a b, P a → P b → P (a*b))
    (ha : ∀ i r, P ((F.form Y l).central (axis Y i r))) (c : I → K) :
    P ((F.form Y l).central (c, 0, 0)) := by
  have H (s : Finset I) : P ((F.form Y l).central ((∑ i ∈ s, Pi.single i (c i)), 0, 0)) := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact h1
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      have a := hm _ _ (ha i (c i)) ih
      rw [← Form.central_add] at a
      simpa [axis] using a
  simpa [Finset.univ_sum_single] using H .univ

/-- The derived subgroup exhausts the center when there is no
extra central factor. Without this assumption, the preceding lemmas
still identify the private and label directions. -/
theorem derived_eq [Fintype I] [Subsingleton Y] :
    ⁅(⊤ : Subgroup (F.G Y l)), (⊤ : Subgroup (F.G Y l))⁆ = Subgroup.center (F.G Y l) := by
  apply le_antisymm Form.derived_central
  let H := ⁅(⊤ : Subgroup (F.G Y l)), (⊤ : Subgroup (F.G Y l))⁆
  have comm (a b : F.G Y l) : ⁅a,b⁆ ∈ H :=
    Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  intro a h
  have hx := (F.center_eq Y l a).mp h
  have hp : (F.form Y l).central (a.c.1, 0, 0) ∈ H := by
    apply F.axis_induction Y l (· ∈ H) H.one_mem (fun _ _ h1 h2 => H.mul_mem h1 h2)
    intro i r
    obtain ⟨x,y,e⟩ := F.axis_comm Y l i r
    rw [← e]; exact comm _ _
  obtain ⟨x,y,e⟩ := F.label_comm Y l a.c.2.1
  have hd := comm x y
  rw [e] at hd
  have he : a = (F.form Y l).central (a.c.1,0,0) *
      (F.form Y l).central (0,a.c.2.1,0) := by
    rw [← Form.central_add]
    apply Form.Point.ext hx
    exact Prod.ext (by simp) (Prod.ext (by simp) (Subsingleton.elim _ _))
  rw [he]
  exact H.mul_mem hp hd

end Frame
end PersistentTrace.Encoding
