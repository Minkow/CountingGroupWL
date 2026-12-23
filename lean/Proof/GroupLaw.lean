module
public import PersistentTrace
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

/-!
# Alternating maps as class-two groups

`Point b` is the set of pairs from the construction, with the multiplication
using one half of `b.pair`.  The forms and the group law are kept separate
so the same lemma applies to an arbitrary number of extra central factors.
-/
noncomputable section
set_option autoImplicit false
namespace PersistentTrace.Encoding

open scoped commutatorElement

structure Form (K V W : Type) [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] where
  pair : V →ₗ[K] V →ₗ[K] W
  alt : pair.IsAlt

namespace Form

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (b : Form K V W)

@[ext] structure Point (b : Form K V W) where
  x : V
  c : W

def pointEquiv : b.Point ≃ (V × W) :=
  ⟨fun a => (a.x, a.c), fun a => ⟨a.1, a.2⟩, fun _ => rfl, fun _ => rfl⟩

instance [Finite V] [Finite W] : Finite b.Point :=
  Finite.of_equiv _ b.pointEquiv.symm

instance [Fintype V] [Fintype W] : Fintype b.Point :=
  Fintype.ofEquiv _ b.pointEquiv.symm

instance : Group b.Point where
  one := ⟨0, 0⟩
  mul a d := ⟨a.x + d.x, a.c + d.c + (2 : K)⁻¹ • b.pair a.x d.x⟩
  inv a := ⟨-a.x, -a.c⟩
  mul_assoc := by
    intro a d e
    apply Point.ext
    · exact add_assoc ..
    · change a.c + d.c + (2 : K)⁻¹ • b.pair a.x d.x + e.c +
        (2 : K)⁻¹ • b.pair (a.x + d.x) e.x =
        a.c + (d.c + e.c + (2 : K)⁻¹ • b.pair d.x e.x) +
        (2 : K)⁻¹ • b.pair a.x (d.x + e.x)
      rw [LinearMap.map_add₂, map_add, smul_add, smul_add]
      abel
  one_mul := by
    intro a
    apply Point.ext
    · exact zero_add _
    · change 0 + a.c + (2 : K)⁻¹ • b.pair 0 a.x = a.c
      simp
  mul_one := by
    intro a
    apply Point.ext
    · exact add_zero _
    · change a.c + 0 + (2 : K)⁻¹ • b.pair a.x 0 = a.c
      simp
  inv_mul_cancel := by
    intro a
    apply Point.ext
    · exact neg_add_cancel _
    · change -a.c + a.c + (2 : K)⁻¹ • b.pair (-a.x) a.x = 0
      simp [b.alt.self_eq_zero]

variable {b}
@[simp] theorem x_mul (a d : b.Point) : (a * d).x = a.x + d.x := rfl
@[simp] theorem c_mul (a d : b.Point) :
    (a * d).c = a.c + d.c + (2 : K)⁻¹ • b.pair a.x d.x := rfl
@[simp] theorem x_inv (a : b.Point) : (a⁻¹).x = -a.x := rfl
@[simp] theorem c_inv (a : b.Point) : (a⁻¹).c = -a.c := rfl
@[simp] theorem x_one : (1 : b.Point).x = 0 := rfl
@[simp] theorem c_one : (1 : b.Point).c = 0 := rfl

theorem pow_formula (a : b.Point) (m : ℕ) :
    a ^ m = ⟨(m : K) • a.x, (m : K) • a.c⟩ := by
  induction m with
  | zero => simp; rfl
  | succ m ih =>
    rw [pow_succ, ih]
    apply Point.ext <;> simp [b.alt.self_eq_zero, add_smul]

theorem pow_char {p : ℕ} [CharP K p] (a : b.Point) : a ^ p = 1 := by
  rw [pow_formula, CharP.cast_eq_zero K p]
  apply Point.ext <;> simp

variable (b)
def central (c : W) : b.Point := ⟨0, c⟩
@[simp] theorem x_central (c : W) : (b.central c).x = 0 := rfl
@[simp] theorem c_central (c : W) : (b.central c).c = c := rfl
@[simp] theorem central_zero : b.central 0 = 1 := rfl
@[simp] theorem central_add (a d : W) :
    b.central (a + d) = b.central a * b.central d := by
  apply Point.ext <;> simp

theorem central_injective : Function.Injective b.central :=
  fun _ _ h => congrArg Point.c h

@[simp] theorem central_eq_one (a : W) : b.central a = 1 ↔ a = 0 :=
  b.central_injective.eq_iff

theorem central_mem (c : W) : b.central c ∈ Subgroup.center b.Point := by
  apply Subgroup.mem_center_iff.mpr
  intro a
  apply Point.ext <;> simp [add_comm]

variable {b}
theorem comm_eq [NeZero (2 : K)] (a d : b.Point) :
    ⁅a, d⁆ = b.central (b.pair a.x d.x) := by
  have half (y : W) : (2 : K)⁻¹ • y + (2 : K)⁻¹ • y = y := by
    rw [← add_smul, show (2:K)⁻¹ + 2⁻¹ = 1 by simpa [one_div] using add_halves (1 : K),
      one_smul]
  rw [commutatorElement_def, mul_assoc (a * d), ← mul_inv_rev, mul_inv_eq_iff_eq_mul]
  apply Point.ext
  · simp [add_comm]
  · simp only [c_mul, c_central, x_central, map_zero, LinearMap.zero_apply,
      smul_zero, add_zero, ← b.alt.neg a.x d.x, smul_neg]
    rw [← half (b.pair a.x d.x)]
    simp only [smul_add]
    rw [half]
    abel

theorem comm_eq_one [NeZero (2 : K)] (a d : b.Point) :
    ⁅a, d⁆ = 1 ↔ b.pair a.x d.x = 0 := by rw [comm_eq, central_eq_one]

theorem derived_central [NeZero (2 : K)] :
    ⁅(⊤ : Subgroup b.Point), ⊤⁆ ≤ Subgroup.center b.Point := by
  apply Subgroup.commutator_le.mpr
  intro a _ d _
  rw [comm_eq]
  exact b.central_mem _

theorem mem_center [NeZero (2 : K)] (a : b.Point) :
    a ∈ Subgroup.center b.Point ↔ ∀ v, b.pair a.x v = 0 := by
  rw [Subgroup.mem_center_iff]
  constructor
  · intro h v
    exact (comm_eq_one a ⟨v,0⟩).mp (commutatorElement_eq_one_iff_mul_comm.mpr (h _).symm)
  · intro h d
    exact (commutatorElement_eq_one_iff_mul_comm.mp ((comm_eq_one _ _).mpr (h d.x))).symm

variable (b)
/-- The scalar action has weight one on the quotient and weight two on
the center. In particular it preserves the twisted multiplication. -/
def dilate (a : K) (v : b.Point) : b.Point := ⟨a • v.x, a ^ 2 • v.c⟩

@[simp] theorem dilate_one (v : b.Point) : b.dilate 1 v = v := by
  simp [dilate]
theorem dilate_mul (r s : K) (v : b.Point) :
    b.dilate (r*s) v = b.dilate r (b.dilate s v) := by
  simp [dilate, mul_pow, mul_smul]

theorem dilate_preserves (a : K) (v w : b.Point) :
    b.dilate a (v * w) = b.dilate a v * b.dilate a w := by
  apply Point.ext
  · simp [dilate, smul_add]
  · simp [dilate, smul_add, smul_comm ((2:K)⁻¹) a, pow_two, mul_smul]

def dilation : Kˣ →* MulAut b.Point where
  toFun a :=
    { toFun := b.dilate a
      invFun := b.dilate ((a⁻¹ : Kˣ) : K)
      left_inv := fun v => by simp [← dilate_mul]
      right_inv := fun v => by simp [← dilate_mul]
      map_mul' := b.dilate_preserves _ }
  map_one' := by
    apply MulEquiv.ext
    exact b.dilate_one
  map_mul' := by
    intro a d
    apply MulEquiv.ext
    intro v
    exact b.dilate_mul a d v

@[simp] theorem dilation_apply (a : Kˣ) (v : b.Point) :
    b.dilation a v = b.dilate a v := rfl

/-- The scalar field is generated additively by one.  This assumption is
needed only in arguments that turn group maps into linear maps. -/
def NaturalScalars (K : Type) [Field K] := ∀ r : K, ∃ n : ℕ, (n : K) = r

theorem naturalScalars_zmod (p : ℕ) [Fact p.Prime] : NaturalScalars (ZMod p) :=
  fun r => ⟨r.val, ZMod.natCast_zmod_val r⟩

variable {b} {V' W' : Type} [AddCommGroup V'] [Module K V']
    [AddCommGroup W'] [Module K W'] {d : Form K V' W'}

theorem map_scale (h : NaturalScalars K) (f : b.Point →* d.Point) (a : K)
    (x : b.Point) :
    f ⟨a • x.x, a • x.c⟩ = ⟨a • (f x).x, a • (f x).c⟩ := by
  obtain ⟨n, rfl⟩ := h a
  rw [← pow_formula, map_pow, pow_formula]

theorem sum_as_product [NeZero (2 : K)] (x y : b.Point) :
    Point.mk (b := b) (x.x + y.x) (x.c + y.c) =
      x * y * ⟨(-(2 : K)⁻¹) • ⁅x,y⁆.x, (-(2 : K)⁻¹) • ⁅x,y⁆.c⟩ := by
  apply Point.ext <;> simp [comm_eq]

/-- Every homomorphism is linear in the original coordinates over an
odd prime field. The correction term for the group product is itself
a power of a commutator. -/
def coordinates [NeZero (2 : K)] (h : NaturalScalars K) (f : b.Point →* d.Point) :
    (V × W) →ₗ[K] (V' × W') where
  toFun x := d.pointEquiv (f (b.pointEquiv.symm x))
  map_smul' a x := by
    exact congrArg d.pointEquiv (map_scale h f a (b.pointEquiv.symm x))
  map_add' x y := by
    let u := b.pointEquiv.symm x
    let v := b.pointEquiv.symm y
    change d.pointEquiv (f ⟨u.x + v.x, u.c + v.c⟩) =
      d.pointEquiv ⟨(f u).x + (f v).x, (f u).c + (f v).c⟩
    rw [sum_as_product u v, sum_as_product (f u) (f v), map_mul f, map_mul f,
      map_scale h f _ ⁅u,v⁆, map_commutatorElement]

@[simp] theorem coordinates_apply [NeZero (2 : K)] (h : NaturalScalars K)
    (f : b.Point →* d.Point) (x : b.Point) :
    coordinates h f (x.x, x.c) = ((f x).x, (f x).c) := rfl

end Form
end PersistentTrace.Encoding
