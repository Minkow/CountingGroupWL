module
public import Proof.Compatibility
public import Proof.GroupLaw

@[expose] public section

/-! From compatibility of scalar readings to equality of multiplication on
the marked span. -/
noncomputable section
namespace PersistentTrace
set_option autoImplicit false
open Matrix Encoding
variable {K n t V W : Type} [Field K] [Fintype n] [DecidableEq n] [Fintype t]
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {A : t → Matrix n n K}
local notation "M" => Matrix n n K
local notation "P" => t → Matrix n n K
local notation "Row" => Module.Dual K (n → K)

def asRow (f : Row) : n → K := fun j => f (Pi.single j 1)

omit [Fintype t] in
theorem row_apply (f : Row) (v : n → K) : v ⬝ᵥ asRow f = f v := by
  have he := congrArg f ((Pi.basisFun K n).sum_repr v)
  simpa [dotProduct, asRow, Pi.basisFun_apply] using he

omit [Fintype t] in
theorem outer_trace (f : Row) (v : n → K) (X : M) :
    trace (vecMulVec v (asRow f) * X) = f (X *ᵥ v) := by
  rw [trace_mul_comm, mul_vecMulVec, trace_vecMulVec, row_apply]

theorem compatible_row {α : Type}
    (O : α → (t → M) →ₗ[K] V × Row) (ell : α → Row)
    (hread : ∀ x U, (O x U).2 = (ell x).comp (boundary A U).mulVecLin)
    {h : Data (delta A) cost} {i : n} {S : Finset α} {U : P}
    (hd : 33 < Fintype.card n) (hu : Compatible O h i S U) {x : α} (hx : x ∈ S) :
    (ell x).comp (boundary A U).mulVecLin = (ell x).comp (single i i 1).mulVecLin := by
  apply LinearMap.ext
  intro w
  let X := vecMulVec w (asRow (ell x))
  let ξ := delta A X
  have hvis : ξ ∈ visible (O x) := by
    apply mem_visible.mpr
    refine ⟨(Module.Dual.eval K (n → K) w).comp (LinearMap.snd K V Row), fun R => ?_⟩
    change (O x R).2 w = pair (delta A (vecMulVec w (asRow (ell x)))) R
    rw [hread, adjoint, outer_trace]
    rfl
  have he := hu ξ ⟨visible_le O hx hvis, X, rfl⟩
  have hr : X.rank ≤ 1 := rank_vecMulVec_le _ _
  have et : theta h i ξ = trace (X * single i i 1) := by
    rw [show ξ = delta A X from rfl, theta_low h i X (by omega),
      trace_mul_comm, trace_single_mul, one_smul]
  rw [et, show ξ = delta A X from rfl, adjoint] at he
  exact (outer_trace _ _ _).symm.trans (he.trans (outer_trace _ _ _))

/-- Agreement of two alternating forms on a subspace is enough for a
homomorphism on its full central extension. -/
def pointMap (b d : Form K V W) (T : V ≃ₗ[K] V) : b.Point ≃ d.Point where
  toFun a := ⟨T a.x, a.c⟩
  invFun a := ⟨T.symm a.x, a.c⟩
  left_inv a := by ext <;> simp
  right_inv a := by ext <;> simp

def above (b : Form K V W) (H : Submodule K V) : Subgroup b.Point where
  carrier := {a | a.x ∈ H}
  one_mem' := H.zero_mem
  mul_mem' := fun ha hb => H.add_mem ha hb
  inv_mem' := fun ha => H.neg_mem ha

theorem pointMap_mul {b d : Form K V W} {T : V ≃ₗ[K] V} {x y : b.Point}
    (he : d.pair (T x.x) (T y.x) = b.pair x.x y.x) :
    pointMap b d T (x * y) = pointMap b d T x * pointMap b d T y := by
  apply Form.Point.ext
  · exact map_add T _ _
  · change x.c + y.c + (2 : K)⁻¹ • b.pair x.x y.x =
      x.c + y.c + (2 : K)⁻¹ • d.pair (T x.x) (T y.x)
    rw [he]

structure LocalData (A : t → M) (i : n) (B : ℕ) (b d : Form K V W) where
  T : (t → M) → V ≃ₗ[K] V
  O : V → (t → M) →ₗ[K] V × Row
  ell : V →ₗ[K] Row
  inv : ∀ U x, O (T U x) = O x
  fixed : ∀ U U' x, O x U = O x U' → T U x = T U' x
  read : ∀ x U, (O x U).2 = (ell x).comp (boundary A U).mulVecLin
  bound : ∀ x, Bounded B (O x)
  agree : ∀ U x y,
    (ell x).comp (boundary A U).mulVecLin = (ell x).comp (single i i 1).mulVecLin →
    (ell y).comp (boundary A U).mulVecLin = (ell y).comp (single i i 1).mulVecLin →
    d.pair (T U x) (T U y) = b.pair x y

def localDomain (A : t → M) (i : n) (ell : V →ₗ[K] Row) (U : P) : Submodule K V where
  carrier := {x | (ell x).comp (boundary A U).mulVecLin =
    (ell x).comp (single i i 1).mulVecLin}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    simp only [Set.mem_ofPred_eq] at *
    rw [map_add, LinearMap.add_comp, LinearMap.add_comp, hx, hy]
  smul_mem' := by
    intro a x hx
    simp only [Set.mem_ofPred_eq] at *
    rw [map_smul, LinearMap.smul_comp, LinearMap.smul_comp, hx]

namespace LocalData
variable {b d : Form K V W} {i : n} {B : ℕ} (L : LocalData A i B b d)

def act (U : P) := pointMap b d (L.T U)
def readPoint (a : b.Point) := L.O a.x

theorem good_multiplication {h : Data (delta A) cost} {S : Finset b.Point} {U : P}
    (hd : 33 < Fintype.card n) (hu : Compatible L.readPoint h i S U) :
    ∃ H : Subgroup b.Point, (∀ x ∈ S, x ∈ H) ∧
      ∀ x ∈ H, ∀ y ∈ H, L.act U (x * y) = L.act U x * L.act U y := by
  refine ⟨above b (localDomain A i L.ell U), ?_, ?_⟩
  · intro x hx
    exact compatible_row L.readPoint (fun a => L.ell a.x) (fun a => L.read a.x) hd hu hx
  · intro x hx y hy
    exact pointMap_mul (L.agree U _ _ hx hy)

end LocalData
end PersistentTrace
