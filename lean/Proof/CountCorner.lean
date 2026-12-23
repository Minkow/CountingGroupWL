module
public import Proof.CountComparison
public import Proof.Commutator

@[expose] public section

/-! The upper-left corner, its adjoint, and the first eight slots of
the eighteen-matrix restriction. Fin indices start at zero. -/

noncomputable section
namespace PersistentTrace.Counting
set_option autoImplicit false
open Matrix

variable {K : Type} [Field K] {e d : ℕ}

abbrev Slots := Fin 8 ⊕ (Fin 8 ⊕ Fin 2)
abbrev Full (K : Type) (d : ℕ) := Slots → Mat K d

@[simp] theorem card_slots : Fintype.card Slots = 18 := by simp [Slots]

def projM (h : e ≤ d) : Matrix (Fin e) (Fin d) K :=
  (1 : Mat K d).submatrix (Fin.castLE h) id

def inclM (h : e ≤ d) : Matrix (Fin d) (Fin e) K :=
  (1 : Mat K d).submatrix id (Fin.castLE h)

theorem projM_mul_inclM (h : e ≤ d) :
    (projM h : Matrix (Fin e) (Fin d) K) * inclM (K := K) h = 1 := by
  unfold projM inclM
  rw [← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, one_mul,
    Matrix.submatrix_one _ (Fin.castLE_injective h)]

def proj (h : e ≤ d) : (Fin d → K) →ₗ[K] (Fin e → K) :=
  (projM h).mulVecLin

theorem proj_apply (h : e ≤ d) (x : Fin d → K) (i : Fin e) :
    proj h x i = x (Fin.castLE h i) :=
  congrFun (Matrix.one_mulVec x) (Fin.castLE h i)

def corner (h : e ≤ d) : Mat K e →ₗ[K] Mat K d where
  toFun X := inclM h * X * projM h
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' a X := by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl

def compress (h : e ≤ d) : Mat K d →ₗ[K] Mat K e where
  toFun X := projM h * X * inclM h
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' a X := by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl

theorem compress_eq (h : e ≤ d) (X : Mat K d) :
    compress h X = X.submatrix (Fin.castLE h) (Fin.castLE h) := by
  change projM h * X * inclM h = _
  unfold projM inclM
  conv_lhs =>
    arg 1
    arg 2
    rw [← X.submatrix_id_id]
  rw [← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,
    ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, one_mul, mul_one]

theorem corner_mul (h : e ≤ d) (X Y : Mat K e) :
    corner h (X * Y) = corner h X * corner h Y := by
  change inclM h * (X * Y) * projM h = (inclM h * X * projM h) * (inclM h * Y * projM h)
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (projM h), projM_mul_inclM, Matrix.one_mul]

theorem compress_corner (h : e ≤ d) (X : Mat K e) :
    compress h (corner h X) = X := by
  change projM h * (inclM h * X * projM h) * inclM h = _
  simp only [Matrix.mul_assoc, projM_mul_inclM, mul_one]
  rw [← Matrix.mul_assoc, projM_mul_inclM, Matrix.one_mul]

theorem compress_rank (h : e ≤ d) (X : Mat K d) : (compress h X).rank ≤ X.rank := by
  rw [compress_eq]
  exact Matrix.rank_submatrix_le _ _ _

theorem corner_rank (h : e ≤ d) (X : Mat K e) : (corner h X).rank = X.rank := by
  refine le_antisymm ((Matrix.rank_mul_le_left (inclM h * X) (projM h)).trans
    (Matrix.rank_mul_le_right (inclM h) X)) ?_
  simpa only [compress_corner] using compress_rank h (corner h X)

theorem corner_mulVec_eq_zero_iff (h : e ≤ d) (X : Mat K e) (x : Fin d → K) :
    corner h X *ᵥ x = 0 ↔ X *ᵥ proj h x = 0 := by
  change (inclM h * X * projM h) *ᵥ x = 0 ↔ X *ᵥ (projM h *ᵥ x) = 0
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  constructor
  · intro he
    have := congrArg (fun y => projM h *ᵥ y) he
    change projM h *ᵥ inclM h *ᵥ X *ᵥ projM h *ᵥ x = projM (K := K) h *ᵥ 0 at this
    rw [mulVec_mulVec _ (projM h) (inclM h), projM_mul_inclM, one_mulVec, mulVec_zero] at this
    exact this
  · intro he
    rw [he, mulVec_zero]

theorem trace_mul_corner (h : e ≤ d) (X : Mat K d) (Y : Mat K e) :
    trace (X * corner h Y) = trace (compress h X * Y) := by
  change trace (X * (inclM h * Y * projM h)) = trace (projM h * X * inclM h * Y)
  rw [← Matrix.mul_assoc, trace_mul_comm _ (projM h)]
  simp only [Matrix.mul_assoc]

theorem corner_single (h : e ≤ d) (i j : Fin e) (a : K) :
    corner h (single i j a) = single (Fin.castLE h i) (Fin.castLE h j) a := by
  apply trace_ext
  intro T
  rw [trace_mul_corner, compress_eq, trace_mul_single, trace_mul_single]
  rfl

def iota (h : e ≤ d) : Sample K e →ₗ[K] Full K d where
  toFun Z := Sum.elim (fun i => corner h (Z i)) (fun _ => 0)
  map_add' X Y := by funext i; cases i <;> simp
  map_smul' a X := by funext i; cases i <;> simp

@[simp] theorem iota_inl (h : e ≤ d) (Z : Sample K e) (i : Fin 8) :
    iota h Z (.inl i) = corner h (Z i) := rfl
@[simp] theorem iota_inr (h : e ≤ d) (Z : Sample K e) (i : Fin 8 ⊕ Fin 2) :
    iota h Z (.inr i) = 0 := rfl

theorem pair_iota (h : e ≤ d) (ξ : Full K d) (Z : Sample K e) :
    pair ξ (iota h Z) = pair (fun i => compress h (ξ (.inl i))) Z := by
  unfold pair Slots
  rw [Fintype.sum_sum_type]
  simp [trace_mul_corner]

end PersistentTrace.Counting
