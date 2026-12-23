module
public import Proof.FourierVerifyInteger
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

/-!
At every pivot the residual is the projection along the selected
original rows to the kernel of the selected coordinate readings.
The pivot minor stays nonsingular, even when the input matrix is
rectangular or rank deficient.
-/
set_option autoImplicit false
namespace PersistentTrace.RO.Pivot
noncomputable section
variable {S F I : Type} [Field F] [Fintype I]
variable {L : List (Row S F)} {r : Transform S F}

structure History (L : List (Row S F)) (r : Transform S F) (I : Type) [Fintype I] where
  row : I → Row S F
  col : I → S
  original : ∀ i, row i ∈ L
  cleared : ∀ u i, r u (col i) = 0
  combination : ∀ u, ∃ a : I → F, ∀ j, r u j = u j - ∑ i, a i * row i j
  regular : ∀ a : I → F, (∀ j, ∑ i, a i * row i (col j) = 0) → a = 0

namespace History

def initial (L : List (Row S F)) : History L LinearMap.id Empty where
  row := Empty.elim
  col := Empty.elim
  original i := Empty.elim i
  cleared _ i := Empty.elim i
  combination _ := ⟨0, by simp⟩
  regular a _ := funext fun i => Empty.elim i

variable (H : History L r I)
def minor : Matrix I I F := Matrix.of fun i j => H.row i (H.col j)

theorem invertible [DecidableEq I] : H.minor.det ≠ 0 := by
  apply IsUnit.ne_zero
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.vecMul_injective_iff_isUnit.mp
  intro a b e
  apply sub_eq_zero.mp
  apply H.regular
  intro j
  have he := congrFun e j
  change (∑ i, a i * H.row i (H.col j)) = ∑ i, b i * H.row i (H.col j) at he
  simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, he, sub_self]

theorem next_regular (v : Row S F) (j : S) (hv : r v j ≠ 0)
    (a : Option I → F)
    (ha : ∀ k : Option I, ∑ i, a i * (i.elim v H.row) (k.elim j H.col) = 0) :
    a = 0 := by
  obtain ⟨b,hb⟩ := H.combination v
  have hc : (fun i => a (some i) + a none * b i) = 0 := by
    apply H.regular
    intro k
    have hk := ha (some k)
    rw [Fintype.sum_option] at hk
    have he := (sub_eq_zero.mp ((hb (H.col k)).symm.trans (H.cleared v _)))
    simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, ← he]
    rw [add_comm]
    exact hk
  have hx (i : I) : a (some i) = -(a none * b i) :=
    eq_neg_of_add_eq_zero_left (congrFun hc i)
  have h0 : a none = 0 := by
    suffices h : a none * r v j = 0 from (mul_eq_zero.mp h).resolve_right hv
    have hk := ha none
    rw [Fintype.sum_option] at hk
    change a none * v j + ∑ i, a (some i) * H.row i j = 0 at hk
    simp only [hx, neg_mul, mul_assoc, Finset.sum_neg_distrib, ← Finset.mul_sum] at hk
    rw [hb, mul_sub, sub_eq_add_neg]
    exact hk
  funext i
  cases i with
  | none => exact h0
  | some i => simp [hx, h0]

def next (v : Row S F) (j : S) (hm : v ∈ L) (hv : r v j ≠ 0) :
    History L ((erase j (r v)).comp r) (Option I) where
  row i := i.elim v H.row
  col i := i.elim j H.col
  original i := by cases i; exact hm; exact H.original _
  cleared u i := by
    cases i
    · simp [erase_apply, inv_mul_cancel₀ hv]
    · simp [erase_apply, H.cleared]
  combination u := by
    obtain ⟨a,ha⟩ := H.combination u
    obtain ⟨b,hb⟩ := H.combination v
    let c := r u j * (r v j)⁻¹
    refine ⟨fun i => i.elim c (fun k => a k - c * b k), ?_⟩
    intro k
    rw [Fintype.sum_option]
    change erase j (r v) (r u) k = u k - (c * v k + ∑ i, (a i - c * b i) * H.row i k)
    rw [erase_apply, Pi.sub_apply, smul_smul, Pi.smul_apply, smul_eq_mul]
    change r u k - c * r v k = _
    simp only [ha, hb, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
    ring
  regular := H.next_regular v j hv
end History
end
end PersistentTrace.RO.Pivot
