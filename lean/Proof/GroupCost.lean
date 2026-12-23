module
public import Proof.GroupShift
public import Proof.LocalMarking

@[expose] public section

/-!
# Single-element observations

A scalar reading of the increment is split into the common dual block,
one reading on each private subspace and the boundary row.  Each P or Q
input contributes at most two rank-one coefficients per parameter.
-/
noncomputable section
set_option autoImplicit false
namespace PersistentTrace.Encoding.Pattern
open Module Matrix
variable {K n t : Type} [Field K] [Fintype n] [Fintype t]
local notation "M" => Matrix n n K
local notation "P" => t → Matrix n n K

def Expense (m : ℕ) (f : P → K) : Prop :=
  ∃ ξ : P, cost ξ ≤ m ∧ ∀ U, f U = pair ξ U

namespace Expense
variable {f g : (t → Matrix n n K) → K} {a d : ℕ}
theorem mono (h : Expense a f) (hle : a ≤ d) : Expense d f := by
  obtain ⟨ξ,hξ,e⟩ := h
  exact ⟨ξ,hξ.trans hle,e⟩
theorem add (h : Expense a f) (k : Expense d g) :
    Expense (a+d) (fun U => f U + g U) := by
  obtain ⟨ξ,hξ,e⟩ := h
  obtain ⟨η,hη,p⟩ := k
  exact ⟨ξ+η,(cost_add ξ η).trans (Nat.add_le_add hξ hη),
    fun U => by simp only [e,p,pair_add_left]⟩
theorem sub (h : Expense a f) (k : Expense d g) :
    Expense (a+d) (fun U => f U - g U) := by
  obtain ⟨ξ,hξ,e⟩ := h
  obtain ⟨η,hη,p⟩ := k
  exact ⟨ξ-η,(cost_sub ξ η).trans (Nat.add_le_add hξ hη),
    fun U => by simp only [e,p,pair_sub_left]⟩
theorem sum {I : Type} (s : Finset I) (w : I → P → K) (h : ∀ i, Expense a (w i)) :
    Expense (s.card * a) (fun U => ∑ i ∈ s, w i U) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | @insert i s hi ih =>
    simp only [Finset.card_insert_of_notMem hi, Nat.succ_mul, Finset.sum_insert hi,
      Nat.add_comm (s.card * a) a]
    exact (h i).add ih
end Expense

section Decomposition
variable {X Y : Type} [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]

theorem dual_prod (φ : Dual K (X × Y)) (z : X × Y) :
    φ z = (φ.comp (LinearMap.inl K X Y)) z.1 +
      (φ.comp (LinearMap.inr K X Y)) z.2 := by
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ← map_add]
  simp

theorem dual_pi {I : Type} [DecidableEq I] [Fintype I] {M' : I → Type}
    [∀ i, AddCommGroup (M' i)] [∀ i, Module K (M' i)]
    (φ : Dual K (∀ i, M' i)) (z : ∀ i, M' i) :
    φ z = ∑ i, (φ.comp (LinearMap.single K M' i)) (z i) := by
  simp only [LinearMap.comp_apply, LinearMap.single_apply, ← map_sum, Finset.univ_sum_single]
end Decomposition

variable [DecidableEq n] [DecidableEq t]
omit [DecidableEq t] in
theorem boundary_expense (A : P) (φ : Dual K (Vec K n)) (x : Vec K n) :
    Expense 2 (fun U => φ (boundary A U *ᵥ x)) := by
  refine ⟨delta A (vecMulVec x (asRow φ)), (delta_upper _ _).trans ?_, ?_⟩
  · exact Nat.mul_le_mul_left 2 (rank_vecMulVec_le _ _)
  · intro U
    rw [adjoint, outer_trace]

theorem R_expense (φ : Dual K (Blocks K n t)) (v : Blocks K n t) :
    Expense 2 (fun U => φ (R U v)) := by
  let f (i : Block t) := φ.comp (LinearMap.single K (fun _ => Vec K n) i)
  let C (i : Block t) := vecMulVec (v i) (asRow (f i))
  refine ⟨fun i => C (i,true) + C (i,false), cost_le.mpr ?_, ?_⟩
  · intro i
    exact (radd _ _).trans (Nat.add_le_add (rank_vecMulVec_le _ _) (rank_vecMulVec_le _ _))
  · intro U
    dsimp only
    rw [dual_pi φ (R U v), Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Fintype.sum_bool, R_apply, add_mul, trace_add, C, outer_trace]
    rfl

variable (A : t → Matrix n n K) (b : t)

theorem inc_expense (φ : Dual K (Ambient K n t)) (w : Ambient K n t) :
    Expense 6 (fun U => φ (inc A b U (boundary A U) w)) := by
  let ψ := φ.comp putQ
  have hr := R_expense ψ w.2.2.1
  have hp := R_expense ψ (p₀ A w.2.1)
  have he := boundary_expense A (ψ.comp (sigma b)) w.2.1
  simp only [inc_apply, map_sub, map_add]
  exact (hr.sub hp).add he

theorem common_expense (φ : Dual K (Dual K (Ambient K n t))) (x : V A b) :
    Expense 6 (fun U => φ (orbitInc A b x U).1) := by
  obtain ⟨w,rfl⟩ := (evalEquiv K (Ambient K n t)).surjective φ
  exact inc_expense A b x.1 w

theorem private_expense (i : Name b) (φ : Dual K (At A b i)) (x : V A b) :
    Expense 6 (fun U => φ ((orbitInc A b x U).2.1 i)) := by
  obtain ⟨ψ,e⟩ := LinearMap.exists_extend φ
  rw [← e]
  change Expense 6 (fun U => ψ ((-privateInc A b U (boundary A U) i (x.2.1 i)).val))
  simp only [Submodule.coe_neg, privateInc_val, blockMatrix_boundary, map_neg]
  exact inc_expense A b (-ψ) (x.2.1 i).val

/-- Cost charged per marked group element. -/
def B₀ (t : Type) [Fintype t] := 6 * (1 + (11 * Fintype.card t + 3)) + 2

theorem orbitInc_bounded (x : V A b) :
    Bounded (6 * (1 + (11 * Fintype.card t + 3))) (orbitInc A b x) := by
  classical
  intro φ
  let φx := φ.comp (LinearMap.inl K _ _)
  let φp := (φ.comp (LinearMap.inr K _ _)).comp (LinearMap.inl K _ _)
  let φh := (φ.comp (LinearMap.inr K _ _)).comp (LinearMap.inr K _ _)
  let f (i : Name b) := φp.comp (LinearMap.single K (fun j => ↥(At A b j)) i)
  have he (U : P) : φ (orbitInc A b x U) =
      φx (orbitInc A b x U).1 + ∑ i, f i ((orbitInc A b x U).2.1 i) := by
    rw [dual_prod φ, dual_prod (φ.comp (LinearMap.inr K _ _))]
    have hz : φh (orbitInc A b x U).2.2 = 0 := map_zero φh
    rw [hz, add_zero, dual_pi φp]
  have h := Expense.sum Finset.univ
    (fun i U => f i ((orbitInc A b x U).2.1 i)) (fun i => private_expense A b i (f i) x)
  have hp := (common_expense A b φx x).add h
  simp_rw [he]
  exact hp.mono (by rw [Finset.card_univ, card_name b]; omega)

omit [DecidableEq n] in
def obsRow (x : V A b) : (t → M) →ₗ[K] Dual K (Vec K n) where
  toFun U := (ell A b x).comp (boundary A U).mulVecLin
  map_add' U V := by
    apply LinearMap.ext
    intro w
    simp
  map_smul' a U := by
    apply LinearMap.ext
    intro w
    simp

def observe (x : V A b) := (orbitInc A b x).prod (obsRow A b x)

omit [DecidableEq n] in
theorem observe_invariant (U : P) (x : V A b) :
    observe A b (orbit A b U x) = observe A b x := by
  unfold observe
  rw [orbitInc_invariant]
  have hr : obsRow A b (orbit A b U x) = obsRow A b x := by
    apply LinearMap.ext
    intro W
    change (ell A b (shift A b U (boundary A U) x)).comp (boundary A W).mulVecLin = _
    rw [ell_invariant]
    rfl
  rw [hr]

omit [DecidableEq n] in
theorem observe_fixed (U U' : P) (x : V A b) (he : observe A b x U = observe A b x U') :
    orbit A b U x = orbit A b U' x := by
  have e : orbitInc A b x U = orbitInc A b x U' := congrArg Prod.fst he
  rw [orbit_apply, orbit_apply, e]

theorem obsRow_bounded (x : V A b) : Bounded 2 (obsRow A b x) := by
  intro φ
  obtain ⟨w,rfl⟩ := (evalEquiv K (Vec K n)).surjective φ
  exact boundary_expense A (ell A b x) w

theorem observe_bounded (x : V A b) : Bounded (B₀ t) (observe A b x) := by
  intro φ
  let φ₁ := φ.comp (LinearMap.inl K _ _)
  let φ₂ := φ.comp (LinearMap.inr K _ _)
  obtain ⟨ξ,hξ,eξ⟩ := orbitInc_bounded A b x φ₁
  obtain ⟨η,hη,eη⟩ := obsRow_bounded A b x φ₂
  refine ⟨ξ + η, (cost_add ξ η).trans (Nat.add_le_add hξ hη), ?_⟩
  intro U
  rw [dual_prod φ, pair_add_left]
  exact congrArg₂ (· + ·) (eξ U) (eη U)

variable (Y : Type) [AddCommGroup Y] [Module K Y]

def localData (i : n) : LocalData A i (B₀ t)
    (form A b Y (single i i 1) 0) (form A b Y (single i i 1) 1) where
  T := orbit A b
  O := observe A b
  ell := ell A b
  inv := observe_invariant A b
  fixed := observe_fixed A b
  read _ _ := rfl
  bound := observe_bounded A b
  agree U := orbit_agrees A b Y U (single i i 1)

theorem noIso [Finite K] [NeZero (2 : K)] (hK : Form.NaturalScalars K)
    (hA : Data (delta A) cost) (i : n) :
    IsEmpty ((form A b Y (single i i 1) 0).Point ≃*
      (form A b Y (single i i 1) 1).Point) :=
  ⟨fun f => (noniso hK Y hA b i).false f.symm⟩

end PersistentTrace.Encoding.Pattern
