module
public import Proof.GroupRead
public import Proof.CountSpec

@[expose] public section

/-! # Specifications for individual group images and the local subgroup -/
noncomputable section
set_option autoImplicit false
namespace PersistentTrace.Encoding.Pattern
open Module Matrix Counting.Spec
open scoped Classical
variable {K n t : Type} [Field K] [DecidableEq t] [Fintype t]
variable (Y : Type) [AddCommGroup Y] [Module K Y]

def Bobs (t : Type) [Fintype t] := 2 + 2 * (11 * Fintype.card t + 3)

section Point
variable [Fintype n] (A : t → Matrix n n K) (b : t) (E : Matrix n n K)

abbrev G (η : K) := (form A b Y E η).Point
def sizePerm (U : t → Matrix n n K) : G Y A b E 0 ≃ G Y A b E 1 :=
  pointMap (form A b Y E 0) (form A b Y E 1) (shift A b U E)

def columnSpace (U : t → Matrix n n K) : Submodule K (V A b) :=
  LinearMap.ker ((boundary A U - E).mulVecLin ∘ₗ column A b)

def stable (U : t → Matrix n n K) : Subgroup (G Y A b E 0) :=
  above (form A b Y E 0) (columnSpace A b E U)

theorem stable_mul (U : t → Matrix n n K) (x : G Y A b E 0) (hx : x ∈ stable Y A b E U)
    (y : G Y A b E 0) (hy : y ∈ stable Y A b E U) :
    sizePerm Y A b E U (x*y) = sizePerm Y A b E U x * sizePerm Y A b E U y :=
  pointMap_mul (column_agrees A b Y U E x.x y.x hx hy)
end Point

variable {d : ℕ} (A : t → Matrix (Fin d) (Fin d) K) (b : t)
    (E : Matrix (Fin d) (Fin d) K)
local notation "P" => t → Matrix (Fin d) (Fin d) K
local notation "Pair" => G Y A b E 0 × G Y A b E 1

section Elementary
variable {V' W' : Type} [AddCommGroup V'] [Module K V'] [AddCommGroup W'] [Module K W']

theorem point_eq_iff {r s : Form K V' W'} (L : V' ≃ₗ[K] V') (x : r.Point) (y : s.Point) :
    pointMap r s L x = y ↔ x.c = y.c ∧ L x.x = y.x :=
  ⟨fun h => ⟨congrArg Form.Point.c h, congrArg Form.Point.x h⟩,
    fun h => Form.Point.ext h.2 h.1⟩

variable {J : Type}
local notation "Test" => Vec K (Fin d) × Vec K (Fin d)
def mkSpec (ok : Prop) (r : Block t → Test) (c : J → Block t → Test) : Counting.Spec K t d where
  ok := ok
  rows i := Set.range (fun k => r (i,k))
  cols i := Set.range (fun h : J × Bool => c h.1 (i,h.2))

omit [DecidableEq t] [Fintype t] in
theorem mkSpec_iff (ok : Prop) (r : Block t → Test) (c : J → Block t → Test) (U : P) :
    (mkSpec ok r c).Holds U ↔ ok ∧
    (∀ k, (U k.1)ᵀ *ᵥ (r k).1 = (r k).2) ∧
    (∀ i k, U k.1 *ᵥ (c i k).1 = (c i k).2) := by
  constructor
  · rintro ⟨he,hr,hc⟩
    exact ⟨he, fun k => hr k.1 _ ⟨k.2,rfl⟩,
      fun j k => hc k.1 _ ⟨(j,k.2),rfl⟩⟩
  · rintro ⟨he,hr,hc⟩
    refine ⟨he, ?_, ?_⟩
    · rintro i _ ⟨k,rfl⟩
      exact hr (i,k)
    · rintro i _ ⟨⟨j,k⟩,rfl⟩
      exact hc j (i,k)
end Elementary

def spec (z : Pair) : Counting.Spec K t d :=
  mkSpec (z.1.c = z.2.c ∧ commonConstant A b E z.1.x z.2.x ∧
    privateConstant A b z.1.x z.2.x ∧ z.1.x.2.2 = z.2.x.2.2)
    (commonRead A b z.1.x z.2.x) (privateRead A b E z.1.x z.2.x)

theorem size_holds (z : Pair) (U : P) :
    sizePerm Y A b E U z.1 = z.2 ↔ (spec Y A b E z).Holds U := by
  rw [sizePerm, point_eq_iff, shift_ext, spec, mkSpec_iff, ← and_assoc]

theorem size_cost (z : Pair) : (spec Y A b E z).rho ≤ Bobs t := by
  apply (rho_le _ _).mpr
  intro i
  have hr : finrank K ((spec Y A b E z).rowSpan i) ≤ 2 := by
    unfold rowSpan spec mkSpec
    rw [← Set.range_comp]
    exact (finrank_range_le_card _).trans (by simp)
  have hc : finrank K ((spec Y A b E z).colSpan i) ≤ 2 * (11 * Fintype.card t + 3) := by
    unfold colSpan spec mkSpec
    rw [← Set.range_comp]
    exact (finrank_range_le_card _).trans (by rw [Fintype.card_prod, card_name, Fintype.card_bool,
      Nat.mul_comm])
  exact Nat.add_le_add hr hc

theorem size_column (z : Pair) : column A b z.1.x ∈ (spec Y A b E z).colSpan b := by
  apply Submodule.subset_span
  exact ⟨_, ⟨(outName b,false), rfl⟩, private_column A b E _ _⟩

theorem column_in_conj (S : Finset Pair) (z : Pair) (hz : z ∈ S) :
    column A b z.1.x ∈ (conj (spec Y A b E) S).colSpan b := by
  apply Submodule.subset_span
  refine ⟨_, Set.mem_iUnion₂.mpr ⟨z,hz,⟨(outName b,false),rfl⟩⟩, ?_⟩
  exact private_column A b E _ _

theorem size_local (S : Finset Pair) (U : P) (_hu : (conj (spec Y A b E) S).Holds U)
    (hz : ∀ x ∈ (conj (spec Y A b E) S).colSpan b, (boundary A U - E) *ᵥ x = 0) :
    ∃ H : Subgroup (G Y A b E 0), (∀ z ∈ S, z.1 ∈ H) ∧
      ∀ x ∈ H, ∀ y ∈ H, sizePerm Y A b E U (x*y) =
        sizePerm Y A b E U x * sizePerm Y A b E U y :=
  ⟨stable Y A b E U, fun z h => hz _ (column_in_conj Y A b E S z h), stable_mul Y A b E U⟩

end PersistentTrace.Encoding.Pattern
