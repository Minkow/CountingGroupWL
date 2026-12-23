module
public import Proof.GroupCost

@[expose] public section

/-!
# Turning the second shear into row and column constraints

The row equations are tested on pure P inputs. The remaining common
coordinates are determined by vectors with `p = p₀(x)`. On private
copies, the output-check coordinate `(b,true)` is omitted since this
whole copy lies in the kernel of `read A`. Its vacant slot is represented
by the vacuous equation zero equals zero.
-/
noncomputable section
set_option autoImplicit false
namespace PersistentTrace.Encoding.Pattern
open Module Matrix
open scoped Classical
variable {K n t : Type} [Field K] [Fintype n] [DecidableEq t] [Fintype t]
local notation "M" => Matrix n n K
local notation "P" => t → Matrix n n K
variable (A : t → Matrix n n K) (b : t)

section
variable [DecidableEq n]
omit [Fintype t] [DecidableEq t] in
theorem rows_iff (f g : Dual K (Vec K n)) (U : M) :
    Uᵀ *ᵥ asRow f = asRow g ↔ ∀ v, f (U *ᵥ v) = g v := by
  have e (v : Vec K n) : (Uᵀ *ᵥ asRow f) ⬝ᵥ v = f (U *ᵥ v) := by
    rw [mulVec_transpose, ← dotProduct_mulVec, dotProduct_comm, row_apply]
  constructor
  · intro h v
    rw [← e v, h, dotProduct_comm, row_apply]
  · intro h
    funext i
    rw [← dotProduct_single_one (Uᵀ *ᵥ asRow f) i, e, h]
    rfl

def commonRead (x y : V A b) (k : Block t) : Vec K n × Vec K n :=
  (asRow (x.1.comp (q k)), asRow (x.1.comp (p k) - y.1.comp (p k)))

theorem read_row (U : P) (E : M) (x y : V A b) (k : Block t) :
    (U k.1)ᵀ *ᵥ (commonRead A b x y k).1 = (commonRead A b x y k).2 ↔
      ∀ v, (shift A b U E x).1 (p k v) = y.1 (p k v) := by
  unfold commonRead
  rw [rows_iff]
  apply forall_congr'
  intro v
  have e : inc A b U E (p k v) = q k (U k.1 *ᵥ v) := by
    rw [inc_apply, p_apply]
    simp [q_apply]
  rw [shift_X, e, LinearMap.comp_apply, LinearMap.sub_apply,
    LinearMap.comp_apply, LinearMap.comp_apply]
  rw [eq_sub_iff_add_eq, sub_eq_iff_eq_add', eq_comm]

end

def commonConstant (E : M) (x y : V A b) : Prop :=
  ∀ w : Ambient K n t, w.2.2.1 = p₀ A w.2.1 →
    x.1 w - x.1 (putQ (sigma b (E *ᵥ w.2.1))) = y.1 w

theorem common_ext (U : P) (E : M) (x y : V A b) :
    (shift A b U E x).1 = y.1 ↔
    commonConstant A b E x y ∧ (∀ k v, (shift A b U E x).1 (p k v) = y.1 (p k v)) := by
  constructor
  · intro e
    refine ⟨?_, fun k v => LinearMap.congr_fun e (p k v)⟩
    intro w hw
    have h := LinearMap.congr_fun e w
    rw [shift_X, inc_apply, hw, sub_self, map_zero, zero_add] at h
    exact h
  · rintro ⟨h,hp⟩
    apply LinearMap.ext
    intro w
    let v := w.2.2.1 - p₀ A w.2.1
    let z := w - putP v
    have hz : z.2.2.1 = p₀ A z.2.1 := by simp [z, v]
    have e : (shift A b U E x).1 z = y.1 z := by
      rw [shift_X, inc_apply, hz, sub_self, map_zero, zero_add]
      exact h z hz
    have hs : w = z + ∑ k, p k (v k) := by
      change w = z + ∑ k, putP (Pi.single k (v k))
      rw [← map_sum, Finset.univ_sum_single]
      exact (sub_add_cancel _ _).symm
    rw [hs, map_add, e, map_sum, map_add, map_sum]
    simp only [hp]

theorem check_shape (w : At A b (outName b)) :
    w.val.2.2.1 = 0 ∧ read A w.val.2.2.2 = 0 := by
  have h : w.val ∈ check A := w.property
  obtain ⟨_,⟨x,rfl⟩,_,⟨u,hu,rfl⟩,hw⟩ := Submodule.mem_sup.mp h
  change read A u = 0 at hu
  rw [← hw]
  simp [hu]

theorem read_unique {u v : Blocks K n t} (hu : read A u = 0) (hv : read A v = 0)
    (he : ∀ j, j ≠ (b,true) → u j = v j) : u = v := by
  let w : Blocks K n t := u - v
  have hh : w = sigma b (- w (b,true)) := by
    funext j
    by_cases hj : j = (b,true)
    · subst j
      simp [sigma]
    · simp [w, sigma, Pi.single_eq_of_ne hj, he j hj]
  have e : read A w = 0 := by simp [w, hu, hv]
  rw [hh, read_sigma, neg_eq_zero] at e
  exact sub_eq_zero.mp (show w = 0 by rw [hh, e, neg_zero, map_zero])

def privateConstant (x y : V A b) : Prop :=
  ∀ i : Name b, (x.2.1 i).val.1 = (y.2.1 i).val.1 ∧
    (x.2.1 i).val.2.1 = (y.2.1 i).val.2.1 ∧
    (x.2.1 i).val.2.2.1 = (y.2.1 i).val.2.2.1

def privateRead (E : M) (x y : V A b) (i : Name b) (k : Block t) :
    Vec K n × Vec K n :=
  if i = outName b ∧ k = (b,true) then (0,0)
  else
    let w := (x.2.1 i).val
    (p₀ A w.2.1 k - w.2.2.1 k,
     w.2.2.2 k + sigma b (E *ᵥ w.2.1) k - (y.2.1 i).val.2.2.2 k)

theorem private_column (E : M) (x y : V A b) :
    (privateRead A b E x y (outName b) (b,false)).1 = column A b x := by
  simp [privateRead, (check_shape A b (x.2.1 (outName b))).1]
  rfl

theorem private_one (U : P) (E : M) (x y : V A b) (i : Name b) (k : Block t) :
    U k.1 *ᵥ (privateRead A b E x y i k).1 = (privateRead A b E x y i k).2 ↔
      (¬(i = outName b ∧ k = (b,true)) →
        ((shift A b U E x).2.1 i).val.2.2.2 k = (y.2.1 i).val.2.2.2 k) := by
  by_cases h : i = outName b ∧ k = (b,true)
  · simp [privateRead, h]
  rw [imp_iff_right h, privateRead, ite_eq_right h, shift_F, inc_apply]
  let w := (x.2.1 i).val
  have e : sigma b (blockMatrix A b U E i *ᵥ w.2.1) k = sigma b (E *ᵥ w.2.1) k := by
    by_cases hi : i = outName b
    · have hk : k ≠ (b,true) := fun h' => h ⟨hi,h'⟩
      simp [sigma, Pi.single_eq_of_ne hk]
    · rw [blockMatrix, ite_eq_right hi]
  change U k.1 *ᵥ (p₀ A w.2.1 k - w.2.2.1 k) =
    w.2.2.2 k + sigma b (E *ᵥ w.2.1) k - (y.2.1 i).val.2.2.2 k ↔
    w.2.2.2 k + (R U (w.2.2.1 - p₀ A w.2.1) k +
      sigma b (blockMatrix A b U E i *ᵥ w.2.1) k) = (y.2.1 i).val.2.2.2 k
  rw [e, R_apply, Pi.sub_apply, ← neg_sub, mulVec_neg, eq_sub_iff_add_eq]
  constructor
  · intro he
    rw [add_comm (U k.1 *ᵥ _), ← add_assoc, ← he]
    abel
  · intro he
    rw [← he]
    abel

theorem private_ext (U : P) (E : M) (x y : V A b) :
    (shift A b U E x).2.1 = y.2.1 ↔
    privateConstant A b x y ∧ (∀ i k,
      U k.1 *ᵥ (privateRead A b E x y i k).1 = (privateRead A b E x y i k).2) := by
  have hz (i : Name b) :
      ((shift A b U E x).2.1 i).val.1 = (x.2.1 i).val.1 ∧
      ((shift A b U E x).2.1 i).val.2.1 = (x.2.1 i).val.2.1 ∧
      ((shift A b U E x).2.1 i).val.2.2.1 = (x.2.1 i).val.2.2.1 := by
    rw [shift_F, inc_apply]
    simp
  constructor
  · intro e
    constructor
    · intro i
      have h := hz i
      rw [e] at h
      exact ⟨h.1.symm,h.2.1.symm,h.2.2.symm⟩
    · intro i k
      rw [private_one, e]
      exact fun _ => rfl
  · rintro ⟨h,hq⟩
    funext i
    apply Subtype.ext
    refine Prod.ext ((hz i).1.trans (h i).1) (Prod.ext ((hz i).2.1.trans (h i).2.1)
      (Prod.ext ((hz i).2.2.trans (h i).2.2) ?_))
    by_cases hi : i = outName b
    · subst i
      exact read_unique A b (check_shape A b _).2 (check_shape A b _).2
        (fun j hj => (private_one A b U E x y _ j).mp (hq _ j) fun h => hj h.2)
    · funext j
      exact (private_one A b U E x y i j).mp (hq i j) fun h => hi h.1

variable [DecidableEq n]
theorem shift_ext (U : P) (E : M) (x y : V A b) :
    shift A b U E x = y ↔
    (commonConstant A b E x y ∧ privateConstant A b x y ∧ x.2.2 = y.2.2) ∧
    (∀ k : Block t, (U k.1)ᵀ *ᵥ (commonRead A b x y k).1 = (commonRead A b x y k).2) ∧
    (∀ i (k : Block t), U k.1 *ᵥ (privateRead A b E x y i k).1 =
      (privateRead A b E x y i k).2) := by
  rw [Prod.ext_iff, Prod.ext_iff (x := (shift A b U E x).2), common_ext, private_ext, shift_H]
  simp only [read_row A b U E x y]
  exact ⟨fun ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩,h₅⟩ => ⟨⟨h₁,h₃,h₅⟩,h₂,h₄⟩,
    fun ⟨⟨h₁,h₃,h₅⟩,h₂,h₄⟩ => ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩,h₅⟩⟩

end PersistentTrace.Encoding.Pattern
