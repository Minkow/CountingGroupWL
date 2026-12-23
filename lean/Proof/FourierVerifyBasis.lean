module
public import Proof.BooleanProof
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

@[expose] public section

/-!
A column-by-column rank test. The residual map is used only to choose
pivots. The output consists of original candidates, so a row is never
replaced by a linear combination before it enters the next layer.
-/
set_option autoImplicit false
namespace PersistentTrace.RO.Pivot

variable {S F : Type} [Field F]

abbrev Row (S F : Type) := S → F
abbrev Transform (S F : Type) [Field F] := Row S F →ₗ[F] Row S F

/-- Eliminate coordinate i with pivot row v. -/
def erase (i : S) (v : Row S F) : Transform S F :=
  LinearMap.id - (LinearMap.proj i).smulRight ((v i)⁻¹ • v)

theorem erase_apply (i : S) (u v : Row S F) :
    erase i v u = u - u i • ((v i)⁻¹ • v) := rfl

theorem erase_pivot (i : S) {v : Row S F} (hv : v i ≠ 0) : erase i v v = 0 := by
  rw [erase_apply, smul_smul, mul_inv_cancel₀ hv, one_smul, sub_self]

variable [DecidableEq F]

/-- Only a field equality test and a list of coordinates are needed.
A nonzero pivot in a column removes that column for all future rows. -/
def select (L : List (Row S F)) (r : Transform S F) : List S → List (Row S F)
  | [] => []
  | i :: l =>
    match L.find? (fun u => decide (r u i ≠ 0)) with
    | none => select L r l
    | some v => v :: select L ((erase i (r v)).comp r) l

theorem subset (L : List (Row S F)) (r : Transform S F) (l : List S) :
    ∀ v ∈ select L r l, v ∈ L := by
  induction l generalizing r with
  | nil => simp [select]
  | cons i l ih =>
    rw [select]
    split
    · exact ih _
    · rename_i v h
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact List.mem_of_find?_eq_some h
      · exact ih _ _ hu

theorem length (L : List (Row S F)) (r : Transform S F) (l : List S) :
    (select L r l).length ≤ l.length := by
  induction l generalizing r with
  | nil => simp [select]
  | cons i l ih =>
    rw [select, List.length_cons]
    split
    · exact (ih _).trans (Nat.le_succ _)
    · exact Nat.succ_le_succ (ih _)

/-- A selected basis spans every residual candidate. -/
theorem spanning (L : List (Row S F)) (M : Submodule F (Row S F))
    (r : Transform S F) (l : List S)
    (hr : ∀ u ∈ L, ∀ j ∉ l, r u j = 0)
    (hm : ∀ v ∈ select L r l, r v ∈ M) : ∀ u ∈ L, r u ∈ M := by
  induction l generalizing r with
  | nil =>
    intro u hu
    have he : r u = 0 := funext fun j => hr u hu j (by simp)
    rw [he]
    exact M.zero_mem
  | cons i l ih =>
    rw [select] at hm
    split at hm
    · rename_i h
      apply ih r _ hm
      intro u hu j hj
      by_cases e : j = i
      · subst j
        simpa using List.find?_eq_none.mp h u hu
      exact hr u hu j (by simp [e, hj])
    · rename_i v h
      have hv : v ∈ L := List.mem_of_find?_eq_some h
      have hi : r v i ≠ 0 := by simpa using List.find?_some h
      let t := (erase i (r v)).comp r
      have hvM : r v ∈ M := hm _ (List.mem_cons_self)
      have ht : ∀ u ∈ L, ∀ j ∉ l, t u j = 0 := by
        intro u hu j hj
        by_cases e : j = i
        · subst j
          simp [t, erase_apply, inv_mul_cancel₀ hi]
        have hj' : j ∉ i :: l := by simp [e, hj]
        simp [t, erase_apply, hr u hu j hj', hr v hv j hj']
      have htM : ∀ u ∈ select L t l, t u ∈ M := by
        intro u hu
        change erase i (r v) (r u) ∈ M
        rw [erase_apply]
        exact M.sub_mem (hm _ (List.mem_cons_of_mem _ hu))
          (M.smul_mem _ (M.smul_mem _ hvM))
      intro u hu
      have ha := ih t ht htM u hu
      change erase i (r v) (r u) ∈ M at ha
      rw [erase_apply] at ha
      simpa using M.add_mem ha (M.smul_mem (r u i) (M.smul_mem ((r v i)⁻¹) hvM))

/-- No leading row is in the span of the subsequent selected rows:
projection along that pivot is injective on their span. -/
theorem independent (L : List (Row S F)) (r : Transform S F) (l : List S) :
    (select L r l).Nodup ∧ LinearIndepOn F r {v | v ∈ select L r l} := by
  induction l generalizing r with
  | nil => simp [select, linearIndepOn_empty]
  | cons i l ih =>
    rw [select]
    split
    · exact ih _
    · rename_i v h
      have hi : r v i ≠ 0 := by simpa using List.find?_some h
      let t := erase i (r v)
      let s : Set (Row S F) := {u | u ∈ select L (t.comp r) l}
      obtain ⟨hn, hi'⟩ := ih (t.comp r)
      have hli : LinearIndepOn F (t ∘ r) s := hi'
      have hd : Disjoint (Submodule.span F (r '' s)) (LinearMap.ker t) := by
        rw [Set.image_eq_range]
        exact Submodule.range_ker_disjoint (v := fun u : s => r u) hli
      have hs : r v ∉ Submodule.span F (r '' s) := by
        intro hr
        have hv := Submodule.disjoint_def.mp hd _ hr (LinearMap.mem_ker.mpr (erase_pivot i hi))
        exact hi (congrFun hv i)
      have hvs : v ∉ s := fun hv => hs (Submodule.subset_span ⟨v, hv, rfl⟩)
      refine ⟨List.nodup_cons.mpr ⟨hvs, hn⟩, ?_⟩
      have he : {u | u ∈ v :: select L (t.comp r) l} = insert v s := by
        ext u
        exact List.mem_cons
      rw [he]
      exact (hli.of_comp t).insert hs

variable (L : List (Row S F)) (l : List S)

/-- Elimination starts with the identity transformation. -/
def basis : List (Row S F) := select L LinearMap.id l

theorem basis_test (hl : ∀ i, i ∈ l) (f : Row S F →ₗ[F] F) :
    (∀ u ∈ basis L l, f u = 0) ↔ ∀ u ∈ L, f u = 0 := by
  constructor
  · intro h
    exact spanning L (LinearMap.ker f) LinearMap.id l
      (fun _ _ j hj => False.elim (hj (hl j))) h
  · exact fun h u hu => h _ (subset L LinearMap.id l u hu)

theorem basis_span (hl : ∀ i, i ∈ l) :
    Submodule.span F {u | u ∈ basis L l} = Submodule.span F {u | u ∈ L} := by
  apply le_antisymm
  · exact Submodule.span_mono fun u hu => subset L LinearMap.id l u hu
  apply Submodule.span_le.mpr
  exact fun u hu => spanning L _ LinearMap.id l (fun _ _ j hj => False.elim (hj (hl j)))
    (fun _ hv => Submodule.subset_span hv) u hu
end PersistentTrace.RO.Pivot
