module
public import Proof.GroupLinearTest

@[expose] public section

/-!
# Bounded table operations for the single-table test

A cyclic subgroup needs at most m powers. We compute a tag by
comparing rows of length m, padding the unused entries with the
identity. For the label test we saturate the named directions
under multiplication and inversion for m rounds.
-/
set_option autoImplicit false
namespace PersistentTrace.Encoding.Recognition
open scoped commutatorElement
variable {G I : Type} [Group G] [Fintype G] [DecidableEq G]

abbrev shortPow (c x : G) : Prop := ∃ r : Fin (Fintype.card G), c ^ r.val = x

omit [DecidableEq G] in
theorem shortPow_iff (c x : G) : shortPow c x ↔ ∃ r : ℕ, c ^ r = x := by
  refine ⟨fun ⟨r,h⟩ => ⟨r.val,h⟩, ?_⟩
  rintro ⟨r,rfl⟩
  refine ⟨⟨r % orderOf c, (Nat.mod_lt _ (orderOf_pos c)).trans_le (by rw [← Nat.card_eq_fintype_card]; exact orderOf_le_card)⟩, ?_⟩
  exact pow_mod_orderOf c r

abbrev shortJ (c x : G) : Prop := ∀ y : G, shortPow c ⁅x,y⁆

omit [DecidableEq G] in
theorem shortJ_iff (c x : G) : shortJ c x ↔ J c x := by
  simp only [shortJ, shortPow_iff, J, eq_comm]

abbrev shortDirection (c x : G) : Prop :=
  ∃ b : G, shortJ c b ∧ ∀ d, shortJ c d → ⁅x*b,d⁆ = 1

omit [DecidableEq G] in
theorem shortDirection_iff (c x : G) : shortDirection c x ↔ direction c x := by
  simp only [shortDirection, shortJ_iff, direction]

def rowWord (c x y : G) : G := if shortJ c y then ⁅x,y⁆ else 1

def rowWords (c : G) : Finset (G → G) :=
  (Finset.univ.filter (shortJ c)).image (rowWord c)

theorem word_count (c : G) : (rowWords c).card = rowCount c := by
  let pad : (Fib c → G) → (G → G) := fun v x =>
    if h : shortJ c x then v ⟨x,(shortJ_iff _ _).mp h⟩ else 1
  have hinj : Function.Injective pad := by
    intro v w h
    funext x
    have e := congrFun h x.val
    have hx : shortJ c x.val := (shortJ_iff _ _).mpr x.property
    dsimp only [pad] at e
    rw [dite_eq_left hx, dite_eq_left hx] at e
    exact e
  have hrow (a : Fib c) : pad (row c a) = rowWord c a.val := by
    funext z
    by_cases h : shortJ c z <;> simp [pad, h, rowWord, row]
  have eq : (rowWords c : Set (G → G)) = pad '' Set.range (row c) := by
    ext v
    constructor
    · intro hv
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
      let a : Fib c := ⟨x,(shortJ_iff _ _).mp (Finset.mem_filter.mp hx).2⟩
      exact ⟨row c a, ⟨a,rfl⟩, hrow a⟩
    · rintro ⟨_,⟨a,rfl⟩,rfl⟩
      exact Finset.mem_image.mpr ⟨a.val, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (shortJ_iff _ _).mpr a.property⟩, (hrow a).symm⟩
  rw [← Set.ncard_coe_finset, eq, Set.ncard_image_of_injective _ hinj, rowCount,
    Nat.card_coe_set_eq]

omit [Fintype G] in
def expand (s : Finset G) : Finset G :=
  insert 1 ((s ∪ s.image Inv.inv) ∪ ((s ×ˢ s).image fun z => z.1*z.2))

def scan (s : Finset G) : ℕ → Finset G
  | 0 => s
  | k + 1 => expand (scan s k)

section Growth
omit [Fintype G]
theorem expand_iff {s : Finset G} {a : G} :
    a ∈ expand s ↔ a = 1 ∨ (a ∈ s ∨ ∃ b ∈ s, b⁻¹ = a) ∨
      ∃ b c, (b ∈ s ∧ c ∈ s) ∧ b*c = a := by
  simp only [expand, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
    Prod.exists, Finset.mem_product]

theorem subset_expand (s : Finset G) : s ⊆ expand s :=
  fun _ h => expand_iff.mpr (.inr (.inl (.inl h)))

theorem subset_scan (s : Finset G) (k : ℕ) : s ⊆ scan s k := by
  induction k with
  | zero => exact Finset.Subset.refl _
  | succ k ih => exact ih.trans (subset_expand _)

theorem in_closure {s : Finset G} {k : ℕ} {a : G} (ha : a ∈ scan s k) :
    a ∈ Subgroup.closure (s : Set G) := by
  induction k generalizing a with
  | zero => exact Subgroup.subset_closure ha
  | succ k ih =>
    rcases expand_iff.mp ha with rfl | (h | ⟨b,h,rfl⟩) | ⟨b,c,⟨hb,hc⟩,rfl⟩
    · exact Subgroup.one_mem _
    · exact ih h
    · exact Subgroup.inv_mem _ (ih h)
    · exact Subgroup.mul_mem _ (ih hb) (ih hc)

theorem complete_of_stable {s : Finset G} {k : ℕ}
    (he : expand (scan s k) ⊆ scan s k) :
    ∀ a ∈ Subgroup.closure (s : Set G), a ∈ scan s k := by
  intro a ha
  induction ha using Subgroup.closure_induction with
  | mem x hx => exact subset_scan s k hx
  | one => exact he (expand_iff.mpr (.inl rfl))
  | mul x y _ _ hx hy => exact he (expand_iff.mpr (.inr (.inr ⟨x,y,⟨hx,hy⟩,rfl⟩)))
  | inv x _ hx => exact he (expand_iff.mpr (.inr (.inl (.inr ⟨x,hx,rfl⟩))))

theorem scan_growth (s : Finset G) (k : ℕ) :
    (∀ a ∈ Subgroup.closure (s : Set G), a ∈ scan s k) ∨ k ≤ (scan s k).card := by
  induction k with
  | zero => exact Or.inr (Nat.zero_le _)
  | succ k ih =>
    rcases ih with h | h
    · exact Or.inl (fun a ha => subset_expand _ (h _ ha))
    by_cases he : expand (scan s k) ⊆ scan s k
    · exact Or.inl (fun a ha => subset_expand _ (complete_of_stable he a ha))
    · exact Or.inr (Nat.succ_le_of_lt
        (h.trans_lt (Finset.card_lt_card ⟨subset_expand _,he⟩)))
end Growth

theorem scan_iff (s : Finset G) (a : G) :
    a ∈ scan s (Fintype.card G) ↔ a ∈ Subgroup.closure (s : Set G) := by
  refine ⟨in_closure,fun h => ?_⟩
  rcases scan_growth s (Fintype.card G) with e | e
  · exact e a h
  · rw [Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) e)]
    exact Finset.mem_univ _

variable [Fintype I]
abbrev shortLabel (c : I → G) (a : G) : Prop :=
  ∀ b : G, ⁅a,b⁆ ∈ scan (Finset.univ.image c) (Fintype.card G)

theorem shortLabel_iff (c : I → G) (a : G) : shortLabel c a ↔ labelDir c a := by
  simp only [shortLabel, labelDir, scan_iff, Finset.coe_image, Finset.coe_univ,
    Set.image_univ]

abbrev shortCandidate (p j : ℕ) (a : G) : Prop :=
  (∀ b : G, b*a = a*b) ∧ a ≠ 1 ∧ (rowWords a).card = p^(2*j)

theorem shortCandidate_iff (p j : ℕ) (a : G) :
    shortCandidate p j a ↔ candidate p j a := by
  rw [candidate, Subgroup.mem_center_iff, shortCandidate, word_count]

abbrev shortValid (p : ℕ) (tag : I → ℕ) (f : I) (c : I → G) : Prop :=
  (∀ i, shortCandidate p (tag i) (c i)) ∧
  (∀ i d, shortCandidate p (tag i) d → shortPow (c i) d) ∧
  ∀ a, shortDirection (c f) a → (∀ i, shortDirection (c i) a) ∧ shortLabel c a

theorem shortValid_iff (p : ℕ) (tag : I → ℕ) (f : I) (c : I → G) :
    shortValid p tag f c ↔ valid p tag f c := by
  simp only [shortValid, valid, shortLabel_iff, shortDirection_iff, shortCandidate_iff,
    shortPow_iff]

def validTuples [DecidableEq I] (p : ℕ) (tag : I → ℕ) (f : I) : Finset (I → G) :=
  Finset.univ.filter (shortValid p tag f)

theorem tuple_bound [DecidableEq I] (p : ℕ) (tag : I → ℕ) (f : I) :
    (validTuples (G := G) p tag f).card ≤ Fintype.card G ^ Fintype.card I := by
  rw [← Fintype.card_fun]
  exact Finset.card_le_univ _

section Linear
open Module
variable (K : Type) [Field K] [DecidableEq I] (tag : I → ℕ) (f q t : I)

def rankGap {X : Type} [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    (U : I → Submodule K X) (S : Submodule K X) (q t : I) : Prop :=
  (matrixOf (base U S q)).rank < (matrixOf (augmented U S q t)).rank

def dataGap (D : G → Prop) (E : I → G → Prop) (S : G → Prop) : Prop :=
  rankGap K (fun i => restricted K D (E i)) (restricted K D S) q t

def compareRanks (c : I → G) : Prop :=
  dataGap K q t (shortDirection (c f)) (fun i => shortDirection (c i)) (shortLabel c)

theorem accepts_iff_comparison :
    accepts K tag f q t G ↔
      ∃ c ∈ validTuples (G := G) (Nat.card K) tag f, compareRanks K f q t c := by
  have h (u : G) : shortDirection u = direction u := funext fun a =>
    propext (shortDirection_iff u a)
  have e (c : I → G) : shortLabel c = labelDir c := funext fun a =>
    propext (shortLabel_iff c a)
  simp only [accepts, validTuples, Finset.mem_filter, Finset.mem_univ, true_and,
    shortValid_iff, compareRanks, h, e]
  simp only [dataGap, rankGap, gap_ranks]

omit [DecidableEq I] in
theorem comparison_size (c : I → G) :
    let V := coeff K (shortDirection (c f))
    let U := fun i => restricted K (shortDirection (c f)) (shortDirection (c i))
    let S := restricted K (shortDirection (c f)) (shortLabel c)
    finrank K (Module.End K V) ≤ Fintype.card G ^ 2 ∧
    finrank K (BaseRows U S q) ≤ (Fintype.card I + 2) * Fintype.card G ^ 2 ∧
    finrank K (BaseRows U S q × Equations (U t) (U q)) ≤
      (Fintype.card I + 3) * Fintype.card G ^ 2 := by
  intro V U S
  have e := coefficient_bounds K (shortDirection (c f))
  have h := row_bounds U S q t
  have he : finrank K V ^ 2 ≤ Fintype.card G ^ 2 := Nat.pow_le_pow_left e.1 2
  exact ⟨e.2, h.1.trans (Nat.mul_le_mul_left _ he), h.2.trans (Nat.mul_le_mul_left _ he)⟩

end Linear
end PersistentTrace.Encoding.Recognition
