module
public import Proof.PortDiffAlgebra

@[expose] public section

/-! Nilpotence and a matching witness on elementary abelian quotients.
For nilpotence we replace any nonzero string of differences by a nonzero
string of basis differences of the same length, then count repetitions. -/

noncomputable section
namespace PersistentTrace.Differences
set_option autoImplicit false
open Module Submodule
open scoped Classical

variable {p : ℕ} [hp : Fact p.Prime] {V I : Type} [AddCommGroup V] [Module (ZMod p) V]

private theorem basis_difference (β : Basis I (ZMod p) V) (v : V) (f : V → ZMod p)
    (h : diff v f ≠ 0) : ∃ i, diff (β i) f ≠ 0 := by
  by_contra! hn
  have all (w : V) : ∀ x, f (x + w) = f x := by
    have hw : w ∈ span (ZMod p) (Set.range β) := by rw [β.span_eq]; trivial
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨i,rfl⟩ := hw
      intro x
      exact sub_eq_zero.mp (congrFun (hn i) x)
    | zero => simp
    | add u v _ _ hu hv =>
      intro x
      rw [← add_assoc, hv, hu]
    | smul a w _ hw =>
      intro x
      have h' (n : ℕ) : f (x + n • w) = f x := by
        induction n with
        | zero => simp
        | succ n ih => rw [succ_nsmul, ← add_assoc, hw, ih]
      simpa only [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val] using h' a.val
  apply h
  funext x
  rw [diff_apply, all, sub_self, Pi.zero_apply]

private theorem basis_string (β : Basis I (ZMod p) V) (l : List V) (f : V → ZMod p)
    (h : iterate l f ≠ 0) : ∃ t : List I, t.length = l.length ∧ iterate (t.map β) f ≠ 0 := by
  induction l generalizing f with
  | nil => exact ⟨[],rfl,h⟩
  | cons v l ih =>
    rw [iterate_cons, ← diff_iterate] at h
    obtain ⟨i, hi⟩ := basis_difference β v _ h
    rw [diff_iterate] at hi
    obtain ⟨t, ht, ht'⟩ := ih _ hi
    exact ⟨i::t, by simp [ht], ht'⟩

/-- All differences past the last possible degree vanish on *every*
function on the target, even across distinct directions. -/
theorem nilpotent [FiniteDimensional (ZMod p) V] (l : List V) (f : V → ZMod p)
    (h : (p-1) * finrank (ZMod p) V < l.length) : iterate l f = 0 := by
  by_contra hn
  let β := finBasis (ZMod p) V
  obtain ⟨t,ht,hf⟩ := basis_string β l f hn
  have hm : ∃ i, p ≤ t.count i := by
    by_contra! hh
    have h₁ := Finset.sum_le_sum (s := t.toFinset) (f := fun i => t.count i)
      (g := fun _ => p-1) (fun i _ => Nat.le_sub_one_of_lt (hh i))
    rw [List.sum_toFinset_count_eq_length, Finset.sum_const, smul_eq_mul] at h₁
    have h₂ := Finset.card_le_univ t.toFinset
    rw [Fintype.card_fin] at h₂
    have h₃ := h₁.trans (Nat.mul_le_mul_right _ h₂)
    rw [ht, Nat.mul_comm] at h₃
    exact Nat.not_le_of_lt h h₃
  obtain ⟨i,hi⟩ := hm
  obtain ⟨t',he⟩ := (List.replicate_sublist_iff.mpr hi).exists_perm_append
  apply hf
  rw [iterate_perm (he.map β), List.map_append, List.map_replicate,
    iterate_append, p_differences, map_zero]

def deltaZero (K V : Type) [Zero V] [Zero K] [One K] (x : V) : K :=
  if x = 0 then 1 else 0

/-- The indicator becomes independent of the coordinates in s. -/
def freed (β : Basis I (ZMod p) V) (s : Finset I) (x : V) : ZMod p :=
  if ∀ j ∉ s, β.repr x j = 0 then 1 else 0

private theorem free_next [DecidableEq I] (β : Basis I (ZMod p) V) (s : Finset I) (i : I) (hi : i ∉ s) :
    iterate (List.replicate (p-1) (β i)) (freed β s) = freed β (insert i s) := by
  funext x
  rw [repeated_difference]
  have he (a : ZMod p) :
      freed β s (x + a • β i) = if a = -(β.repr x i) then freed β (insert i s) x else 0 := by
    have hcoord (j : I) : β.repr (x + a • β i) j =
        β.repr x j + a * (if i = j then 1 else 0) := by
      rw [map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, β.repr_self_apply, smul_eq_mul]
    have iff' : (∀ j ∉ s, β.repr (x + a • β i) j = 0) ↔
        a = -(β.repr x i) ∧ ∀ j ∉ insert i s, β.repr x j = 0 := by
      constructor
      · intro h
        have h₀ := h i hi
        rw [hcoord, ite_eq_left rfl, mul_one, add_comm, add_eq_zero_iff_eq_neg] at h₀
        refine ⟨h₀, ?_⟩
        intro j hj
        have hj' : i ≠ j := fun he => hj (he ▸ Finset.mem_insert_self _ _)
        have h' := h j (fun hjs => hj (Finset.mem_insert_of_mem hjs))
        simpa only [hcoord, ite_eq_right hj', mul_zero, add_zero] using h'
      · rintro ⟨ha,h⟩ j hj
        rw [hcoord]
        by_cases hij : i = j
        · subst j
          simp [ha]
        · rw [ite_eq_right hij, mul_zero, add_zero]
          exact h _ (by simp [Ne.symm hij, hj])
    unfold freed
    rw [iff']
    by_cases h : a = -(β.repr x i) <;> simp [h]
  simp_rw [he]
  rw [Fintype.sum_ite_eq']

theorem source_string [FiniteDimensional (ZMod p) V] :
    ∃ l : List V, l.length = (p-1) * finrank (ZMod p) V ∧
      iterate l (deltaZero (ZMod p) V) = 1 := by
  let β := finBasis (ZMod p) V
  have aux (s : Finset (Fin (finrank (ZMod p) V))) :
      ∃ l : List V, l.length = (p-1) * s.card ∧ iterate l (deltaZero (ZMod p) V) = freed β s := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨[],by simp,?_⟩
      funext x
      have hz : (∀ i, β.repr x i = 0) ↔ x = 0 := by
        rw [← β.repr.injective.eq_iff, map_zero, Finsupp.ext_iff]
        simp
      simp [deltaZero, freed, hz]
    | @insert i s hi ih =>
      obtain ⟨l,hl,hw⟩ := ih
      refine ⟨l ++ List.replicate (p-1) (β i), ?_, ?_⟩
      · rw [List.length_append, List.length_replicate, hl,
          Finset.card_insert_of_notMem hi, Nat.mul_succ]
      · rw [iterate_append, hw, free_next β s i hi]
  obtain ⟨l,hl,hw⟩ := aux Finset.univ
  refine ⟨l,by simpa using hl,?_⟩
  rw [hw]
  funext x
  simp [freed]

end PersistentTrace.Differences
