module
public import Proof.GroupAlgorithm

@[expose] public section

/-!
# Sequential access to the finite tables used by the algorithm

For a counted lookup, a failed association-list search also pays for
the empty tail. The length lemmas cover assignment words, products,
inverses, direction tables, residuals and the two levels of projection
storage used at every pivot.
-/
set_option autoImplicit false
namespace PersistentTrace.Encoding.Recognition
open Meter
variable {G I α n K : Type} [DecidableEq G] [DecidableEq I] [DecidableEq n]
namespace Algorithm

def lookup (i : n) : List (n × α) → Meter (Option α)
  | [] => ⟨none,1⟩
  | (j,v) :: s =>
    if i = j then ⟨some v,1⟩
    else
      let next := lookup i s
      ⟨next.value, next.work + 1⟩

theorem lookup_eq (i : n) (s : List (n × α)) : (lookup i s).value = s.lookup i := by
  induction s with
  | nil => rfl
  | cons p s ih =>
    obtain ⟨j,v⟩ := p
    by_cases h : i = j
    · subst j; simp [lookup]
    · have he : (i == j) = false := by simp [h]
      simp [lookup,List.lookup_cons,h,he,ih]

theorem lookup_bound (i : n) (s : List (n × α)) :
    (lookup i s).work ≤ s.length + 1 := by
  induction s with
  | nil => exact le_rfl
  | cons p s ih =>
    obtain ⟨j,v⟩ := p
    by_cases h : i = j <;> simp [lookup,h,ih]

omit [DecidableEq n] in
theorem stored_length (e : Listing n) (x : n → α) :
    (e.save x).entries.length = e.seq.length := by simp [Listing.save]

omit [DecidableEq n] in
theorem jobs_length (e : Listing n) (x : n → Meter α) :
    (save e x).value.entries.length = e.seq.length := by simp [save]

theorem getD_lookup (s : Listing.Store n α) (d : α) (i : n) :
    getD s d i = (lookup i s.entries).value.getD d := by rw [getD,lookup_eq]

theorem stored_lookup (e : Listing n) (x : n → α) (i : n) :
    (lookup i (e.save x).entries).work ≤ e.seq.length + 1 :=
  (lookup_bound _ _).trans (by rw [stored_length])

omit [DecidableEq G] in
theorem word_lookup (e : Listing G) (d : Listing I) (i : I)
    (s : List (I × G)) (hs : s ∈ (build e d.seq).value) :
    (lookup i s).work ≤ lookupFactor e.seq.length d.seq.length := by
  apply (lookup_bound i s).trans
  rw [word_length e d.seq s hs,lookupFactor]
  omega

section Products
variable [Group G] (e : Listing G) (d : Listing I) (o : Operations G)

def products : Listing.Store (G × G) G := (e.prod e).save (fun z => z.1*z.2)

theorem product_lookup (a b : G) :
    (lookup (a,b) (products e).entries).value = some (a*b) ∧
    (lookup (a,b) (products e).entries).work ≤ e.seq.length * e.seq.length + 1 := by
  constructor
  · rw [lookup_eq]
    exact Listing.lookup_value (fun z : G × G => z.1*z.2) _ _ ((e.prod e).full (a,b))
  · exact (stored_lookup _ _ _).trans (by simp [Listing.prod,List.length_product])

theorem inverse_length : (Operations.prepare e).value.invTable.entries.length = e.seq.length := by
  simp only [Operations.prepare,jobs_length]

omit [DecidableEq I] in
theorem closure_length (c : I → G) (k : ℕ) :
    (Operations.close e d o c k).value.entries.length = e.seq.length := by
  cases k <;> simp only [Operations.close,jobs_length]

theorem member_lengths (c : I → G) :
    let M := (Operations.extract e d o c).value
    M.spaces.entries.length = d.seq.length ∧
    (∀ i, (getD M.spaces 0 i).entries.length = e.seq.length) ∧
    M.label.entries.length = e.seq.length := by
  simp [Operations.extract,jobs_length]
end Products

section Elimination
variable [Field K] [DecidableEq K] (e : Listing n)

/-- Each column identifier and each individual entry can be looked up
by scanning at most one list of coordinate length. -/
def Shape (l : ℕ) (s : Elim n K) : Prop :=
  s.stored.entries.length = l ∧ ∀ j, (s.stored.read j).entries.length = l

omit [Field K] [DecidableEq K] in
theorem square_shape (A : n → n → K) (r w : ℕ) :
    Shape e.seq.length ⟨e.square A,r,w⟩ := by
  simp [Shape,Listing.square,stored_length]

theorem elim_shape (rs : List (Row n K)) : Shape e.seq.length (Elim.run e rs) := by
  induction rs with
  | nil => exact square_shape _ _ _ _
  | cons r rs ih =>
    rw [Elim.run,Elim.step_eq]
    dsimp only
    split
    · exact ih
    · exact square_shape _ _ _ _

theorem pair_shape (rs : List (Row (n × n) K)) :
    Shape (e.seq.length * e.seq.length) (Elim.run (e.prod e) rs) := by
  have h := elim_shape (e.prod e) rs
  simpa only [Listing.prod,List.length_product] using h

omit [Field K] [DecidableEq K] in
theorem get_work {l : ℕ} {s : Elim n K} (h : Shape l s) (j i : n) :
    (lookup j s.stored.entries).work ≤ l+1 ∧
    (lookup i (s.stored.read j).entries).work ≤ l+1 :=
  ⟨(lookup_bound _ _).trans (by rw [h.1]), (lookup_bound _ _).trans (by rw [h.2])⟩

theorem lookup_lengths (m a : ℕ) :
    m+1 ≤ lookupFactor m a ∧ a+1 ≤ lookupFactor m a ∧ m*m+1 ≤ lookupFactor m a := by
  have h : m ≤ m*m := Nat.le_mul_self m
  unfold lookupFactor
  omega

end Elimination
end Algorithm
end PersistentTrace.Encoding.Recognition
