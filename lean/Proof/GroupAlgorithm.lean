module
public import Proof.GroupTrial

@[expose] public section

/-!
# The one-table algorithm

The parameters are the field, the numbered tags and three named
indices. The input is a listing of the table elements with product
and equality. Inverses, the unit, all direction bits and the two
ranks are computed internally. A word stores one table element per
index. Its length is bounded even if the input fails validation.
-/
set_option autoImplicit false
namespace PersistentTrace.Encoding.Recognition.Algorithm
open Meter Operations
variable {G I : Type} [Group G] [DecidableEq G] [DecidableEq I]
    (e : Listing G) (d : Listing I)

def build : List I → Meter (List (List (I × G)))
  | [] => ⟨[[]],1⟩
  | i :: s =>
    let prev := build s
    let pairs := prev.value ×ˢ e.seq
    ⟨pairs.map (fun z => (i,z.2) :: z.1),prev.work + 4*pairs.length + prev.value.length + 1⟩

def readWord (s : List (I × G)) (i : I) : G := (s.lookup i).getD (first e)

section Enumeration
omit [Group G] [DecidableEq G] [DecidableEq I]

theorem build_length (s : List I) :
    (build e s).value.length = e.seq.length ^ s.length := by
  induction s with
  | nil => simp [build]
  | cons i s ih => simp [build,List.length_product,ih,pow_succ]

theorem word_length (s : List I) (x : List (I × G)) (hx : x ∈ (build e s).value) :
    x.length = s.length := by
  induction s generalizing x with
  | nil => simp [build] at hx; simp [hx]
  | cons i s ih =>
    obtain ⟨⟨w,a⟩,h,rfl⟩ := List.mem_map.mp hx
    simp [ih _ (List.mem_product.mp h).1]

theorem build_full (s : List I) (c : I → G) :
    (s.map fun i => (i,c i)) ∈ (build e s).value := by
  induction s with
  | nil => simp [build]
  | cons i s ih =>
    exact List.mem_map.mpr ⟨(_,c i), List.mem_product.mpr ⟨ih,e.full _⟩,rfl⟩

end Enumeration

omit [DecidableEq G] in
theorem covers (c : I → G) :
    ∃ x ∈ (build e d.seq).value, readWord e x = c := by
  refine ⟨_,build_full e d.seq c,?_⟩
  funext i
  rw [readWord,Listing.lookup_value c d.seq i (d.full i)]
  rfl

omit [DecidableEq G] in
theorem pos : 1 ≤ e.seq.length := List.length_pos_of_mem (e.full 1)

omit [DecidableEq G] [DecidableEq I] in
theorem build_bound (s : List I) :
    (build e s).work ≤ 1 + 6*s.length*e.seq.length^s.length := by
  induction s with
  | nil => simp [build]
  | cons i s ih =>
    have h : e.seq.length^s.length ≤ e.seq.length^(s.length+1) :=
      Nat.pow_le_pow_right (pos e) (by omega)
    have h' := Nat.mul_le_mul_left (6*s.length) h
    have h1 := Nat.one_le_pow (s.length+1) e.seq.length (pos e)
    simp only [build, List.length_product, build_length, List.length_cons,← pow_succ]
    rw [Nat.mul_add 6 s.length 1,add_mul]
    omega

variable (p : ℕ) (tag : I → ℕ) (f q t : I) (K : Type) [Field K] [DecidableEq K]

def run : Meter Bool :=
  let o := prepare e
  let words := build e d.seq
  let result := someOf words.value (fun x => trial e d o.value p tag f q t (readWord e x) K)
  ⟨result.value,o.work + words.work + result.work⟩

theorem run_iff [Fintype G] [Fintype I] (hp : p = Nat.card K) :
    (run e d p tag f q t K).value = true ↔ accepts K tag f q t G := by
  rw [run]
  simp only [someOf_iff,trial_iff,hp]
  constructor
  · rintro ⟨s,_,h⟩
    exact ⟨_,h⟩
  · rintro ⟨c,h⟩
    obtain ⟨s,hs,rfl⟩ := covers e d c
    exact ⟨s,hs,h⟩

def opBound (m a : ℕ) := 3000 * (a + 3)^2 * (m + 1)^7 * m^a

theorem run_bound (ht : ∀ i, tag i ≤ d.seq.length) :
    (run e d p tag f q t K).work ≤ opBound e.seq.length d.seq.length := by
  have h := someOf_bound (build e d.seq).value
    (fun x => trial e d (prepare e).value p tag f q t (readWord e x) K)
    (fun _ => trial_bound _ _ _ _ _ _ _ _ _ _ ht)
  rw [build_length] at h
  have hw := build_bound e d.seq
  have hp := prepare_bound e
  let m := e.seq.length
  let a := d.seq.length
  have h1 : 1 ≤ m ^ a := Nat.one_le_pow _ _ (pos e)
  have h2 : prepareCost m ≤ prepareCost m * m^a := Nat.le_mul_of_pos_right _ h1
  have h3 : prepareCost m + 4 + 6*a + trialCost m a ≤ 3000 * (a + 3)^2 * (m + 1)^7 := by
    have hg := trial_poly m a
    unfold prepareCost loop
    ring_nf at hg ⊢
    omega
  refine (Nat.add_le_add (Nat.add_le_add hp hw) h).trans ?_
  apply le_trans _ (Nat.mul_le_mul_right (m^a) h3)
  unfold loop
  change prepareCost m + (1 + 6*a*m^a) + (m^a*trialCost m a + 2*m^a + 1) ≤ _
  rw [add_mul,add_mul,add_mul,mul_comm (m^a) (trialCost m a)]
  omega

/-- Sequential lookup overhead for stored entries and assignment words.
A word has a entries, and each projected matrix uses lists of length
at most m². This estimate also allows scanning the raw input product. -/
def lookupFactor (m a : ℕ) := 1 + a + m*m

theorem sequential_bound (ht : ∀ i, tag i ≤ d.seq.length) :
    (run e d p tag f q t K).work * lookupFactor e.seq.length d.seq.length ≤
      3000 * (d.seq.length + 3)^3 * (e.seq.length + 1)^(d.seq.length + 9) := by
  have h := run_bound e d p tag f q t K ht
  apply (Nat.mul_le_mul_right _ h).trans
  generalize e.seq.length = m
  generalize d.seq.length = a
  have hl : lookupFactor m a ≤ (a+3)*(m+1)^2 := by unfold lookupFactor; ring_nf; omega
  have hm : m^a ≤ (m+1)^a := Nat.pow_le_pow_left (Nat.le_succ _) _
  have hx := Nat.mul_le_mul
    (Nat.mul_le_mul_left (3000 * (a + 3)^2 * (m + 1)^7) hm) hl
  unfold opBound
  apply hx.trans
  rw [pow_add]
  exact le_of_eq (by ring)

end PersistentTrace.Encoding.Recognition.Algorithm
