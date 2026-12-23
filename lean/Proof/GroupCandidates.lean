module
public import Proof.GroupQueries

@[expose] public section

/-!
# Counting distinct commutator rows by pairwise comparison

The last occurrence of each row contributes one. All membership
bits for the cyclic test at c are computed once per call.
-/
set_option autoImplicit false
namespace PersistentTrace.Encoding.Recognition.Operations
open Meter
variable {G : Type} [Group G] [DecidableEq G] (e : Listing G) (o : Operations G)
    (B : Listing.Store G Bool)

def same (a b : G) : Meter Bool :=
  every e.seq (fun y =>
    ⟨!bits B y || decide (o.comm a y = o.comm b y),14⟩)

def previous (a : G) (s : List G) : Meter Bool :=
  someOf s (fun b => both ⟨bits B b,1⟩ (same e o B a b))

def tally : List G → Meter ℕ
  | [] => ⟨0,1⟩
  | a :: s =>
    let n := tally s
    let seen := previous e o B a s
    ⟨if bits B a && !seen.value then n.value + 1 else n.value,
      n.work + seen.work + 4⟩

def natPower (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => natPower p n * p

theorem natPower_eq (p n : ℕ) : natPower p n = p^n := by
  induction n with
  | zero => simp [natPower]
  | succ n ih => rw [natPower,ih,pow_succ]

def passes (p j : ℕ) (c : G) : Meter Bool :=
  let block := save e (Jtest e o c)
  let n := tally e o block.value e.seq
  let center := every e.seq (fun x => ⟨decide (x*c = c*x),3⟩)
  ⟨center.value && decide (c ≠ o.unit) && decide (n.value = natPower p (2*j)),
    block.work + n.work + center.work + 2*j + 6⟩

def previousCost (m : ℕ) := loop m (1 + loop m 14 + 1)
def passCost (m a : ℕ) :=
  loop m (jCost m) + (1 + m * (previousCost m + 4)) + loop m 3 + 2*a + 6

theorem previous_bound (a : G) (s : List G) (hs : s.length ≤ e.seq.length) :
    (previous e o B a s).work ≤ previousCost e.seq.length := by
  have h : (previous e o B a s).work ≤ loop s.length (1 + loop e.seq.length 14 + 1) := by
    apply someOf_bound
    intro b
    rw [both_work]
    apply Nat.add_le_add_right
    apply Nat.add_le_add_left
    apply every_bound
    exact fun _ => le_rfl
  unfold previousCost
  exact h.trans (by unfold loop; gcongr)

theorem tally_bound (s : List G) (hs : s.length ≤ e.seq.length) :
    (tally e o B s).work ≤ 1 + s.length * (previousCost e.seq.length + 4) := by
  induction s with
  | nil => simp [tally]
  | cons a s ih =>
    have hx : s.length ≤ e.seq.length := by simp only [List.length_cons] at hs; omega
    have h := previous_bound e o B a s hx
    specialize ih hx
    simp only [tally,List.length_cons,add_mul,one_mul]
    omega

theorem pass_bound (p j a : ℕ) (c : G) (hj : j ≤ a) :
    (passes e o p j c).work ≤ passCost e.seq.length a := by
  unfold passes passCost
  dsimp only
  apply Nat.add_le_add_right
  refine Nat.add_le_add ?_ (Nat.mul_le_mul_left _ hj)
  refine Nat.add_le_add (Nat.add_le_add (save_bound e _ (J_bound e o c))
    (tally_bound _ _ _ _ le_rfl)) ?_
  apply every_bound
  exact fun _ => le_rfl

variable [Fintype G] {c : G}
    (hb : ∀ a, bits B a = true ↔ shortJ c a)

include hb in
theorem same_iff (a b : G) :
    (same e o B a b).value = true ↔ rowWord c b = rowWord c a := by
  rw [same,all_iff]
  constructor
  · intro h
    funext y
    by_cases hy : shortJ c y
    · have t := h y
      simp only [comm_eq,(hb y).mpr hy,Bool.not_true,Bool.false_or,
        decide_eq_true_eq] at t
      simp only [rowWord,ite_eq_left hy,t]
    · simp [rowWord,hy]
  · intro h y
    by_cases hy : shortJ c y
    · have t := congrFun h y
      simp only [rowWord,ite_eq_left hy] at t
      simp [t]
    · have h0 : bits B y = false := by simpa using (mt (hb y).mp hy)
      simp [h0]

include hb in
theorem previous_iff (a : G) (s : List G) :
    (previous e o B a s).value = true ↔
    rowWord c a ∈ (s.toFinset.filter (shortJ c)).image (rowWord c) := by
  simp only [previous,someOf_iff,both_iff,hb,same_iff e o B hb,
    Finset.mem_image,Finset.mem_filter,List.mem_toFinset,and_assoc]

include hb in
theorem tally_eq (s : List G) :
    (tally e o B s).value = ((s.toFinset.filter (shortJ c)).image (rowWord c)).card := by
  induction s with
  | nil => simp [tally]
  | cons a s ih =>
    rw [tally,List.toFinset_cons,Finset.filter_insert]
    by_cases h : shortJ c a
    · rw [ite_eq_left h,Finset.image_insert]
      by_cases he : rowWord c a ∈ (s.toFinset.filter (shortJ c)).image (rowWord c)
      · rw [Finset.card_insert_of_mem he]
        simp [ih,(previous_iff e o B hb a s).mpr he]
      · rw [Finset.card_insert_of_notMem he]
        have hn : (previous e o B a s).value = false := by
          simpa using mt (previous_iff e o B hb a s).mp he
        simp [ih,hn,(hb a).mpr h]
    · rw [ite_eq_right h]
      have hn : bits B a = false := by simpa using mt (hb a).mp h
      simp [hn,ih]

theorem passes_iff (p j : ℕ) (c : G) :
    (passes e o p j c).value = true ↔ shortCandidate p j c := by
  let B := (save e (Jtest e o c)).value
  have hb : ∀ a, bits B a = true ↔ shortJ c a := by
    intro a
    rw [show B = _ from rfl,bits_saved,J_iff]
  have hn : (tally e o B e.seq).value = (rowWords c).card := by
    rw [tally_eq e o B hb,e.all]; rfl
  unfold passes
  dsimp only
  rw [hn]
  simp only [Bool.and_eq_true,all_iff,decide_eq_true_eq,o.unit_ok,natPower_eq,
    shortCandidate,and_assoc]

end PersistentTrace.Encoding.Recognition.Operations
