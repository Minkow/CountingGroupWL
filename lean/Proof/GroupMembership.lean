module
public import Proof.GroupCandidates

@[expose] public section

/-! # Bounded saturation of the private directions and membership tables -/
set_option autoImplicit false
namespace PersistentTrace.Encoding.Recognition
open Meter
variable {G I : Type} [Group G] [DecidableEq G] [DecidableEq I]
    (e : Listing G) (d : Listing I) (o : Operations G)

structure Membership (G I : Type) where
  spaces : Listing.Store I (Listing.Store G Bool)
  label : Listing.Store G Bool

def Membership.atIndex (M : Membership G I) (i : I) (x : G) : Bool :=
  bits (getD M.spaces 0 i) x

namespace Operations

def nextBit (B : Listing.Store G Bool) (a : G) : Meter Bool :=
  either ⟨decide (a = o.unit),1⟩
    (either (either ⟨bits B a,1⟩
        (someOf e.seq fun b => ⟨bits B b && decide (b*a = o.unit),4⟩))
      (someOf e.seq fun b => someOf e.seq fun c =>
        ⟨bits B b && bits B c && decide (b*c = a),6⟩))

def close (c : I → G) : ℕ → Meter (Listing.Store G Bool)
  | 0 => save e (fun a => someOf d.seq (fun i => ⟨decide (c i = a),2⟩))
  | n+1 =>
    let prev := close c n
    let next := save e (nextBit e o prev.value)
    ⟨next.value,prev.work + next.work⟩

def readLabel (B : Listing.Store G Bool) (a : G) : Meter Bool :=
  every e.seq (fun b => ⟨bits B (o.comm a b),6⟩)

def extract (c : I → G) : Meter (Membership G I) :=
  let B := close e d o c e.seq.length
  let L := save e (readLabel e o B.value)
  let D := save d (fun i => save e (direct e o (c i)))
  ⟨⟨D.value,L.value⟩,B.work + L.work + D.work⟩

def nextCost (m : ℕ) := 1 + ((1 + loop m 4 + 1) + loop m (loop m 6) + 1) + 1
def closeCost (m a k : ℕ) := loop m (loop a 2) + k * loop m (nextCost m)
def extractCost (m a : ℕ) :=
  closeCost m a m + loop m (loop m 6) + loop a (loop m (directionCost m))

theorem next_bound (B : Listing.Store G Bool) (a : G) :
    (nextBit e o B a).work ≤ nextCost e.seq.length := by
  simp only [nextBit, nextCost,either_work]
  gcongr
  · exact someOf_bound _ _ (fun _ => le_rfl)
  · apply someOf_bound
    intro b
    apply someOf_bound
    exact fun _ => le_rfl

omit [DecidableEq I] in
theorem close_bound (c : I → G) (k : ℕ) :
    (close e d o c k).work ≤ closeCost e.seq.length d.seq.length k := by
  induction k with
  | zero =>
    simp only [close,closeCost,zero_mul,add_zero]
    apply save_bound
    intro a
    apply someOf_bound
    exact fun _ => le_rfl
  | succ k ih =>
    have h := save_bound e _ (next_bound e o (close e d o c k).value)
    simp only [close,closeCost,add_mul,one_mul] at ih ⊢
    omega

omit [DecidableEq I] in
theorem extract_bound (c : I → G) :
    (extract e d o c).work ≤ extractCost e.seq.length d.seq.length := by
  simp only [extract,extractCost]
  refine Nat.add_le_add (Nat.add_le_add (close_bound _ _ _ _ _) ?_) ?_
  · apply save_bound
    intro a
    apply every_bound
    exact fun _ => le_rfl
  · apply save_bound
    exact fun i => save_bound _ _ (direct_bound _ _ _)

theorem next_iff (B : Listing.Store G Bool) (s : Finset G)
    (hb : ∀ x, bits B x = true ↔ x ∈ s) (a : G) :
    (nextBit e o B a).value = true ↔ a ∈ expand s := by
  simp only [nextBit,either_iff,exists_iff,decide_eq_true_eq,Bool.and_eq_true,hb,
    expand_iff,o.unit_ok,inv_eq_iff_mul_eq_one]

variable [Fintype I] [Fintype G]

omit [DecidableEq I] [Fintype G] in
theorem close_iff (c : I → G) (k : ℕ) (a : G) :
    bits (close e d o c k).value a = true ↔ a ∈ scan (Finset.univ.image c) k := by
  induction k generalizing a with
  | zero =>
    simp only [close,bits_saved,exists_iff,decide_eq_true_eq,scan,Finset.mem_image,
      Finset.mem_univ,true_and]
  | succ k ih =>
    rw [close,scan]
    simp only [bits_saved]
    exact next_iff e o _ _ ih _

omit [Fintype I] in
theorem index_iff (c : I → G) (i : I) (x : G) :
    (extract e d o c).value.atIndex i x = true ↔ direction (c i) x := by
  simp only [Membership.atIndex,extract,read_saved,bits_saved,direct_iff,shortDirection_iff]

omit [DecidableEq I] in
theorem lab_iff (c : I → G) (a : G) :
    bits (extract e d o c).value.label a = true ↔ labelDir c a := by
  simp only [extract,bits_saved,readLabel,all_iff,close_iff,comm_eq,e.length]
  exact shortLabel_iff c a

end Operations
end PersistentTrace.Encoding.Recognition
