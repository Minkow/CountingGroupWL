module
public import Proof.GroupMembership

@[expose] public section

/-! # Validation and the rank computation for one tuple of central elements -/
set_option autoImplicit false
namespace PersistentTrace.Encoding.Recognition
open Meter
variable {G I : Type} [Group G] [DecidableEq G] [DecidableEq I]
    (e : Listing G) (d : Listing I) (o : Operations G) (p : ℕ)
    (tag : I → ℕ) (f q t : I) (c : I → G)

namespace Operations
def named : Meter Bool := every d.seq fun i => passes e o p (tag i) (c i)

def uniqueLines : Meter Bool :=
  every d.seq fun i => every e.seq fun x =>
    guard (passes e o p (tag i) x) (power e o (c i) x)

def contained (M : Membership G I) : Meter Bool :=
  every e.seq fun x =>
    guard ⟨M.atIndex f x,2⟩ (both (every d.seq fun i => ⟨M.atIndex i x,2⟩)
      ⟨bits M.label x,1⟩)

def check (M : Membership G I) : Meter Bool :=
  both (named e d o p tag c)
    (both (uniqueLines e d o p tag c) (contained e d f M))

def trial (K : Type) [Field K] [DecidableEq K] : Meter Bool :=
  let M := extract e d o c
  let ok := check e d o p tag f c M.value
  let prior := M.work + ok.work + 2
  if ok.value then
    let r := RawTest.compare e d M.value.atIndex (bits M.value.label) f q t K
    ⟨decide (r.first < r.second),prior + r.work⟩
  else ⟨false,prior⟩

def checkCost (m a : ℕ) :=
  loop a (passCost m a) +
    (loop a (loop m (passCost m a + (3*m+1) + 2)) +
      loop m (2 + (loop a 2 + 1 + 1) + 2) + 1) + 1

def trialCost (m a : ℕ) := extractCost m a + checkCost m a + 2 + RawTest.bound m a

theorem check_bound (M : Membership G I) (ht : ∀ i, tag i ≤ d.seq.length) :
    (check e d o p tag f c M).work ≤ checkCost e.seq.length d.seq.length := by
  simp only [check,checkCost,both_work]
  apply Nat.add_le_add_right
  apply Nat.add_le_add
  · apply every_bound
    exact fun i => pass_bound _ _ _ _ _ _ (ht i)
  apply Nat.add_le_add_right
  apply Nat.add_le_add
  · apply every_bound
    intro i
    apply every_bound
    intro x
    rw [guard_work,power_work]
    exact Nat.add_le_add_right (Nat.add_le_add_right (pass_bound _ _ _ _ _ _ (ht i)) _) _
  · apply every_bound
    intro x
    rw [guard_work,both_work]
    gcongr
    apply every_bound
    exact fun _ => le_rfl

theorem trial_bound (K : Type) [Field K] [DecidableEq K] (ht : ∀ i, tag i ≤ d.seq.length) :
    (trial e d o p tag f q t c K).work ≤ trialCost e.seq.length d.seq.length := by
  have h := extract_bound e d o c
  have a := check_bound e d o p tag f c (extract e d o c).value ht
  have b := RawTest.compare_bound e d (extract e d o c).value.atIndex
    (bits (extract e d o c).value.label) f q t K
  unfold trial trialCost
  dsimp only
  split <;> dsimp only <;> omega

theorem trial_poly (m a : ℕ) : trialCost m a ≤ 2000 * (a + 3)^2 * (m + 1)^7 := by
  have h := RawTest.bound_poly m a
  unfold trialCost checkCost extractCost directionCost passCost jCost previousCost closeCost
    nextCost loop
  ring_nf at h ⊢
  omega

variable [Fintype G] [Fintype I]

theorem check_iff : (check e d o p tag f c (extract e d o c).value).value = true ↔
    valid p tag f c := by
  simp only [check,named,uniqueLines,contained,both_iff,guard_iff,all_iff,
    passes_iff,shortCandidate_iff,power_iff,shortPow_iff,index_iff,lab_iff,valid]

def functionalGap (K : Type) [Field K] (D : I → G → Prop) (L : G → Prop) : Prop :=
  gap (fun i => restricted K (D f) (D i)) (restricted K (D f) L) q t

theorem trial_iff (K : Type) [Field K] [DecidableEq K] :
    (trial e d o p tag f q t c K).value = true ↔
    valid p tag f c ∧ functionalGap f q t K (fun i => direction (c i)) (labelDir c) := by
  let M := (extract e d o c).value
  have hd : (fun i x => M.atIndex i x = true) = (fun i => direction (c i)) :=
    funext fun i => funext fun x => propext (index_iff e d o c i x)
  have hl : (fun x => bits M.label x = true) = labelDir c :=
    funext fun x => propext (lab_iff e d o c x)
  have hr : (RawTest.compare e d M.atIndex (bits M.label) f q t K).first <
      (RawTest.compare e d M.atIndex (bits M.label) f q t K).second ↔
      functionalGap f q t K (fun i => direction (c i)) (labelDir c) := by
    rw [← hd,← hl]
    exact RawTest.compare_iff _ _ _ _ _ _ _ _
  rw [← check_iff e d o, ← hr]
  unfold trial
  dsimp only
  split
  next h => simp only [decide_eq_true_eq, h, true_and]; rfl
  next h => simp [h]
end Operations
end PersistentTrace.Encoding.Recognition
