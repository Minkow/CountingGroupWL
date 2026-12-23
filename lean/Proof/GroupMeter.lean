module
public import Proof.GroupRankBudget

@[expose] public section

/-!
# Bounded list scans with explicit work accounting

Counters charge both branches of a Boolean comparison. A keyed
read is one operation in this accounting. The longest list used for
such a read has at most max(a,m²) entries.
-/
set_option autoImplicit false
namespace PersistentTrace.Encoding.Recognition

structure Meter (α : Type) where
  value : α
  work : ℕ
  deriving Repr

namespace Meter
variable {n α : Type}

def both (x y : Meter Bool) : Meter Bool := ⟨x.value && y.value, x.work + y.work + 1⟩
def either (x y : Meter Bool) : Meter Bool := ⟨x.value || y.value, x.work + y.work + 1⟩
def guard (x y : Meter Bool) : Meter Bool := ⟨!x.value || y.value, x.work + y.work + 2⟩

@[simp] theorem both_iff (x y : Meter Bool) :
    (both x y).value = true ↔ x.value ∧ y.value := by simp [both]

@[simp] theorem either_iff (x y : Meter Bool) :
    (either x y).value = true ↔ x.value ∨ y.value := by simp [either]

@[simp] theorem guard_iff (x y : Meter Bool) :
    (guard x y).value = true ↔ (x.value = true → y.value = true) := by
  cases h : x.value <;> simp [guard,h]

def every (s : List n) (f : n → Meter Bool) : Meter Bool :=
  let jobs := s.map f
  ⟨jobs.all Meter.value, (jobs.map Meter.work).sum + 2*s.length + 1⟩

def someOf (s : List n) (f : n → Meter Bool) : Meter Bool :=
  let jobs := s.map f
  ⟨jobs.any Meter.value, (jobs.map Meter.work).sum + 2*s.length + 1⟩

@[simp] theorem every_iff (s : List n) (f : n → Meter Bool) :
    (every s f).value = true ↔ ∀ x ∈ s, (f x).value = true := by
  simp [every]

@[simp] theorem someOf_iff (s : List n) (f : n → Meter Bool) :
    (someOf s f).value = true ↔ ∃ x ∈ s, (f x).value = true := by
  simp [someOf]

theorem all_iff (s : Listing n) (f : n → Meter Bool) :
    (every s.seq f).value = true ↔ ∀ x, (f x).value = true := by
  rw [every_iff]
  exact ⟨fun h x => h _ (s.full x), fun h x _ => h x⟩

theorem exists_iff (s : Listing n) (f : n → Meter Bool) :
    (someOf s.seq f).value = true ↔ ∃ x, (f x).value = true := by
  simp only [someOf_iff,s.full,true_and]

def loop (l w : ℕ) := l * w + 2*l + 1

theorem sum_bound (s : List n) (f : n → Meter α) {w : ℕ}
    (hw : ∀ i, (f i).work ≤ w) :
    ((s.map f).map Meter.work).sum ≤ s.length * w := by
  apply (List.sum_le_length_nsmul _ w ?_).trans
  · simp
  · intro x hx
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
    exact hw i

theorem every_bound (s : List n) (f : n → Meter Bool) {w : ℕ}
    (hw : ∀ i, (f i).work ≤ w) : (every s f).work ≤ loop s.length w :=
  Nat.add_le_add_right (Nat.add_le_add_right (sum_bound s f hw) _) _

theorem someOf_bound (s : List n) (f : n → Meter Bool) {w : ℕ}
    (hw : ∀ i, (f i).work ≤ w) : (someOf s f).work ≤ loop s.length w :=
  every_bound s f hw

def save (e : Listing n) (f : n → Meter α) : Meter (Listing.Store n α) :=
  let jobs := e.seq.map fun i => (i,f i)
  ⟨⟨jobs.map fun x => (x.1,x.2.value)⟩, (jobs.map fun x => x.2.work).sum + 2*e.seq.length + 1⟩

def getD [DecidableEq n] (s : Listing.Store n α) (d : α) (i : n) : α :=
  (s.entries.lookup i).getD d

def bits [DecidableEq n] (s : Listing.Store n Bool) := getD s false

@[simp] theorem read_saved [DecidableEq n] (e : Listing n) (f : n → Meter α) (d : α) (i : n) :
    getD (save e f).value d i = (f i).value := by
  simp only [save,getD,List.map_map,Function.comp_def]
  rw [Listing.lookup_value (fun j => (f j).value) _ i (e.full i)]
  rfl

@[simp] theorem bits_saved [DecidableEq n] (e : Listing n) (f : n → Meter Bool) (i : n) :
    bits (save e f).value i = (f i).value := read_saved _ _ _ _

theorem save_bound (s : Listing n) (f : n → Meter α) {w : ℕ}
    (hw : ∀ i, (f i).work ≤ w) : (save s f).work ≤ loop s.seq.length w := by
  have h := sum_bound s.seq f hw
  simp only [save,loop,List.map_map,Function.comp_def] at h ⊢
  exact Nat.add_le_add_right (Nat.add_le_add_right h _) _

@[simp] theorem both_work (x y : Meter Bool) : (both x y).work = x.work + y.work + 1 := rfl
@[simp] theorem either_work (x y : Meter Bool) : (either x y).work = x.work + y.work + 1 := rfl
@[simp] theorem guard_work (x y : Meter Bool) : (guard x y).work = x.work + y.work + 2 := rfl

end Meter
end PersistentTrace.Encoding.Recognition
