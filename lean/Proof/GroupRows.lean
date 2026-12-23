module
public import Proof.GroupScan

@[expose] public section

/-!
# A coordinate language for finite elimination

An ordering of the coordinates is supplied explicitly. Tabulation
materializes finite vectors between pivot steps. Each row is a tree
whose nodes are coordinate reads, constants, or field operations.
The linear-map interpretation is needed only in correctness proofs.
-/
set_option autoImplicit false
namespace PersistentTrace.Encoding.Recognition

structure Listing (n : Type) where
  seq : List n
  full : ∀ i, i ∈ seq
  unique : seq.Nodup

namespace Listing
variable {n m : Type} (e : Listing n)

def prod (d : Listing m) : Listing (n × m) where
  seq := e.seq ×ˢ d.seq
  full _ := List.mem_product.mpr ⟨e.full _, d.full _⟩
  unique := e.unique.product d.unique

def fin (k : ℕ) : Listing (Fin k) where
  seq := List.finRange k
  full := List.mem_finRange
  unique := List.nodup_finRange _

noncomputable def ofFintype (n : Type) [Fintype n] : Listing n where
  seq := (Finset.univ : Finset n).toList
  full i := by simp
  unique := Finset.nodup_toList _

variable [DecidableEq n]
theorem all [Fintype n] : e.seq.toFinset = Finset.univ :=
  Finset.ext (fun i => by simp [e.full i])

theorem length [Fintype n] : e.seq.length = Fintype.card n := by
  rw [← List.toFinset_card_of_nodup e.unique, e.all, Finset.card_univ]

theorem sum_eq [Fintype n] {α : Type} [AddCommMonoid α] (v : n → α) :
    (e.seq.map v).sum = ∑ i, v i := by rw [← List.sum_toFinset _ e.unique, e.all]

/-- Keeping the list itself in the elimination state prevents
recomputation of earlier projected columns on each lookup. -/
structure Store (n α : Type) where
  entries : List (n × α)

instance {α : Type} : Zero (Store n α) := ⟨⟨[]⟩⟩

def save {α : Type} (f : n → α) : Store n α :=
  ⟨e.seq.map fun i => (i,f i)⟩

def Store.read {α : Type} [Zero α] (s : Store n α) (j : n) : α :=
  (s.entries.lookup j).getD 0

theorem lookup_value {α : Type} (f : n → α) (s : List n) (j : n) (hj : j ∈ s) :
    (s.map fun i => (i,f i)).lookup j = some (f j) := by
  induction s with
  | nil => simp at hj
  | cons a s ih =>
    by_cases h : j = a
    · subst a; simp
    · have h' : (j == a) = false := by simp [h]
      simpa [List.lookup_cons,h'] using ih ((List.mem_cons.mp hj).resolve_left h)

@[simp] theorem save_eq {α : Type} [Zero α] (f : n → α) : (e.save f).read = f := by
  funext j
  unfold Store.read save
  rw [lookup_value f _ j (e.full j)]
  rfl

def square {α : Type} (A : n → n → α) : Store n (Store n α) :=
  e.save (fun i => e.save (A i))

end Listing

inductive Row (n K : Type) where
  | zero
  | var (i : n)
  | add (a b : Row n K)
  | sub (a b : Row n K)
  | scale (r : K) (a : Row n K)

namespace Row
variable {n m K : Type}

def weight : Row n K → ℕ
  | .zero | .var _ => 1
  | .add a b | .sub a b => 1 + a.weight + b.weight
  | .scale _ a => 1 + a.weight

def plug (f : n → Row m K) : Row n K → Row m K
  | .zero => .zero
  | .var i => f i
  | .add a b => .add (plug f a) (plug f b)
  | .sub a b => .sub (plug f a) (plug f b)
  | .scale r a => .scale r (plug f a)

theorem plug_bound {f : n → Row m K} {d : ℕ} (hd : 1 ≤ d)
    (hf : ∀ i, (f i).weight ≤ d) (a : Row n K) :
    (plug f a).weight ≤ d * a.weight := by
  induction a with
  | zero => simpa [weight,plug] using hd
  | var i => simpa [weight,plug] using hf i
  | add a b ha hb | sub a b ha hb => simp only [plug,weight,mul_add,mul_one]; omega
  | scale r a ha => simp only [plug,weight,mul_add,mul_one]; omega

variable [Field K]
def eval (x : n → K) : Row n K → K
  | .zero => 0
  | .var i => x i
  | .add a b => eval x a + eval x b
  | .sub a b => eval x a - eval x b
  | .scale r a => r * eval x a

theorem eval_plug (f : n → Row m K) (x : m → K) (a : Row n K) :
    eval x (plug f a) = eval (fun i => eval x (f i)) a := by
  induction a <;> simp_all [plug,eval]

noncomputable def linear : Row n K → ((n → K) →ₗ[K] K)
  | .zero => 0
  | .var i => LinearMap.proj i
  | .add a b => a.linear + b.linear
  | .sub a b => a.linear - b.linear
  | .scale r a => r • a.linear

@[simp] theorem linear_apply (a : Row n K) (x : n → K) : a.linear x = eval x a := by
  induction a <;> simp_all [linear,eval]

def sol (rows : List (Row n K)) : Submodule K (n → K) where
  carrier := {x | ∀ a ∈ rows, a.linear x = 0}
  zero_mem' := fun a _ => map_zero _
  add_mem' hx hy a ha := by rw [map_add, hx a ha, hy a ha, add_zero]
  smul_mem' c _ hx a ha := by rw [map_smul, hx a ha, smul_zero]

theorem mem_sol (x : n → K) (rows : List (Row n K)) :
    x ∈ sol rows ↔ ∀ a ∈ rows, a.linear x = 0 := Iff.rfl

@[simp] theorem sol_nil : sol ([] : List (Row n K)) = ⊤ :=
  by ext x; simp [mem_sol]

theorem sol_cons (a : Row n K) (rows : List (Row n K)) :
    sol (a :: rows) = a.linear.ker ⊓ sol rows := by
  ext x
  simp only [Submodule.mem_inf, LinearMap.mem_ker, mem_sol, List.forall_mem_cons]

theorem sol_append (rows extra : List (Row n K)) :
    sol (rows ++ extra) = sol rows ⊓ sol extra := by
  ext x
  simp only [Submodule.mem_inf, mem_sol, List.forall_mem_append]

end Row
end PersistentTrace.Encoding.Recognition
