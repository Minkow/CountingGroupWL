module
public import Proof.GroupGaussian

@[expose] public section

/-!
# Endomorphism tests on the original coordinates

The unknowns are entries indexed by ordered pairs. A constraint
that a matrix carry one kernel into another is imposed column by
column on the projection returned by the first elimination.
-/
set_option autoImplicit false
namespace PersistentTrace.Encoding.Recognition.Row
open Module
variable {n K : Type} [Field K] [DecidableEq n] [DecidableEq K]

def sumOf (a : n) (v : n → K) : List n → Row (n × n) K
  | [] => .zero
  | i :: s => .add (.scale (v i) (.var (a,i))) (sumOf a v s)

omit [Field K] [DecidableEq n] [DecidableEq K] in
theorem sumOf_weight (a : n) (v : n → K) (s : List n) :
    (sumOf a v s).weight = 3 * s.length + 1 := by
  induction s with
  | nil => simp [sumOf, weight]
  | cons i s ih => simp only [sumOf,weight,ih,List.length_cons]; omega

omit [DecidableEq n] [DecidableEq K] in
theorem sumOf_eval (a : n) (v : n → K) (s : List n) (x : n × n → K) :
    eval x (sumOf a v s) = (s.map fun i => x (a,i) * v i).sum := by
  induction s with
  | nil => simp [sumOf,eval]
  | cons i s ih => simp [sumOf, eval, ih, mul_comm]

variable (e : Listing n)

def output (v : n → K) (a : n) := sumOf a v e.seq

def force (source target : List (Row n K)) : List (Row (n × n) K) :=
  let P := Elim.run e source
  (e.seq ×ˢ target).map fun z => plug (output e (P.col z.1)) z.2

def wipe : List (Row n K) := e.seq.map Row.var

omit [DecidableEq n] [DecidableEq K] in
theorem sol_wipe : sol (wipe (K := K) e) = ⊥ := by
  ext x
  rw [Submodule.mem_bot, mem_sol]
  constructor
  · intro hx
    funext i
    exact hx (.var i) (List.mem_map.mpr ⟨i,e.full i,rfl⟩)
  · rintro rfl a _
    exact map_zero _

omit [Field K] [DecidableEq n] [DecidableEq K] in
theorem wipe_weight : ∀ r ∈ wipe (K := K) e, r.weight ≤ 5 := by
  intro r hr
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hr
  simp [weight]

theorem force_weight (source target : List (Row n K)) {w : ℕ}
    (hw : ∀ r ∈ target, r.weight ≤ w) :
    ∀ r ∈ force e source target, r.weight ≤ (3 * e.seq.length + 1) * w := by
  intro r hr
  obtain ⟨⟨a,t⟩,ha,rfl⟩ := List.mem_map.mp hr
  exact (plug_bound (by omega : 1 ≤ 3 * e.seq.length + 1)
    (fun i => le_of_eq (sumOf_weight _ _ _)) t).trans
    (Nat.mul_le_mul_left _ (hw t (List.mem_product.mp ha).2))

theorem force_length (source target : List (Row n K)) :
    (force e source target).length = e.seq.length * target.length := by
  simp [force,List.length_product]

variable [Fintype n]
noncomputable def matrix (x : n × n → K) : Module.End K (n → K) :=
  Matrix.toLin' (Matrix.of fun a i => x (a,i))

omit [DecidableEq K] in
theorem matrix_surjective : Function.Surjective (matrix (n := n) (K := K)) := by
  intro f
  obtain ⟨A,hA⟩ := Matrix.toLin'.surjective f
  exact ⟨fun z => A z.1 z.2,hA⟩

omit [DecidableEq K] in
theorem output_eq (v : n → K) (x : n × n → K) (a : n) :
    eval x (output e v a) = matrix x v a := by
  rw [output, sumOf_eval, e.sum_eq, matrix, Matrix.toLin'_apply]
  rfl

omit [DecidableEq K] in
theorem plugged (v : n → K) (x : n × n → K) (r : Row n K) :
    (plug (output e v) r).linear x = r.linear (matrix x v) := by
  simp only [linear_apply, eval_plug, output_eq]

theorem force_iff (source target : List (Row n K)) (x : n × n → K) :
    x ∈ sol (force e source target) ↔
      ∀ v ∈ sol source, matrix x v ∈ sol target := by
  rw [mem_sol]
  have H := Elim.correct e source
  constructor
  · intro h v hv
    have hcol (i : n) : matrix x ((Elim.run e source).col i) ∈ sol target := by
      intro r hr
      rw [← plugged e]
      exact h _ (List.mem_map.mpr ⟨(i,r), List.mem_product.mpr ⟨e.full _,hr⟩,rfl⟩)
    rw [← H.fixed _ hv, map_sum]
    exact (sol target).sum_mem (fun j _ => by rw [map_smul]; exact (sol target).smul_mem _ (hcol j))
  · intro h r hr
    obtain ⟨⟨a,t⟩,ha,rfl⟩ := List.mem_map.mp hr
    rw [plugged]
    exact h _ (H.sound a) t (List.mem_product.mp ha).2

end PersistentTrace.Encoding.Recognition.Row
