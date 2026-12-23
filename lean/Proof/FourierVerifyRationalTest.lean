module
public import Proof.FourierVerifyRational
public import Proof.FourierVerifyElimination

@[expose] public section

/-! Reachable-span verification on the scaled arbitrary rational program.
Every selection is run on the same cached pivot routine as in the signed
case. Internally the verifier propagates integral reachable rows. -/
set_option autoImplicit false
namespace PersistentTrace.RO.Rational.Program
open Pivot
variable {X S : Type} [Fintype S] (P : Program X S)

def children (x : X) (R : List (Row S ℚ)) : List (Row S ℚ) :=
  R.map (P.advance x false) ++ R.map (P.advance x true)

theorem child_mem {x : X} {R : List (Row S ℚ)} {v : Row S ℚ} :
    v ∈ P.children x R ↔ ∃ u ∈ R, ∃ b, P.advance x b u = v := by
  simp only [children, List.mem_append, List.mem_map]
  constructor
  · rintro (⟨u,hu,h⟩|⟨u,hu,h⟩)
    · exact ⟨u,hu,false,h⟩
    · exact ⟨u,hu,true,h⟩
  · rintro ⟨u,hu,_|_,h⟩
    · exact .inl ⟨u,hu,h⟩
    · exact .inr ⟨u,hu,h⟩

theorem run_agrees (l : List X) (a b : X → Bool) (h : ∀ x ∈ l, a x = b x) :
    P.run a l = P.run b l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [run, run, h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

variable [DecidableEq S] (cols : List S)

/-- The current layer is reduced to original pivots before branching. -/
def reach (R : List (Row S ℚ)) : List X → List (Row S ℚ)
  | [] => (reduce cols R).1
  | x::l =>
    let Y := P.children x (reduce cols R).1
    reach (cachedRows cols Y) l

theorem reach_cons (hc : ∀ i, i ∈ cols)
    (x : X) (l : List X) (R : List (Row S ℚ)) :
    P.reach cols R (x::l) = P.reach cols (P.children x (basis R cols)) l := by
  rw [reach, cachedRows_spec, reduce_eq hc,
    show (cache cols : Row S ℚ → Row S ℚ) = id from funext (cache_eq hc)]
  simp

theorem test (hc : ∀ i, i ∈ cols) (R : List (Row S ℚ)) (l : List X) (hl : l.Nodup) :
    (∀ u ∈ P.reach cols R l, Machine.dot P.stop u = 0) ↔
      (∀ a, ∀ u ∈ R, Machine.dot P.stop (P.run a l u) = 0) := by
  classical
  induction l generalizing R with
  | nil =>
    rw [reach, reduce_eq hc, basis_test _ _ hc]
    exact ⟨fun h _ => h, fun h => h (fun _ => false)⟩
  | cons x l ih =>
    obtain ⟨hx,hl⟩ := List.nodup_cons.mp hl
    rw [P.reach_cons cols hc, ih _ hl]
    constructor
    · intro h a
      apply (basis_test R cols hc ((Machine.dot P.stop).comp (P.run a (x::l)))).mp
      exact fun u hu => h a _ (P.child_mem.mpr ⟨u,hu,a x,rfl⟩)
    · intro h a v hv
      obtain ⟨u, hu, b, rfl⟩ := P.child_mem.mp hv
      let c : X → Bool := fun y => if y = x then b else a y
      have hc' : P.run c l = P.run a l := P.run_agrees l c a fun y hy =>
        ite_eq_right (show y ≠ x from fun e => hx (e ▸ hy))
      have he := h c u (Pivot.subset _ LinearMap.id cols _ hu)
      rw [run, LinearMap.comp_apply, hc', show c x = b from ite_eq_left rfl] at he
      exact he

def zeroTest (o : Order X) : Bool :=
  (P.scaled.reach cols [P.scaled.start] o.vars).all fun u =>
    decide (Machine.dot P.scaled.stop u = 0)

theorem correct (hc : ∀ i, i ∈ cols) (o : Order X) :
    P.zeroTest cols o = true ↔ ∀ a, P.value o.vars a = 0 := by
  simp only [zeroTest, List.all_eq_true, decide_eq_true_eq,
    P.scaled.test cols hc _ _ o.unique, List.mem_singleton, forall_eq]
  exact forall_congr' fun a => P.zero_scaled_iff a _

theorem reach_mem (hc : ∀ i, i ∈ cols) {R : List (Row S ℚ)}
    {l : List X} (hl : l.Nodup) {u : Row S ℚ} (hu : u ∈ P.reach cols R l) :
    ∃ v ∈ R, ∃ a, P.run a l v = u := by
  classical
  induction l generalizing R with
  | nil =>
    rw [reach, reduce_eq hc] at hu
    exact ⟨u, Pivot.subset _ LinearMap.id cols _ hu, fun _ => false, rfl⟩
  | cons x l ih =>
    rw [P.reach_cons cols hc] at hu
    obtain ⟨hx,hl⟩ := List.nodup_cons.mp hl
    obtain ⟨z,hz,a,he⟩ := ih hl hu
    obtain ⟨v,hv,b,rfl⟩ := P.child_mem.mp hz
    let c : X → Bool := fun y => if y = x then b else a y
    refine ⟨v, Pivot.subset _ LinearMap.id cols _ hv, c, ?_⟩
    have hc' : P.run c l = P.run a l := P.run_agrees l c a fun y hy =>
      ite_eq_right (show y ≠ x from fun e => hx (e ▸ hy))
    rw [run, LinearMap.comp_apply, hc', show c x = b from ite_eq_left rfl, he]

theorem reach_width (hc : ∀ i, i ∈ cols) (R : List (Row S ℚ)) (l : List X) :
    (P.reach cols R l).length ≤ cols.length := by
  induction l generalizing R with
  | nil => rw [reach, reduce_eq hc]; exact Pivot.length _ _ _
  | cons x l ih => rw [P.reach_cons cols hc]; exact ih _

theorem reach_bits (hc : ∀ i, i ∈ cols) {l : List X} (hl : l.Nodup)
    {u : Row S ℚ} (hu : u ∈ P.scaled.reach cols [P.scaled.start] l) (j : S) :
    Integral (2^P.rowBits l) (u j) := by
  obtain ⟨v, hv, a, rfl⟩ := P.scaled.reach_mem cols hc hl hu
  obtain rfl := List.mem_singleton.mp hv
  exact P.scaled_path_bits a l j

omit [DecidableEq S] in
theorem initial_safe : Safe [P.scaled.start] (height cols.length (bits P.start))
    LinearMap.id cols := by
  apply basis_safe _ le_rfl
  intro u hu j
  obtain rfl := List.mem_singleton.mp hu
  exact clear _ j

theorem layer_safe (hc : ∀ i, i ∈ cols) {l : List X} (hl : l.Nodup) (x : X) :
    Safe (P.scaled.children x (P.scaled.reach cols [P.scaled.start] l))
      (height cols.length (P.rowBits (l ++ [x]))) LinearMap.id cols := by
  apply basis_safe _ le_rfl
  intro v hv j
  obtain ⟨u, hu, b, rfl⟩ := P.scaled.child_mem.mp hv
  apply (P.advance_bits (P.reach_bits cols hc hl hu) x b j).mono
  apply Nat.pow_le_pow_right (by decide)
  simp only [rowBits, encoding, List.map_append, List.map_singleton, List.sum_append,
    List.sum_singleton, List.length_append, List.length_singleton, Nat.succ_mul]
  omega

end PersistentTrace.RO.Rational.Program

namespace PersistentTrace.RO.Machine
open Rational
variable {S X : Type} [Fintype S] (P : Machine X ℚ S)

/-- The general rational product agrees with the signed specialization
on its original left and right boundary vectors. -/
def rational : Program X S where
  start := P.start
  step x z := P.step x z.1 z.2.1 z.2.2
  stop := P.stop

theorem rational_value (o : Order X) (a : X → Bool) :
    P.rational.value o.vars a = P.eval o a := by
  have he (l : List X) (u : S → ℚ) :
      Machine.dot P.stop (P.rational.run a l u) = Machine.dot (P.walk a l) u := by
    induction l generalizing u with
    | nil => rfl
    | cons x l ih =>
      rw [Program.run, LinearMap.comp_apply, ih, P.step_dot]
      rfl
  exact he o.vars P.start

end PersistentTrace.RO.Machine
