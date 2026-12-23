module
public import Proof.FourierVerifyBasis

@[expose] public section

/-!
Deterministic reachable-span equality on the full Boolean cube.
The order is variable-oblivious, so after the first test every assignment
on the remaining variables can be extended by either first bit.
-/
set_option autoImplicit false
namespace PersistentTrace.RO.Machine
open Pivot
variable {X S F : Type} [Field F] [Fintype S]

def advance (P : Machine X F S) (x : X) (b : Bool) : Transform S F where
  toFun u j := ∑ i, u i * P.step x b i j
  map_add' u v := by
    ext j
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' c u := by
    ext j
    simp [Finset.mul_sum, mul_assoc]

def dot (z : Row S F) : Row S F →ₗ[F] F where
  toFun u := ∑ i, u i * z i
  map_add' u v := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c u := by simp [Finset.mul_sum, mul_assoc]

variable (P : Machine X F S)

theorem step_dot (x : X) (l : List X) (b : X → Bool) (u : Row S F) :
    dot (P.walk b (x::l)) u = dot (P.walk b l) (P.advance x (b x) u) := by
  change (∑ i, u i * P.walk b (x::l) i) =
    ∑ j, (∑ i, u i * P.step x (b x) i j) * P.walk b l j
  simp only [walk, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

theorem walk_agrees (l : List X) (a b : X → Bool) (e : ∀ x ∈ l, a x = b x) :
    P.walk a l = P.walk b l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    ext i
    simp only [walk, e x List.mem_cons_self, ih (fun y hy => e y (List.mem_cons_of_mem x hy))]

def children (x : X) (R : List (Row S F)) : List (Row S F) :=
  R.map (P.advance x false) ++ R.map (P.advance x true)

theorem child_mem {x : X} {R : List (Row S F)} {v : Row S F} :
    v ∈ P.children x R ↔ ∃ u ∈ R, ∃ b, P.advance x b u = v := by
  simp only [children, List.mem_append, List.mem_map]
  constructor
  · rintro (⟨u, hu, e⟩ | ⟨u, hu, e⟩)
    · exact ⟨u, hu, false, e⟩
    · exact ⟨u, hu, true, e⟩
  · rintro ⟨u, hu, _|_, e⟩
    · exact .inl ⟨u, hu, e⟩
    · exact .inr ⟨u, hu, e⟩

theorem split_test (x : X) (l : List X) (hx : x ∉ l) (R : List (Row S F)) :
    (∀ b, ∀ v ∈ P.children x R, dot (P.walk b l) v = 0) ↔
    (∀ b, ∀ u ∈ R, dot (P.walk b (x::l)) u = 0) := by
  classical
  constructor
  · intro h b u hu
    rw [P.step_dot]
    exact h b _ ((P.child_mem).mpr ⟨u, hu, _, rfl⟩)
  · intro h b v hv
    obtain ⟨u, hu, c, rfl⟩ := P.child_mem.mp hv
    let a : X → Bool := fun y => if y = x then c else b y
    have he : P.walk a l = P.walk b l := P.walk_agrees _ _ _ fun y hy =>
      ite_eq_right (show y ≠ x from fun eq => hx (eq ▸ hy))
    have ha := h a u hu
    rw [P.step_dot, he, show a x = c from ite_eq_left rfl] at ha
    exact ha

variable [DecidableEq F] (coords : List S)

/-- A scan stores only a basis after each layer. -/
def scan (R : List (Row S F)) : List X → List (Row S F)
  | [] => basis R coords
  | x::l => scan (P.children x (basis R coords)) l

theorem scan_test (hc : ∀ i, i ∈ coords) (R : List (Row S F)) (l : List X) (hl : l.Nodup) :
    (∀ u ∈ P.scan coords R l, dot P.stop u = 0) ↔
    (∀ b, ∀ u ∈ R, dot (P.walk b l) u = 0) := by
  induction l generalizing R with
  | nil =>
    rw [scan, basis_test _ _ hc]
    exact ⟨fun h _ => h, fun h => h (fun _ => false)⟩
  | cons x l ih =>
    obtain ⟨hx, hl⟩ := List.nodup_cons.mp hl
    rw [scan, ih _ hl, P.split_test x l hx]
    exact forall_congr' fun b => basis_test _ _ hc _

def zeroTest (o : Order X) : Bool :=
  (P.scan coords [P.start] o.vars).all fun u => decide (dot P.stop u = 0)

theorem zeroTest_iff (hc : ∀ i, i ∈ coords) (o : Order X) :
    P.zeroTest coords o = true ↔ P.eval o = 0 := by
  simp only [zeroTest, List.all_eq_true, decide_eq_true_eq, P.scan_test coords hc _ _ o.unique,
    List.mem_singleton, forall_eq]
  exact ⟨fun h => funext h, fun h b => congrFun h b⟩

/-- A genuine path of bit choices, without any row operations. -/
def path (b : X → Bool) (u : Row S F) : List X → Row S F
  | [] => u
  | x :: l => path b (P.advance x (b x) u) l

omit [DecidableEq F] in
theorem path_agrees (l : List X) (a b : X → Bool) (u : Row S F)
    (h : ∀ x ∈ l, a x = b x) : P.path a u l = P.path b u l := by
  induction l generalizing u with
  | nil => rfl
  | cons x l ih =>
    rw [path, path, h _ List.mem_cons_self, ih _ (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem scan_mem {R : List (Row S F)} {l : List X} (hl : l.Nodup) {u : Row S F}
    (hu : u ∈ P.scan coords R l) : ∃ v ∈ R, ∃ b, P.path b v l = u := by
  classical
  induction l generalizing R with
  | nil => exact ⟨u, Pivot.subset R LinearMap.id coords u hu, fun _ => false, rfl⟩
  | cons x l ih =>
    rw [scan] at hu
    obtain ⟨hx, hl⟩ := List.nodup_cons.mp hl
    obtain ⟨w, hw, b, hb⟩ := ih hl hu
    obtain ⟨v, hv, c, rfl⟩ := P.child_mem.mp hw
    let a : X → Bool := fun y => if y = x then c else b y
    refine ⟨v, Pivot.subset _ LinearMap.id coords _ hv, a, ?_⟩
    rw [path, show a x = c from ite_eq_left rfl]
    exact (P.path_agrees l a b _ fun y hy =>
      ite_eq_right (show y ≠ x from fun e => hx (e ▸ hy))).trans hb

theorem scan_width (R : List (Row S F)) (l : List X) :
    (P.scan coords R l).length ≤ coords.length := by
  induction l generalizing R with
  | nil => exact Pivot.length _ _ _
  | cons x l ih => rw [scan]; exact ih _

theorem scan_independent (R : List (Row S F)) (l : List X) :
    (P.scan coords R l).Nodup ∧ LinearIndepOn F id {u | u ∈ P.scan coords R l} := by
  induction l generalizing R with
  | nil => exact Pivot.independent R LinearMap.id coords
  | cons x l ih => rw [scan]; exact ih _

theorem candidates_width (x : X) (R : List (Row S F)) :
    (P.children x (basis R coords)).length ≤ 2 * coords.length := by
  simp only [children, List.length_append, List.length_map, two_mul]
  exact Nat.add_le_add (Pivot.length _ _ _) (Pivot.length _ _ _)

end PersistentTrace.RO.Machine
