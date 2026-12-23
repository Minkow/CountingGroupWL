module
public import Proof.FourierVerifyBits

@[expose] public section

/-!
The rational programs here have signed integral entries. No denominator
is introduced along a genuine path of Boolean choices. Retaining actual
reachable rows prevents elimination coefficients from being propagated.
-/
set_option autoImplicit false
namespace PersistentTrace.RO

def Integral (B : ℕ) (q : ℚ) : Prop := ∃ z : ℤ, q = z ∧ z.natAbs ≤ B

namespace Integral
variable {q r : ℚ} {B D : ℕ}

theorem signed (h : Signed q) : Integral 1 q := by
  rcases h with rfl|rfl|rfl
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · exact ⟨-1, by simp⟩

theorem mul (h : Integral B q) (k : Integral D r) : Integral (B*D) (q*r) := by
  obtain ⟨z,rfl,hz⟩ := h
  obtain ⟨w,rfl,hw⟩ := k
  exact ⟨z*w, by simp, by rw [Int.natAbs_mul]; exact Nat.mul_le_mul hz hw⟩

theorem times (h : Integral B q) (k : Signed r) : Integral B (q*r) := by
  simpa using h.mul (signed k)

theorem sum {S : Type} [Fintype S] {f : S → ℚ} (h : ∀ i, Integral B (f i)) :
    Integral (Fintype.card S * B) (∑ i, f i) := by
  choose z hz hB using h
  refine ⟨∑ i, z i, by simp [hz], (Int.natAbs_sum_le _ _).trans ?_⟩
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hB i)

theorem bits (h : Integral B q) (hB : B ≤ 2^D) :
    q.den = 1 ∧ q.num.natAbs < 2^(D+1) := by
  obtain ⟨z, rfl, hz⟩ := h
  rw [Rat.den_intCast, Rat.num_intCast, pow_succ]
  have hp : 0 < (2:ℕ)^D := Nat.pow_pos (by decide)
  exact ⟨rfl, by omega⟩

end Integral

namespace Machine
open Pivot
variable {S X : Type} [Fintype S] (P : Machine X ℚ S)

theorem advance_small {u : Row S ℚ} {B : ℕ} (hu : ∀ i, Integral B (u i))
    (x : X) (b : Bool) (j : S) :
    Integral (Fintype.card S * B) (P.advance x b u j) :=
  Integral.sum (f := fun i => u i * P.step x b i j)
    (fun i => (hu i).times (P.step_ok x b i j))

theorem path_small {u : Row S ℚ} {B : ℕ} (hu : ∀ i, Integral B (u i))
    (a : X → Bool) (l : List X) (j : S) :
    Integral (Fintype.card S ^ l.length * B) (P.path a u l j) := by
  induction l generalizing B u with
  | nil => simpa [path] using hu j
  | cons x l ih =>
    rw [path, List.length_cons, pow_succ, mul_assoc]
    exact ih (P.advance_small hu x (a x))

theorem scan_small (coords : List S) {l : List X} (hl : l.Nodup) {u : Row S ℚ}
    (hu : u ∈ P.scan coords [P.start] l) (j : S) :
    Integral (Fintype.card S ^ l.length) (u j) := by
  obtain ⟨v, hv, a, rfl⟩ := P.scan_mem coords hl hu
  obtain rfl := List.mem_singleton.mp hv
  simpa using P.path_small (fun i => Integral.signed (P.start_ok i)) a l j

theorem candidate_small (coords : List S) {l : List X} (hl : l.Nodup) (x : X)
    {v : Row S ℚ} (hv : v ∈ P.children x (P.scan coords [P.start] l)) (j : S) :
    Integral (Fintype.card S ^ (l.length+1)) (v j) := by
  obtain ⟨u, hu, b, rfl⟩ := P.child_mem.mp hv
  rw [pow_succ']
  exact P.advance_small (P.scan_small coords hl hu) x b j

theorem output_small (coords : List S) (o : Order X) {u : Row S ℚ}
    (hu : u ∈ P.scan coords [P.start] o.vars) :
    Integral (Fintype.card S ^ (o.vars.length+1)) (dot P.stop u) := by
  rw [pow_succ']
  exact Integral.sum (f := fun i => u i * P.stop i)
    (fun i => (P.scan_small coords o.unique hu i).times (P.stop_ok i))

theorem candidate_bits (coords : List S) {l : List X} (hl : l.Nodup) (x : X)
    {v : Row S ℚ} (hv : v ∈ P.children x (P.scan coords [P.start] l)) (j : S) :
    (v j).den = 1 ∧ (v j).num.natAbs < 2^(Nat.clog 2 (Fintype.card S) * (l.length+1) + 1) := by
  apply (P.candidate_small coords hl x hv j).bits
  rw [Nat.pow_mul]
  exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _

end Machine
end PersistentTrace.RO
