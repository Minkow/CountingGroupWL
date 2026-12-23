module
public import Proof.FourierVerifyMinor

@[expose] public section

/-!
A uniform bit bound for every rational appearing during pivot selection.
The exponent is polynomial in the number of columns and in the input
bit length. The argument includes the fractions used inside a pivot step.
-/
set_option autoImplicit false
namespace PersistentTrace.RO

/-- Both reduced components fit in k+1 magnitude bits. -/
def RationalSize (k : ℕ) (q : ℚ) := q.num.natAbs ≤ 2^k ∧ q.den ≤ 2^k

namespace RationalSize
variable {k l : ℕ} {q r : ℚ}

theorem mono (h : RationalSize k q) (e : k ≤ l) : RationalSize l q :=
  ⟨h.1.trans (Nat.pow_le_pow_right (by decide) e), h.2.trans (Nat.pow_le_pow_right (by decide) e)⟩

theorem of_div {x y : ℤ} (hx : x.natAbs ≤ 2^k) (hy : y.natAbs ≤ 2^k) (h : y ≠ 0) :
    RationalSize k ((x:ℚ)/y) := by
  have hy' : (y:ℚ) ≠ 0 := Int.cast_ne_zero.mpr h
  exact Integral.fraction hy' ⟨_, rfl, hy⟩ ⟨_, mul_div_cancel₀ _ hy', hx⟩

theorem mul (h : RationalSize k q) (g : RationalSize l r) : RationalSize (k+l) (q*r) := by
  have hq := h.1
  have hr := g.1
  have hm : RationalSize (k+l) (((q.num*r.num : ℤ):ℚ) / (((q.den:ℤ)*r.den : ℤ):ℚ)) := by
    apply of_div
    · rw [Int.natAbs_mul, pow_add]
      exact Nat.mul_le_mul hq hr
    · simp only [Int.natAbs_mul, Int.natAbs_natCast, pow_add]
      exact Nat.mul_le_mul h.2 g.2
    · exact mul_ne_zero (by exact_mod_cast q.den_ne_zero) (by exact_mod_cast r.den_ne_zero)
  simpa only [Int.cast_mul, Int.cast_natCast, ← div_mul_div_comm,
    Rat.num_div_den] using hm

theorem inv (h : RationalSize k q) (hq : q ≠ 0) : RationalSize k q⁻¹ := by
  rw [Rat.inv_def, Rat.divInt_eq_div]
  exact of_div (by simpa using h.2) h.1 (by intro hz; exact hq (by
    rw [← Rat.num_div_den q, hz]; simp))

theorem sub (h : RationalSize k q) (g : RationalSize l r) : RationalSize (k+l+1) (q-r) := by
  have hn : (q.num*r.den-r.num*q.den).natAbs ≤ 2^(k+l+1) := by
    apply (Int.natAbs_sub_le _ _).trans
    simp only [Int.natAbs_mul, Int.natAbs_natCast, pow_add, pow_one]
    rw [mul_two]
    exact Nat.add_le_add (Nat.mul_le_mul h.1 g.2) (by rw [mul_comm]; exact Nat.mul_le_mul h.2 g.1)
  have hd : ((q.den:ℤ)*r.den).natAbs ≤ 2^(k+l+1) := by
    rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
    exact (Nat.mul_le_mul h.2 g.2).trans (by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  have he := of_div hn hd (mul_ne_zero
    (by exact_mod_cast q.den_ne_zero) (by exact_mod_cast r.den_ne_zero))
  simp only [Int.cast_mul, Int.cast_sub, Int.cast_natCast] at he
  rw [mul_comm (r.num:ℚ) (q.den:ℚ), ← div_sub_div (q.num:ℚ) (r.num:ℚ) (by exact_mod_cast q.den_ne_zero : (q.den:ℚ) ≠ 0)
      (by exact_mod_cast r.den_ne_zero : (r.den:ℚ) ≠ 0), Rat.num_div_den, Rat.num_div_den] at he
  exact he
end RationalSize

namespace Pivot
open Integral History
def height (s b : ℕ) := (s+b)*s + 2*s + 2*b + 1

theorem det_power {k s B b : ℕ} (hk : k ≤ s) (hB : B ≤ 2^b) :
    detBound k B ≤ 2^((s+b)*s) := by
  have h1 : k.factorial ≤ 2^(s*s) := by
    rw [pow_mul]
    exact (Nat.factorial_le_pow k).trans
      ((Nat.pow_le_pow_left (hk.trans Nat.lt_two_pow_self.le) k).trans
        (Nat.pow_le_pow_right (Nat.pow_pos (by decide)) hk))
  rw [add_mul, pow_add]
  apply Nat.mul_le_mul h1
  rw [pow_mul]
  exact (Nat.pow_le_pow_left hB k).trans (Nat.pow_le_pow_right (Nat.pow_pos (by decide)) hk)

theorem num_power {k s B b : ℕ} (hk : k ≤ s) (hB : B ≤ 2^b) :
    numBound k B ≤ 2^(height s b) := by
  have hd := det_power hk hB
  have ht := hk.trans Nat.lt_two_pow_self.le
  let d := (s+b)*s
  have h₁ : detBound k B * B ≤ 2^(d+2*s+2*b) := by
    apply (Nat.mul_le_mul hd hB).trans
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by dsimp [d]; omega)
  have h₂ : k * (k * (B * detBound k B) * B) ≤ 2^(d+2*s+2*b) := by
    apply (Nat.mul_le_mul ht (Nat.mul_le_mul (Nat.mul_le_mul ht (Nat.mul_le_mul hB hd)) hB)).trans
    simp only [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by dsimp [d]; omega)
  rw [height, pow_succ, mul_two]
  exact Nat.add_le_add h₁ h₂

variable {S : Type}

/-- These are exactly the intermediates in the scalar update
u[j] - (u[i] / v[i]) * v[j]. -/
def StepShort (d : ℕ) (u v : Row S ℚ) (i j : S) :=
  RationalSize d (v i)⁻¹ ∧
  RationalSize (d+d) (u i * (v i)⁻¹) ∧
  RationalSize (d+d+d) (u i * (v i)⁻¹ * v j) ∧
  RationalSize (4*d+1) (u j - u i * (v i)⁻¹ * v j)

/-- Follow the very same pivot search as select, recording the bit
condition at each test and inside each update. -/
def Safe (L : List (Row S ℚ)) (d : ℕ) (r : Transform S ℚ) : List S → Prop
  | [] => ∀ u ∈ L, ∀ j, RationalSize d (r u j)
  | i::l =>
    (∀ u ∈ L, ∀ j, RationalSize d (r u j)) ∧
    match L.find? (fun u => decide (r u i ≠ 0)) with
    | none => Safe L d r l
    | some v => (∀ u ∈ L, ∀ j, StepShort d (r u) (r v) i j) ∧
        Safe L d ((erase i (r v)).comp r) l

variable {L : List (Row S ℚ)} {s b : ℕ}

theorem history_safe {r : Transform S ℚ} {I : Type} [Fintype I]
    (H : History L r I) (l : List S) (hk : Fintype.card I + l.length ≤ s)
    (hL : ∀ u ∈ L, ∀ j, Integral (2^b) (u j)) :
    Safe L (height s b) r l := by
  classical
  induction l generalizing I r with
  | nil =>
    rw [Safe]
    intro u hu j
    obtain ⟨hn, hd⟩ := H.residual Nat.one_le_two_pow hL hu j
    have hi : Fintype.card I ≤ s := by simpa using hk
    exact ⟨hn.trans (num_power hi le_rfl),
      (hd.trans (det_power hi le_rfl)).trans (Nat.pow_le_pow_right (by decide) (by
        unfold height; omega))⟩
  | cons i l ih =>
    rw [List.length_cons] at hk
    have hr (u) (hu : u ∈ L) (j) : RationalSize (height s b) (r u j) := by
      obtain ⟨hn, hd⟩ := H.residual Nat.one_le_two_pow hL hu j
      have hi : Fintype.card I ≤ s := by omega
      exact ⟨hn.trans (num_power hi le_rfl),
        (hd.trans (det_power hi le_rfl)).trans (Nat.pow_le_pow_right (by decide) (by
          unfold height; omega))⟩
    rw [Safe]
    refine ⟨hr, ?_⟩
    split
    · exact ih H (by omega)
    · rename_i v h
      have hv : v ∈ L := List.mem_of_find?_eq_some h
      have hi : r v i ≠ 0 := by simpa using List.find?_some h
      refine ⟨?_, ih (H.next v i hv hi) (by rw [Fintype.card_option]; omega)⟩
      intro u hu j
      have hin := (hr v hv i).inv hi
      have hmul := (hr u hu i).mul hin
      have hprod := hmul.mul (hr v hv j)
      exact ⟨hin, hmul, hprod, ((hr u hu j).sub hprod).mono (by omega)⟩

theorem basis_safe (l : List S) (hs : l.length ≤ s)
    (hL : ∀ u ∈ L, ∀ j, Integral (2^b) (u j)) :
    Safe L (height s b) LinearMap.id l :=
  history_safe (History.initial _) l (by simp [hs]) hL

end Pivot

namespace Machine
open Pivot
variable {S X : Type} [Fintype S] (P : Machine X ℚ S)

theorem layer_safe (coords : List S) {l : List X} (hl : l.Nodup) (x : X) :
    Safe (P.children x (P.scan coords [P.start] l))
      (height coords.length (Nat.clog 2 (Fintype.card S) * (l.length+1))) LinearMap.id coords := by
  apply basis_safe coords le_rfl
  intro u hu j
  apply (P.candidate_small coords hl x hu j).mono
  rw [pow_mul]
  exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _

end Machine
end PersistentTrace.RO
