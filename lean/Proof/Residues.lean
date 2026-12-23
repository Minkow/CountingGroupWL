module
public import Proof.Pin
public import Proof.Extension

@[expose] public section

/-! Addition of two modular equations over an arbitrary proof field.
The only nonlinear simplification is an identity of functions on the
entire cube. No equation of the input system is used in that identity. -/
noncomputable section
namespace PersistentTrace.RO
set_option autoImplicit false
open scoped Classical
open PersistentTrace.RO.System
variable {X F R : Type} [Field F] [Field R] [Fintype R]

def room (q : ℕ) := 4 * (q + 1)^3

theorem room_bound (q : ℕ) :
    3 * (q + 1) ≤ room q ∧ q * (q+1) ≤ room q ∧ 1 + q^2 ≤ room q ∧
    room q ≤ 32 * q^3 + 4 * (if q = 0 then 1 else 0) := by
  have le1 : (q+1) ≤ (q+1)^3 := by
    simpa using Nat.pow_le_pow_right (show 0 < q+1 by omega) (show 1 ≤ 3 by decide)
  have le2 : (q+1)^2 ≤ (q+1)^3 := Nat.pow_le_pow_right (by omega) (by decide)
  unfold room
  constructor
  · omega
  constructor
  · rw [Nat.mul_add q, Nat.mul_one, ← sq]
    rw [add_sq] at le2
    omega
  constructor
  · rw [add_sq] at le2; omega
  by_cases h : q = 0
  · simp [h]
  have hq : q+1 ≤ 2*q := by omega
  have he := Nat.pow_le_pow_left hq 3
  rw [mul_pow] at he
  omega

omit [Field R] in
theorem max_width [Nonempty R] : room (Fintype.card R) ≤ 32 * (Fintype.card R)^3 := by
  have := (room_bound (Fintype.card R)).2.2.2
  simpa [Fintype.card_ne_zero] using this

def reject (F : Type) [Field F] (L : Module.Dual R (X → R)) : Fn X F :=
  1 - accepts F (fun b => L (Fourier.bit R b))

variable [Fintype X]

theorem test_width (o : Order X) (L : Module.Dual R (X → R)) :
    Width o (Fintype.card R) (accepts F fun b => L (Fourier.bit R b)) := by
  let w := fun x (u : Bool) => L (Pi.single x (if u then (1 : R) else 0))
  have e : (fun b => L (Fourier.bit R b)) = fun b => 0 + ∑ x, w x (b x) := by
    ext b
    change L (Fourier.bit R b) = 0 + ∑ x, L (Pi.single x (Fourier.bit R b x))
    rw [zero_add, ← map_sum, LinearMap.sum_single_apply]
  rw [e]
  exact width_accepts o _ _

theorem reject_width (o : Order X) (L : Module.Dual R (X → R)) :
    Width o (Fintype.card R + 1) (reject F L) := by
  rw [Nat.add_comm]
  exact (width_one o).sub (test_width o L)

omit [Fintype R] [Fintype X] in
theorem reject_add (M : Fn X F) (L L' : Module.Dual R (X → R)) :
    (M * reject F L + M * reject F L' * accepts F (fun b => L (Fourier.bit R b))) *
      reject F (L + L') = M * reject F (L + L') := by
  ext b
  simp only [reject, accepts, Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.one_apply,
    LinearMap.add_apply]
  by_cases hx : L (Fourier.bit R b) = 0 <;>
    by_cases hy : L' (Fourier.bit R b) = 0 <;> simp [hx,hy]

variable {C : System X F} {S : Pool X F} {M : Fn X F} {n m : ℕ}
variable {L L' : Module.Dual R (X → R)}

theorem cost_add_rows (hv : room (Fintype.card R) ≤ C.width) (hm : Width C.order 1 M)
    (h : C.Cost S n (M * reject F L)) (h' : C.Cost S m (M * reject F L')) :
    C.Cost S (n + m + 3) (M * reject F (L+L')) := by
  obtain ⟨a,b,c,_⟩ := room_bound (Fintype.card R)
  let A := accepts F fun x => L (Fourier.bit R x)
  let B := accepts F fun x => L' (Fourier.bit R x)
  have aw : Width C.order (Fintype.card R) A := test_width _ _
  have bw : Width C.order (Fintype.card R) B := test_width _ _
  have h₁ := h'.mul (aw.mono (by omega)) (((hm.mul (reject_width _ _)).mul aw).mono
    (by rw [one_mul, Nat.mul_comm]; omega))
  have e : M * reject F L + M * reject F L' * A = M * (1 - A*B) := by
    change M * (1-A) + M * (1-B) * A = _
    ring
  have h₂ := h.add h₁ (by
    rw [e]; exact (hm.mul ((width_one _).sub (aw.mul bw))).mono
      (by rw [one_mul, ← sq]; omega))
  have h₃ := h₂.mul ((reject_width C.order (F := F) (L+L')).mono (by omega)) (by
    rw [reject_add]
    exact (hm.mul (reject_width _ _)).mono (by omega))
  rw [reject_add] at h₃
  exact h₃.mono (by omega)

theorem cost_sum_rows {ι : Type} (hv : room (Fintype.card R) ≤ C.width)
    (hm : Width C.order 1 M) (s : Finset ι) (u : ι → Module.Dual R (X → R))
    (h : ∀ i ∈ s, C.Cost S n (M * reject F (u i))) :
    C.Cost S (1 + s.card * (n+3)) (M * reject F (∑ i ∈ s, u i)) := by
  induction s using Finset.induction_on with
  | empty =>
    have he : reject F (0 : Module.Dual R (X → R)) = 0 := by
      ext; simp [reject, accepts]
    simpa only [Finset.card_empty, Finset.sum_empty, zero_mul, add_zero, he, mul_zero]
      using Cost.zero C S
  | @insert i s hi ih =>
    have h' := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, Nat.add_mul, one_mul]
    exact (cost_add_rows hv hm (h i (Finset.mem_insert_self _ _)) h').mono (by omega)

end PersistentTrace.RO
