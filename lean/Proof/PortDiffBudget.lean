module
public import Proof.PortDiffROPair
public import Proof.PortDiffPCFamily

@[expose] public section

/-! A common polynomial line bound for the finite-difference scripts.
The number of native variables dominates the single prime. The two
guarded choices use primes at most thirteen. -/

noncomputable section
namespace PersistentTrace.Differences.Programs
set_option autoImplicit false
set_option synthInstance.maxSize 512
open RO Native Encoding Pattern Family Synch
open scoped Classical

def testsCap (x D : ℕ) := (x+1)^D * (x+x+4)

theorem local_bound (x : ℕ) (hx : 0 < x) :
    testsCap x 8 + localCost x (x+13) 8 ≤ testsCap x 17 := by
  obtain ⟨x,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hx.ne'
  unfold testsCap localCost extraTests rankCap testStep stage last pairCost finishCost
    eliminationCost assignmentCost spanCost productCost unaryCost sumCost queryCost branchCost
  rw [show x.succ + 13 - 1 = x + 13 by omega, Nat.succ_eq_add_one]
  ring_nf
  omega

theorem synchronized_bound (x : ℕ) (hx : 0 < x) :
    testsCap x 8 + synchronizedCost x 13 ≤ testsCap x 17 := by
  obtain ⟨x,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hx.ne'
  unfold testsCap synchronizedCost embeddedCost rowBudget localCost extraTests rankCap
    testStep stage last pairCost finishCost eliminationCost assignmentCost spanCost
    productCost unaryCost sumCost queryCost branchCost
  rw [Nat.succ_eq_add_one]
  ring_nf
  omega

section Bounds
variable {U V : Type} [Fintype U] [Fintype V] [Nonempty U] [Nonempty V]
    {K : Type} [Field K] {extra : MvPolynomial (U × V) K → Prop} {D p : ℕ}
local notation "x" => Fintype.card (U × V)

theorem tests_bound_eight (hd : D ≤ 8) : testsBudget U V D ≤ testsCap x 8 :=
  tests_bound.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.succ_pos _) hd))

theorem local_scripts (hd : D ≤ 8) (hp : p ≤ x)
    (h : ∀ o : RO.Order (U × V), ∃ t, (program o (room p) (room_pos p) extra).Script (1::t) ∧
      (1::t).length ≤ testsBudget U V D + localCost x p D) : Scripts extra p 17 := by
  intro o
  obtain ⟨l,hl,hs⟩ := h o
  have he : localCost x p D ≤ localCost x (x+13) 8 := by
    have hq : p ≤ x+13 := by omega
    unfold localCost extraTests testStep rankCap
    gcongr
  refine ⟨room_pos p,l,hl,hs.trans ?_⟩
  exact (Nat.add_le_add (tests_bound_eight hd) he).trans
    ((local_bound _ Fintype.card_pos).trans (Nat.le_add_right _ _))

theorem sync_scripts (hd : D ≤ 8)
    (h : ∀ o : RO.Order (U × V), ∃ t, (program o (room 13) (room_pos 13) extra).Script (1::t) ∧
      (1::t).length ≤ testsBudget U V D + synchronizedCost x 13) : Scripts extra 13 17 := by
  intro o
  obtain ⟨l,hl,hs⟩ := h o
  refine ⟨room_pos 13,l,hl,hs.trans ?_⟩
  exact (Nat.add_le_add_right (tests_bound_eight hd) _).trans
    ((synchronized_bound _ Fintype.card_pos).trans (Nat.le_add_right _ _))

end Bounds

variable {n t : Type} [Fintype n] [DecidableEq n] [Fintype t] [DecidableEq t]
universe u

section Class
variable {p : ℕ} [Fact p.Prime] (A : t → Matrix n n (ZMod p)) (b : t) (i : n)
    [Fintype (Table A b i 0)] [Fintype (Table A b i 1)]
local notation "G₀" => Table A b i 0
local notation "G₁" => Table A b i 1

theorem prime_bound : p ≤ Fintype.card (G₀ × G₁) := by
  let _ : Nonempty n := ⟨i⟩
  rw [Fintype.card_prod]
  apply le_trans _ (Nat.le_mul_of_pos_right _ Fintype.card_pos)
  rw [← Nat.card_eq_fintype_card, order, ZMod.card]
  exact Nat.le_self_pow (Fintype.card_pos.trans_le (exponent_bounds A b Fintype.card_pos).1).ne' p

theorem class_matching {k : Type u} [Field k] (hp : 2 < p)
    (ha : Data (delta A) cost) (hc : ringChar k = p) :
    Fourier.PC (Tables G₀ G₁ k) (Fourier.Degree 5) 1 := by
  have _ : CharP k p := by rw [← hc]; infer_instance
  obtain ⟨l,h,_⟩ := matching_pc A b i k hp ha
  exact h.sound List.mem_cons_self

theorem class_scripts (hp : 2 < p) (ha : Data (delta A) cost) (K : Type) [Field K] :
    Scripts (triple (F := K) (A := G₀) (B := G₁)) p 17 :=
  local_scripts (D := 5) (by decide) (prime_bound A b i) (fun o => matching_ro A b i K o hp ha)

theorem class_graph_scripts (hp : 2 < p) (ha : Data (delta A) cost)
    (hc : Fintype.card G₀ = Fintype.card G₁) (hg : 2 < Fintype.card G₀)
    (K : Type) [Field K] :
    Scripts (Native.pair (F := K) (Port.graph G₀) (Port.graph G₁)) p 17 := by
  have hi : Function.Injective (Port.elemPair (G := G₀) (H := G₁)) :=
    fun _ _ he => Prod.ext (Port.Vertex.elem.inj (congrArg Prod.fst he))
      (Port.Vertex.elem.inj (congrArg Prod.snd he))
  exact local_scripts le_rfl ((prime_bound A b i).trans (Fintype.card_le_of_injective _ hi))
    (fun o => matching_graph_ro A b i K o hp ha hc hg)
end Class

section Synchronized
variable (A : t → Matrix n n (ZMod 7)) (B : t → Matrix n n (ZMod 13))
    (b : t) (i j : n)
local notation "L₁" => layer A b i
local notation "L₂" => layer B b j
local notation "G₀" => Source L₁ L₂
local notation "G₁" => Target L₁ L₂
variable [Fintype (Source (layer A b i) (layer B b j))]
    [Fintype (Target (layer A b i) (layer B b j))]

theorem pair_scripts (hA : Data (delta A) cost) (hB : Data (delta B) cost)
    (hc : Fintype.card G₀ = Fintype.card G₁) (hg : 2 < Fintype.card G₀)
    (K : Type) [Field K] :
    Scripts (triple (F := K) (A := G₀) (B := G₁)) 13 17 ∧
    Scripts (Native.pair (F := K) (Port.graph G₀) (Port.graph G₁)) 13 17 :=
  ⟨sync_scripts (D := 6) (by decide) (fun o => synchronized_ro A B b i j K o hA hB),
    sync_scripts le_rfl (fun o => synchronized_graph_ro A B b i j K o hA hB hc hg)⟩
end Synchronized

end PersistentTrace.Differences.Programs
