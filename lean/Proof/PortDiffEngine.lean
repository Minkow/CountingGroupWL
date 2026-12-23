module
public import Proof.PortDiffRows

@[expose] public section

/-! A shared calculation for PC and for modular row tests. The index
`none` denotes the permanent guard and `some (h,b)` adds precisely one
temporary image. The pool operation records all basis rows of a finished
stage once. Its size is added, never multiplied, at later stages. -/

noncomputable section
namespace PersistentTrace.Differences
set_option autoImplicit false
open Module
open scoped Classical

/-- Costs count extra lines relative to an existing proof pool. -/
structure Engine (K A B R S : Type) [Field K] [AddCommGroup R] [Module K R] where
  cost : S → ℕ → Option (A × B) → R → Prop
  size : S → ℕ
  removeCost : ℕ → ℕ
  mono : ∀ {s n m t x}, cost s n t x → n ≤ m → cost s m t x
  zero : ∀ s t, cost s 1 t 0
  add : ∀ {s n m t x y}, cost s n t x → cost s m t y → cost s (n+m+3) t (x+y)
  scale : ∀ {s n t x}, ∀ a : K, cost s n t x → cost s (n+1) t (a • x)
  weaken : ∀ {s n x}, ∀ h b, cost s n none x → cost s (n+1) (some (h,b)) x
  remove : ∀ {s n x}, ∀ h, (∀ b, cost s n (some (h,b)) x) → cost s (removeCost n) none x
  batch : ∀ (I : Type) [Fintype I] (s : S) (n : ℕ) (r : I → R),
    (∀ i, cost s n none (r i)) →
    ∃ u : S, size u ≤ size s + Fintype.card I * n ∧ ∀ i, cost u 0 none (r i)

variable {K A B R S I : Type} [Field K] [AddCommGroup R] [Module K R]

def sumCost (m n : ℕ) := 1 + m * (n + 4)

namespace Engine
variable (E : Engine K A B R S)

theorem combine {s : S} {n : ℕ} {t : Option (A × B)} (U : Finset I) (c : I → K) (r : I → R)
    (h : ∀ i ∈ U, E.cost s n t (r i)) :
    E.cost s (sumCost U.card n) t (∑ i ∈ U, c i • r i) := by
  induction U using Finset.induction_on with
  | empty => simpa [sumCost] using E.zero s t
  | @insert i U hi ih =>
    have h₀ := ih (fun j hj => h _ (Finset.mem_insert_of_mem hj))
    have h₁ := E.scale (c i) (h i (Finset.mem_insert_self _ _))
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    exact E.mono (E.add h₁ h₀) (by unfold sumCost; rw [Nat.succ_mul]; omega)

theorem combine_all [Fintype I] {s : S} {n : ℕ} {t : Option (A × B)}
    (c : I → K) (r : I → R) (h : ∀ i, E.cost s n t (r i)) :
    E.cost s (sumCost (Fintype.card I) n) t (∑ i, c i • r i) := by
  simpa only [Finset.card_univ] using E.combine Finset.univ c r (fun i _ => h i)

variable [Mul A] [Fintype A]

theorem apply_rows {s : S} {n : ℕ} {t : Option (A × B)} (l : List A) (r : A → R)
    (h : ∀ x, E.cost s n t (r x)) (x : A) :
    E.cost s (sumCost (Fintype.card A) n) t (onRows (K := K) l r x) := by
  rw [onRows_sum]
  exact E.combine_all _ _ h

end Engine

variable {V W : Type} [AddCommGroup V] [AddCommGroup W] [Mul A]

/-- The two local tests are the sole group-facing premises. Rows are
linear in the function being pulled back. -/
structure Inputs (E : Engine K A B R S) (q : A → V) (q' : B → W) where
  P : (W → K) →ₗ[K] (A → R)
  ref : R
  localCost : ℕ
  initial : ∀ s x, E.cost s localCost none
    (P (deltaZero K W) x - deltaZero K V (q x) • ref)
  move : ∀ s h b x f, E.cost s localCost (some (h,b))
    (P f (x*h) - P (translate (q' b) f) x)

namespace Inputs
variable [Fintype A] [Fintype W]
variable {E : Engine K A B R S} {q : A → V} {q' : B → W} (T : Inputs E q q')

def basisCost (W : Type) [Fintype W] := sumCost (Fintype.card W) 0

def entryCost (_T : Inputs E q q') :=
  E.removeCost (sumCost (Fintype.card A) _T.localCost + (basisCost W + 1) + 3)

def stageCost (_T : Inputs E q q') :=
  (Fintype.card A * Fintype.card W) * _T.entryCost

def lastCost (_T : Inputs E q q') :=
  basisCost W + (sumCost (Fintype.card A) _T.localCost + 1) + 3

private theorem entry (s : S) (l : List A) (h : A)
    (ih : ∀ f ∈ killed K W l.length, ∀ x,
      E.cost s (basisCost W) none (onRows (K := K) l (T.P f) x))
    (f : W → K) (hf : f ∈ killed K W (l.length+1)) (x : A) :
    E.cost s T.entryCost none (onRows (K := K) (h::l) (T.P f) x) := by
  apply E.remove h
  intro b
  let v := q' b
  let r := step (K := K) h (T.P f) - T.P (diff v f)
  have hr (a : A) : E.cost s T.localCost (some (h,b)) (r a) := by
    have he : r a = T.P f (a*h) - T.P (translate v f) a := by
      change step (K := K) h (T.P f) a - T.P ((translate (K := K) v - 1) f) a = _
      rw [step_apply, LinearMap.sub_apply, one_apply_eq_self, map_sub, Pi.sub_apply]
      abel
    rw [he]
    exact T.move s h b a f
  have hm := E.apply_rows l r hr x
  have hs := E.weaken h b (ih _ (killed_step hf v) x)
  have ha := E.add hm hs
  unfold r at ha
  rw [map_sub, Pi.sub_apply, sub_add_cancel] at ha
  exact ha

/-- A stage exposes only a basis of the function space. Linear
interpolation recovers any requested function with a uniform extra cost. -/
theorem descend (s₀ : S) (l : List A) :
    ∃ s : S, E.size s ≤ E.size s₀ + l.length * T.stageCost ∧
      ∀ f ∈ killed K W l.length, ∀ x,
        E.cost s (basisCost W) none (onRows (K := K) l (T.P f) x) := by
  induction l with
  | nil =>
    refine ⟨s₀, by simp, ?_⟩
    intro f hf x
    rw [killed_zero hf, map_zero, onRows_nil, Pi.zero_apply]
    exact E.mono (E.zero _ _) (by unfold basisCost sumCost; omega)
  | cons h l ih =>
    obtain ⟨s, hs, ih⟩ := ih
    let H := killed K W (l.length + 1)
    let β := finBasis K H
    let J := Fin (finrank K H)
    let r : A × J → R := fun i => onRows (K := K) (h::l) (T.P (β i.2).val) i.1
    obtain ⟨u, hu, hr⟩ := E.batch (A × J) s T.entryCost r (fun i =>
      T.entry s l h ih (β i.2).val (β i.2).property i.1)
    have hj : Fintype.card J ≤ Fintype.card W := by
      rw [Fintype.card_fin]
      exact killed_dimension _ K
    refine ⟨u, ?_, ?_⟩
    · rw [Fintype.card_prod] at hu
      have hm := Nat.mul_le_mul_right T.entryCost (Nat.mul_le_mul_left (Fintype.card A) hj)
      rw [List.length_cons, Nat.succ_mul, stageCost]
      unfold stageCost at hs
      omega
    intro f hf x
    let y : H := ⟨f,hf⟩
    let M := (LinearMap.proj x).comp ((onRows (K := K) (h::l)).comp (T.P.comp H.subtype))
    have he : M y = ∑ i : J, β.repr y i • r (x,i) := by
      have hrep := congrArg M (β.sum_repr y)
      rw [map_sum] at hrep
      simp only [map_smul] at hrep
      exact hrep.symm
    change E.cost u (basisCost W) none (M y)
    rw [he]
    exact E.mono (E.combine_all _ _ (fun i => hr (x,i)))
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ hj) _)

theorem collapse (s₀ : S) (l : List A) (x₀ : A)
    (hl : onRows (K := K) l (deltaZero K V ∘ q) = 1)
    (hm : deltaZero K W ∈ killed K W l.length) :
    ∃ s : S, E.size s ≤ E.size s₀ + l.length * T.stageCost ∧
      E.cost s T.lastCost none T.ref := by
  obtain ⟨s,hs,h⟩ := T.descend s₀ l
  refine ⟨s, hs, ?_⟩
  let r := T.P (deltaZero K W) - (fun x => (deltaZero K V ∘ q) x • T.ref)
  have h₁ := E.apply_rows l r (T.initial s) x₀
  unfold r at h₁
  rw [map_sub, Pi.sub_apply, onRows_smul, hl, Pi.one_apply, one_smul] at h₁
  have h₂ := E.add (h _ hm x₀) (E.scale (-1) h₁)
  rw [neg_one_smul, neg_sub, add_sub_cancel] at h₂
  exact h₂

theorem rank_collapse {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    [Module (ZMod p) W] [FiniteDimensional (ZMod p) V] [FiniteDimensional (ZMod p) W]
    [Module (ZMod p) R] {E : Engine (ZMod p) A B R S} (D : Inputs E q q')
    (hq : ∀ a b, q (a*b) = q a + q b) (ho : Function.Surjective q)
    (h : finrank (ZMod p) W < finrank (ZMod p) V) (s₀ : S) (x₀ : A) :
    ∃ s : S, E.size s ≤ E.size s₀ + ((p-1)*finrank (ZMod p) V) * D.stageCost ∧
      E.cost s D.lastCost none D.ref := by
  obtain ⟨l,hl,he⟩ := source_lifts (p := p) q hq ho
  rw [← hl]
  apply D.collapse s₀ l x₀ he
  intro l' hl'
  apply nilpotent
  rw [hl',hl]
  exact Nat.mul_lt_mul_of_pos_left h (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt)

end Inputs
end PersistentTrace.Differences
