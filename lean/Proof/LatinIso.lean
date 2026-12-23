module
public import Proof.LatinLines

@[expose] public section

/-! Recovering a group isomorphism from an isomorphism of the Latin graphs. -/
noncomputable section
namespace PersistentTrace.Latin
set_option autoImplicit false
open SimpleGraph Role
open scoped Classical
variable {G H : Type} [Group G] [Group H]

/-- Cyclic order preserves product one. Reversing cyclic order requires
inversion of all the coordinates. -/
theorem orient (i j k : Role) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    (∀ z : Cell H, label i z * label j z = (label k z)⁻¹) ∨
    (∀ z : Cell H, (label i z)⁻¹ * (label j z)⁻¹ = label k z) := by
  cases i <;> cases j <;> cases k <;>
    first | contradiction
          | left; intro z; simp [label, mul_assoc]; done
          | right; intro z; simp [label, mul_assoc]

theorem isotopy (f g h : G → H) (hl : ∀ a b, f a * g b = h (a*b))
    (hb : Function.Bijective h) : Nonempty (G ≃* H) := by
  have he (a b : G) : h (a*b) = h a * (h 1)⁻¹ * h b := by
    have ha : h a = f a * g 1 := by simpa using (hl a 1).symm
    have h1 : h 1 = f 1 * g 1 := by simpa using (hl 1 1).symm
    have hb' : h b = f 1 * g b := by simpa using (hl 1 b).symm
    rw [← hl, ha, h1, hb']
    simp [mul_assoc]
  let m : G →* H := {
    toFun := fun a => (h 1)⁻¹ * h a
    map_one' := inv_mul_cancel _
    map_mul' := fun a b => by simp only [he a b, mul_assoc] }
  refine ⟨MulEquiv.ofBijective m ⟨fun a b e => hb.1 (mul_left_cancel e), ?_⟩⟩
  intro x
  obtain ⟨a, ha⟩ := hb.2 (h 1 * x)
  exact ⟨a, by change (h 1)⁻¹ * h a = x; rw [ha, inv_mul_cancel_left]⟩

variable [Fintype G] [Fintype H]

theorem recover (f : graph G ≃g graph H) (he : Fintype.card G = Fintype.card H)
    (hn : 4 < Fintype.card G) : Nonempty (G ≃* H) := by
  obtain ⟨i, hi⟩ := iso_parallel f he hn row
  obtain ⟨j, hj⟩ := iso_parallel f he hn col
  obtain ⟨k, hk⟩ := iso_parallel f he hn sym
  have ht : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨a, hne⟩ := exists_ne (1 : G)
  have ij : i ≠ j := by
    rintro rfl
    exact hne ((hi (a,1) (1,1)).mpr ((hj _ _).mp rfl))
  have ik : i ≠ k := by
    rintro rfl
    have hh := (hk (1,a) (1,1)).mpr ((hi _ _).mp rfl)
    exact hne (by simpa [label] using hh)
  have jk : j ≠ k := by
    rintro rfl
    have hh := (hk (a,1) (1,1)).mpr ((hj _ _).mp rfl)
    exact hne (by simpa [label] using hh)
  let u := fun a : G => label i (f (a,1))
  let v := fun b : G => label j (f (1,b))
  let w := fun c : G => label k (f (c,1))
  have eu (a b : G) : u a = label i (f (a,b)) := (hi _ _).mp rfl
  have ev (a b : G) : v b = label j (f (a,b)) := (hj _ _).mp rfl
  have ew (a b : G) : w (a*b) = label k (f (a,b)) :=
    (hk _ _).mp (by simp [label])
  have hw : Function.Bijective w := by
    apply (Fintype.bijective_iff_injective_and_card w).mpr
    refine ⟨?_, he⟩
    intro a b h
    simpa [label] using (hk (a,1) (b,1)).mpr h
  rcases orient (H := H) i j k ij ik jk with e | e
  · apply isotopy u v (fun c => (w c)⁻¹) _ (inv_involutive.bijective.comp hw)
    intro a b
    rw [eu a b, ev a b, ew]
    exact e _
  · apply isotopy (fun a => (u a)⁻¹) (fun b => (v b)⁻¹) w _ hw
    intro a b
    rw [eu a b, ev a b, ew]
    exact e _

theorem noniso (hne : IsEmpty (G ≃* H)) (he : Fintype.card G = Fintype.card H)
    (hn : 4 < Fintype.card G) : IsEmpty (graph G ≃g graph H) :=
  ⟨fun f => (recover f he hn).elim hne.false⟩

end PersistentTrace.Latin
