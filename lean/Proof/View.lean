module
public import Proof.Residues
public import Proof.PortPCTable

@[expose] public section

/-! Use the same assignment reasoning on the original table variables
or on the element vertices of a port graph. -/
noncomputable section
namespace PersistentTrace.RO
set_option autoImplicit false
open scoped Classical
open Fourier Tests PersistentTrace.RO.System
variable {X F G H : Type} [Field F] [Group G] [Group H] [Fintype H] [Fintype X]
variable {C : System X F} {S : Pool X F} {D v n : ℕ}

structure View (G H : Type) [Group G] [Group H] [Fintype H] (C : System X F)
    (S : Pool X F) (D : ℕ) where
  index : G × H → X
  inj : Function.Injective index
  row : ∀ a : G, C.Cost S (Fintype.card X + 4) ((∑ b, lit F (index (a,b))) - 1)
  tests : ∀ t, Exclude TableBad D t → C.Derived S (mask F (t.image index))
  two : 2 ≤ D

def queryCost (x y n : ℕ) := 1 + y * (n+1) + (x+4+1) + 1
def branchCost (x : ℕ) := 1 + x * 3

namespace View
variable (V : View G H C S D)

def guard (s : Finset (G × H)) := mask F (s.image V.index)
def query (s : Finset (G × H)) := Finset.univ.filter fun x : X =>
  ∃ a b c, (a,b) ∈ s ∧ V.index (a,c) = x
def pattern (s : Finset (G × H)) (x : X) : Bool := decide (x ∈ s.image V.index)

@[simp] theorem guard_empty : V.guard ∅ = 1 := by simp [guard]

theorem guard_width (s : Finset (G × H)) : Width C.order 1 (V.guard s) := width_mask _ _

theorem guard_insert (s : Finset (G × H)) (a : G) (b : H) :
    V.guard (insert (a,b) s) = lit F (V.index (a,b)) * V.guard s := by
  unfold guard
  have e : (insert (a,b) s).image V.index = insert (V.index (a,b)) (s.image V.index) := by
    ext; simp
  rw [e, mask_insert]

theorem assigned_const {s : Finset (G × H)} {x : X} (hx : x ∈ V.query s) :
    C.Cost S 1 (V.guard s * (lit F x - constBit F (V.pattern s x))) := by
  obtain ⟨a,b,c,hb,rfl⟩ := (Finset.mem_filter.mp hx).2
  by_cases h : V.index (a,c) ∈ s.image V.index
  · have e : V.guard s * lit F (V.index (a,c)) = V.guard s := by
      rw [guard, mul_comm, ← mask_insert, Finset.insert_eq_of_mem h]
    simp only [constBit, pattern, decide_eq_true_eq, ite_eq_left h, mul_sub, mul_one, e, sub_self]
    exact Cost.zero C S
  · have hbc : b ≠ c := fun he => h (he ▸ Finset.mem_image_of_mem V.index hb)
    have hh := V.tests _ (.rowConflict a b c hbc V.two)
    simp only [constBit, pattern, decide_eq_true_eq, ite_eq_right h, sub_zero]
    let T := insert (V.index (a,c)) (s.image V.index)
    have hT : ({(a,b),(a,c)} : Finset _).image V.index ⊆ T := by
      intro x hx
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
      obtain rfl|rfl := (by simpa using hz : z = (a,b) ∨ z = (a,c))
      · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hb)
      · exact Finset.mem_insert_self _ _
    have hw := (width_mask (F := F) C.order T).mono C.positive
    have p := hh.cost.mul hw (by rwa [mask_weaken hT])
    rw [mask_weaken hT] at p
    rw [mul_comm, guard, ← mask_insert]
    exact p

def Selected (s : Finset (G × H)) (u : X → Bool) : Prop :=
  ∀ a b, (a,b) ∈ s → ∀ c, u (V.index (a,c)) = true ↔ c = b

theorem selected {s : Finset (G × H)} (hs : Live TableBad D s)
    {u : X → Bool} (hu : ∀ x ∈ V.query s, u x = V.pattern s x) : V.Selected s u := by
  intro a b hb c
  have hx : V.index (a,c) ∈ V.query s :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, a,b,c,hb,rfl⟩
  rw [hu _ hx, pattern, decide_eq_true_eq]
  constructor
  · intro h
    obtain ⟨y, hy, he⟩ := Finset.mem_image.mp h
    exact hs.row (V.inj he ▸ hy) hb
  · rintro rfl; exact Finset.mem_image_of_mem V.index hb

/-- For every fixed branch, the test is discharged by exclusions or
by substitutions derived one bit at a time. -/
theorem branch {s : Finset (G × H)} (hs : s.card ≤ D) {f : Fn X F}
    (hw : Width C.order v f) (hv : 2*v ≤ C.width)
    (hz : Live TableBad D s → ∀ u, V.Selected s u → f u = 0) :
    C.Cost S (branchCost (Fintype.card X)) (V.guard s * f) := by
  by_cases he : Exclude TableBad D s
  · exact ((V.tests s he).cost.mul (hw.mono (by omega))
      (((V.guard_width s).mul hw).mono (by omega))).mono (by unfold branchCost; omega)
  let hl : Live TableBad D s := ⟨hs,he⟩
  have p := substitute_zero hw (V.guard_width s) hv (V.query s) (V.pattern s)
    (n := 1) (fun _ hx => V.assigned_const hx) (fun u hu => hz hl u (V.selected hl hu))
  exact p.mono (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Finset.card_le_univ _)) _)

theorem remove {s : Finset (G × H)} (a : G) {f : Fn X F}
    (hw : Width C.order v f) (hv : 3*v ≤ C.width)
    (h : ∀ b, C.Cost S n (V.guard (insert (a,b) s) * f)) :
    C.Cost S (queryCost (Fintype.card X) (Fintype.card H) n) (V.guard s * f) := by
  apply cost_eliminate (fun b : H => V.index (a,b)) (fun _ _ he => congrArg Prod.snd (V.inj he))
    ((V.guard_width s).mul hw) (by rwa [one_mul]) (V.row a)
  intro b
  rw [← mul_assoc, ← V.guard_insert]
  exact h b

end View
end PersistentTrace.RO
