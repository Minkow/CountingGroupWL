module
public import Proof.GroupExtension
public import Proof.PortDirections
public import Proof.PortGuarded
public import Proof.PortPCTable

@[expose] public section

/-!
# A common certified row for the two upper-bound systems

The predicate on target elements is pushed along the guarded inclusion.
Only values in its image matter. The additive projection therefore agrees
with the original projection on every allowed assignment.
-/
noncomputable section
set_option autoImplicit false
namespace PersistentTrace
open Encoding Fourier Module Matrix
open scoped Classical
namespace Tests

variable {A B G H : Type} [Group A] [Group B] [Group G] [Group H]

structure CertifiedRow (K L : Type) [Field K] [AddCommGroup L] [Module K L]
    (x : A →* G) (D : ℕ) (g : Finset (G × H)) where
  ok : A → H → Prop
  π : H → L
  a : A
  admissible : Admissible ok π
  hex : ∀ a b, ¬ok a b → Exclude TableBad D (insert (x a,b) g)
  hn : ∀ b, ok a b → ¬∃ t, Extension.Solution K ok π t ∧ t a = π b

variable {K L : Type} [Field K] [AddCommGroup L] [Module K L]
    {x : A →* G} {y : B →* H} {D w : ℕ} {g : Finset (G × H)}

def pushOK (y : B →* H) (ok : A → B → Prop) (a : A) (z : H) : Prop :=
  ∃ b, ok a b ∧ y b = z

def liftProjection (y : B →* H) (π : B → L) (z : H) : L := π (Function.invFun y z)

omit [AddCommGroup L] in
theorem liftProjection_apply (hy : Function.Injective y) (π : B → L) (b : B) :
    liftProjection y π (y b) = π b :=
  congrArg π (Function.leftInverse_invFun hy b)

theorem lifted_admissible (hy : Function.Injective y) (ok : A → B → Prop)
    (π : B → L) (hπ : ∀ b d, π (b*d) = π b + π d) :
    Admissible (pushOK y ok) (liftProjection y π) := by
  rintro a c _ _ ⟨b,_,rfl⟩ ⟨d,_,rfl⟩ _
  rw [← map_mul, liftProjection_apply hy, liftProjection_apply hy, liftProjection_apply hy, hπ]

theorem Guarded.exclude (h : Guarded x y D g) (hd : g.card + w ≤ D)
    (ok : A → B → Prop) (he : ∀ a b, ¬ok a b → Exclude TableBad w {(a,b)})
    (a : A) (z : H) (hn : ¬pushOK y ok a z) :
    Exclude TableBad D (insert (x a,z) g) := by
  by_cases hz : z ∈ Set.range y
  · obtain ⟨b,rfl⟩ := hz
    exact h.transfer_single hd (he a b fun hb => hn ⟨b,hb,rfl⟩)
  exact h.forward a z hz

theorem identity_guard (G H : Type) [Group G] [Group H] (D : ℕ) :
    Guarded (MonoidHom.id G) (MonoidHom.id H) D ∅ :=
  ⟨fun _ _ h => h, fun _ _ h => h,
   fun _ z hz => False.elim (hz ⟨z,rfl⟩), fun _ z hz => False.elim (hz ⟨z,rfl⟩)⟩

attribute [local instance high] Port.vertexDecEq
namespace CertifiedRow
variable [Fintype A] [Fintype G] [Fintype H]
theorem table (r : CertifiedRow K L x D g) (hd : g.card + 3 ≤ D) :
    Derive TableBad D (assignPoly K g) :=
  table_eliminate K x (map_mul x) hd r.hex r.admissible r.a r.hn

theorem graph (r : CertifiedRow K L x D g) (hd : g.card + 3 ≤ D)
    (hc : Fintype.card G = Fintype.card H) (hg : 2 < Fintype.card G) :
    Derive (Port.Forbidden G H) (max D 8) (assignPoly K (g.image Port.elemPair)) :=
  graph_eliminate K hc hg x (map_mul x) hd r.hex r.admissible r.a r.hn
end CertifiedRow

section Directions
variable {I X D₀ Y : Type} [AddCommGroup X] [Module K X]
    [AddCommGroup D₀] [Module K D₀] [AddCommGroup Y] [Module K Y]
    {F : Frame K I X} {l l' : Label K X D₀}
theorem projected_respects (y : F.G Y l' →* H) (hy : Function.Injective y) :
    Frame.respects (F := F) (l := l) (Y := Y)
      (pushOK y FrameOK) (liftProjection y Frame.projection) l' := by
  rintro a _ ⟨b,h,rfl⟩
  rw [liftProjection_apply hy]
  exact h
end Directions
end Tests

namespace Encoding.Pattern
open Tests
variable {K n t Y G H : Type} [Field K] [Fintype n] [DecidableEq n]
    [Fintype t] [DecidableEq t] [AddCommGroup Y] [Module K Y] [Group G] [Group H]
    (A : t → Matrix n n K) (b : t) (i : n)
    {x : (form A b Y (Matrix.single i i 1) 0).Point →* G}
    {y : (form A b Y (Matrix.single i i 1) 1).Point →* H}
    {D w : ℕ} {g : Finset (G × H)}

theorem row_of_exclusion (hK : Form.NaturalScalars K) (hA : Data (delta A) cost)
    (h : Guarded x y D g) (hd : g.card + w ≤ D)
    (he : ∀ (a : (form A b Y (single i i 1) 0).Point) (z : (form A b Y (single i i 1) 1).Point),
      ¬ FrameOK a z → Exclude TableBad w {(a,z)}) :
    Nonempty (CertifiedRow K (Dual K (Ambient K n t)) x D g) := by
  obtain ⟨a,ha⟩ := extension_obstruction (Y := Y) A b i _ _ hK hA
    (projected_respects y h.tgt)
  exact ⟨⟨pushOK y FrameOK, liftProjection y Frame.projection, a,
    lifted_admissible h.tgt _ _ Frame.projection_mul, h.exclude hd FrameOK he, ha⟩⟩

end Encoding.Pattern
end PersistentTrace
