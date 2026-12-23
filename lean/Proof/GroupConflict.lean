module
public import Proof.GroupGuard
public import Proof.GroupRigidLayer

@[expose] public section

/-!
# One orientation, two distinct primes

Reading the eigenspace via the guarded word tests gives a direct proof
of nonisomorphism and identifies exactly the subgroups needed by the
upper-bound argument.
-/
noncomputable section
set_option autoImplicit false
namespace PersistentTrace.Encoding.Synch
open SemidirectProduct

variable {V₇ W₇ V₁₃ W₁₃ : Type}
    [AddCommGroup V₇] [Module (ZMod 7) V₇] [AddCommGroup W₇] [Module (ZMod 7) W₇]
    [AddCommGroup V₁₃] [Module (ZMod 13) V₁₃] [AddCommGroup W₁₃] [Module (ZMod 13) W₁₃]
    (L : Layer (ZMod 7) V₇ W₇) (R : Layer (ZMod 13) V₁₃ W₁₃)

theorem isolation₇ : Isolation 7 R.Base :=
  ⟨by decide, fun a ha => both_powers ha (R.pow_char (p := 13) a) (by decide)⟩

theorem isolation₁₃ : Isolation 13 L.Base :=
  ⟨by decide, fun a ha => both_powers ha (L.pow_char (p := 7) a) (by decide)⟩

def source₇ (hl : L.Reduced) :
    Chart 7 2 (generator L R) (L.lo.Point × Multiplicative W₇) :=
  L.loChart χ₇ (R.act χ₁₃) 2 _ (isolation₇ R) hl (by
    change (χ₇ gen : ZMod 7) = _
    rw [χ₇_gen]; decide) (by
    change (↑((χ₇ gen)⁻¹) : ZMod 7) ≠ _
    rw [χ₇_gen]; decide)

def target₇ (hl : L.Reduced) (y : Target L R) (hy : y.right = gen⁻¹) :
    Chart 7 2 y (L.hi.Point × Multiplicative W₇) :=
  L.hiChart χ₇ (R.act χ₁₃⁻¹) 2 y (isolation₇ R) hl (by
    rw [hy, map_inv, χ₇_gen]; decide) (by
    rw [hy, map_inv, inv_inv, χ₇_gen]; decide)

def source₁₃ (hr : R.Reduced) :
    Chart 13 3 (generator L R) (R.lo.Point × Multiplicative W₁₃) :=
  let f := flip (L.act χ₇) (R.act χ₁₃)
  (R.loChart χ₁₃ (L.act χ₇) 3 (f (generator L R)) (isolation₁₃ L) hr (by
    change (χ₁₃ gen : ZMod 13) = _
    rw [χ₁₃_gen]; decide) (by
    change (↑((χ₁₃ gen)⁻¹) : ZMod 13) ≠ _
    rw [χ₁₃_gen]; decide)).transfer f rfl

def target₁₃ (hr : R.Reduced) (y : Target L R) (hy : y.right = gen) :
    Chart 13 3 y (R.hi.Point × Multiplicative W₁₃) :=
  let f := flip (L.act χ₇) (R.act χ₁₃⁻¹)
  (R.hiChart χ₁₃⁻¹ (L.act χ₇) 3 (f y) (isolation₁₃ L) hr (by
    change (↑((χ₁₃ y.right)⁻¹) : ZMod 13) ≠ _
    rw [hy, χ₁₃_gen]; decide) (by
    change (↑(((χ₁₃ y.right)⁻¹)⁻¹) : ZMod 13) = _
    rw [hy, inv_inv, χ₁₃_gen]; decide)).transfer f rfl

theorem noIso (hl : L.Rigid) (hr : R.Rigid) : IsEmpty (Source L R ≃* Target L R) := by
  constructor
  intro f
  let y := f (generator L R)
  have hy : y ^ 3 = 1 := by unfold y; rw [← map_pow, generator_cube, map_one]
  have hn : y ≠ 1 := fun e => generator_ne L R (f.injective (e.trans (map_one f).symm))
  obtain e | e := target_orient L R y hy hn
  · exact hr.2.false ((source₁₃ L R hr.1).induced (target₁₃ L R hr.1 y e) f rfl)
  · exact hl.2.false ((source₇ L R hl.1).induced (target₇ L R hl.1 y e) f rfl)

end PersistentTrace.Encoding.Synch
