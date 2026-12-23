module
public import Proof.PortPCExtension
public import Proof.FourierBad

@[expose] public section

/-! From legitimate table tests to a guarded extension system. The
underlying variables can be table bits or the element bits of a graph. -/

noncomputable section
namespace PersistentTrace.Tests
set_option autoImplicit false
open Fourier MvPolynomial
open scoped Classical

variable {K A B U V L : Type} [Field K] [Fintype U] [Fintype V]
    {bad : Finset (U × V) → Prop} {D : ℕ} {g : Finset (U × V)}

theorem Derive.times_pair {x : U × V} (h : Derive bad D (assignPoly K g * X x))
    (y z : U × V) (hd : g.card + 3 ≤ D) :
    Derive bad D (assignPoly K g * X x * X y * X z) := by
  have h₁ := (degree_times_X (assignPoly K g) x).trans (Nat.succ_le_succ (assign_degree K g))
  have h₂ := (degree_times_X (assignPoly K g * X x) y).trans (Nat.succ_le_succ h₁)
  exact (h.times_right y (by omega)).times_right z (by omega)

/-- A complete row minus proved zero terms gives a sum on a selected
injective copy of the target. -/
theorem Derive.restrict_row [Fintype B] (u : U) (y : B → V) (hy : Function.Injective y)
    (hr : Derive bad D ((∑ v, (X (u,v) : MvPolynomial (U × V) K)) - 1))
    (hex : ∀ v, v ∉ Set.range y → Derive bad D (X (u,v) : MvPolynomial (U × V) K)) :
    Derive bad D ((∑ b, (X (u, y b) : MvPolynomial (U × V) K)) - 1) := by
  let s := Finset.univ.image y
  have hh : ∀ v ∈ Finset.univ \ s, Derive bad D (X (u,v) : MvPolynomial (U × V) K) := by
    intro v hv
    apply hex
    rintro ⟨b,rfl⟩
    exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩)
  have hsub := Derive.sum _ hr.zero hh
  rw [Finset.sum_sdiff_eq_sub (Finset.subset_univ s)] at hsub
  unfold s at hsub
  rw [Finset.sum_image hy.injOn] at hsub
  convert hr.sub hsub using 1
  ring

variable [Mul A] [Mul B] [Fintype B]

structure PCView (K : Type) [Field K] (bad : Finset (U × V) → Prop) (D : ℕ)
    (x : A → U) (y : B → V) : Prop where
  inj : Function.Injective y
  row : ∀ a, Derive bad D ((∑ b, (X (x a, y b) : MvPolynomial (U × V) K)) - 1)
  mismatch : ∀ a c b d e, b * d ≠ e →
    Derive bad D ((X (x a, y b) : MvPolynomial (U × V) K) * X (x c, y d) * X (x (a*c), y e))

variable {x : A → U} {y : B → V} [AddCommGroup L] {ok : A → B → Prop} {π : B → L}

/-- Only on admissible products is the projection required to be
additive. Thus it can be defined arbitrarily off the target subgroup. -/
def Admissible (ok : A → B → Prop) (π : B → L) : Prop :=
  ∀ a c b d, ok a b → ok c d → ok (a*c) (b*d) → π (b*d) = π b + π d

theorem PCView.extensionRows (h : PCView K bad D x y) (hd : g.card + 3 ≤ D)
    (hex : ∀ a b, ¬ ok a b → Derive bad D (assignPoly K g * X (x a, y b)))
    (hπ : Admissible ok π) :
    ExtensionRows K bad D g (fun a b => (x a, y b)) ok π where
  row := h.row
  bool a b := .ax (.boolean _) ((degree_bool _).trans (by omega))
  conflict a b c hn := .ax (.rowConflict _ (h.inj.ne hn)) ((degree_XX _ _).trans (by omega))
  exclude := hex
  add a c b d e hn := by
    by_cases he : b*d = e
    · subst e
      by_cases hb : ok a b
      · by_cases hd' : ok c d
        · have hn' : ¬ ok (a*c) (b*d) := fun h' => hn (hπ a c b d hb hd' h')
          convert (hex _ _ hn').times_pair (x a,y b) (x c,y d) hd using 1
          ring
        · convert (hex _ _ hd').times_pair (x a,y b) (x (a*c),y (b*d)) hd using 1
          ring
      · exact (hex _ _ hb).times_pair _ _ hd
    · have hm := h.mismatch a c b d e he
      have he' := hm.times_assignment g ((Nat.add_le_add_left (degree_XXX _ _ _) _).trans hd)
      simpa only [mul_assoc] using he'

variable [Fintype A] [Module K L]

theorem PCView.exclude_assignment (h : PCView K bad D x y) (hd : g.card + 3 ≤ D)
    (hex : ∀ a b, ¬ ok a b → Derive bad D (assignPoly K g * X (x a, y b)))
    (hπ : Admissible ok π) (a : A) (b : B)
    (hn : ¬ ∃ t, Extension.Solution K ok π t ∧ t a = π b) :
    Derive bad D (assignPoly K g * X (x a, y b)) :=
  (h.extensionRows hd hex hπ).exclude_assignment hd a b hn

theorem PCView.exclude_guard (h : PCView K bad D x y) (hd : g.card + 3 ≤ D)
    (hex : ∀ a b, ¬ ok a b → Derive bad D (assignPoly K g * X (x a, y b)))
    (hπ : Admissible ok π) (a : A)
    (hn : ∀ b, ok a b → ¬ ∃ t, Extension.Solution K ok π t ∧ t a = π b) :
    Derive bad D (assignPoly K g) := by
  have hall : ∀ b ∈ (Finset.univ : Finset B), Derive bad D (assignPoly K g * X (x a, y b)) := by
    intro b _
    by_cases hb : ok a b
    · exact h.exclude_assignment hd hex hπ a b (hn b hb)
    · exact hex _ _ hb
  have hs := Derive.sum _ (h.row a).zero hall
  have hr := (h.row a).times_assignment g ((Nat.add_le_add_left (degree_sum_sub_one _) _).trans
    (by omega))
  rw [mul_sub, mul_one, Finset.mul_sum] at hr
  simpa using hs.sub hr

end PersistentTrace.Tests
