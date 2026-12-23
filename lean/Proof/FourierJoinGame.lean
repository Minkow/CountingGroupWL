module
public import Proof.Orbit
public import Proof.GroupCost

@[expose] public section

/-!
A simultaneous extension strategy for exchange maps between two groups.
An observation on the target has the same value as the source observation.
Composing all bijections with the inverse of one fixed bijection puts the
family inside the permutation group of the source, where the orbit lemma
applies.
-/

set_option autoImplicit false
noncomputable section
namespace PersistentTrace.Fourier
open Game Encoding
open scoped Classical

variable {K V W n t : Type} [Field K] [Fintype n] [Fintype t]
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {A : t → Matrix n n K} {B k : ℕ} {i : n}
local notation "P" => t → Matrix n n K

lemma bounded_pair {f : P →ₗ[K] V} {g : P →ₗ[K] W}
    (hf : Bounded B f) (hg : Bounded B g) : Bounded (2*B) (f.prod g) := by
  intro φ
  obtain ⟨ξ, hξ, ex⟩ := hf (φ.comp (LinearMap.inl K V W))
  obtain ⟨η, hη, ey⟩ := hg (φ.comp (LinearMap.inr K V W))
  refine ⟨ξ+η, (cost_add ξ η).trans (by omega), ?_⟩
  intro U
  rw [Pattern.dual_prod, pair_add_left]
  exact congrArg₂ (· + ·) (ex U) (ey U)

variable [DecidableEq n]

lemma compatible_subreading {X : Type}
    (O : X → P →ₗ[K] V) (O' : X → P →ₗ[K] W)
    (hker : ∀ x, LinearMap.ker (O x) ≤ LinearMap.ker (O' x))
    {h : Data (delta A) cost} {S : Finset X} {U : P}
    (hu : Compatible O h i S U) : Compatible O' h i S U := by
  have hs : seen O' S ≤ seen O S := by
    apply Finset.sup_le
    intro x hx ξ hξ
    apply visible_le O hx
    apply mem_orth.mpr
    exact fun Y hY => mem_orth.mp hξ Y (hker x hY)
  exact fun ξ hξ => hu ξ ⟨hs hξ.1, hξ.2⟩

section General
variable {G H : Type} [Group G] [Group H]

def observationStrategy (O : G → P →ₗ[K] V) (O' : H → P →ₗ[K] V)
    (π : P → G ≃ H) (h : Data (delta A) cost) (i : n)
    (bounded : ∀ a, Bounded B (O a))
    (inv : ∀ U a, O' (π U a) = O a)
    (fixed : ∀ U V a, O a U = O a V → π U a = π V a)
    (mult : ∀ S U, Compatible O h i S U →
      ∃ J : Subgroup G, (∀ x ∈ S, x ∈ J) ∧
        ∀ x ∈ J, ∀ y ∈ J, π U (x*y) = π U x * π U y)
    (hk : 48 * (k * B) < Fintype.card n) :
    GroupStrategy G H k where
  good S := ∃ U, Compatible O h i (S.image Prod.fst) U ∧ ∀ z ∈ S, π U z.1 = z.2
  start := by
    obtain ⟨U, hU⟩ := exists_compatible O h i bounded (S := ∅) (by simp; omega)
    exact ⟨U, by simpa using hU, by simp⟩
  shrink := by
    rintro R S hrs ⟨U,hU,hπ⟩
    exact ⟨U, compatible_mono O hU (Finset.image_mono _ hrs), fun z hz => hπ z (hrs hz)⟩
  realize := by
    rintro S _ ⟨U,hU,hπ⟩
    obtain ⟨J, hJ, hj⟩ := mult _ _ hU
    exact ⟨π U, J, fun z hz => ⟨hJ _ (Finset.mem_image_of_mem _ hz), hπ z hz⟩, hj⟩
  extend := by
    rintro S hs ⟨U,hU,hπ⟩
    let q := π 0
    let T : P → Equiv.Perm G := fun u => (π u).trans q.symm
    have ih (u : P) (x : G) : O (T u x) = O x := by
      rw [← inv 0 (T u x)]
      change O' (q (q.symm (π u x))) = _
      rw [q.apply_symm_apply, inv]
    have fh (u v : P) (x : G) (he : O x u = O x v) : T u x = T v x :=
      congrArg q.symm (fixed _ _ x he)
    have limit : 48 * (((S.image Prod.fst).card+1)*B) < Fintype.card n :=
      lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
        ((Nat.add_le_add_right Finset.card_image_le 1).trans hs))) hk
    obtain ⟨f, _, fit⟩ := simultaneous O h i bounded T ih fh hU limit
    refine ⟨f.trans q, ?_⟩
    intro x
    obtain ⟨u, hu, hx, he⟩ := fit x
    refine ⟨u, ?_, ?_⟩
    · rw [Finset.image_insert]
      exact hu
    · intro z hz
      obtain rfl | hz := Finset.mem_insert.mp hz
      · change π u x = q (f x)
        rw [← hx]
        exact (q.apply_symm_apply _).symm
      · have hkeep := he _ (Finset.mem_image_of_mem _ hz)
        exact (q.symm.injective hkeep).trans (hπ z hz)
end General

end PersistentTrace.Fourier
