module
public import Proof.LocalTrace

@[expose] public section

/-! Linear observations and simultaneous extension of a compatible parameter.
A finite set indexes the readings, so repetitions need no special treatment. -/
noncomputable section
namespace PersistentTrace
set_option autoImplicit false
open Submodule Matrix
variable {K n t α Y : Type} [Field K] [Fintype n] [Fintype t]
variable [AddCommGroup Y] [Module K Y]
local notation "M" => Matrix n n K
local notation "P" => t → Matrix n n K

theorem pair_sub_left (x y z : P) : pair (x - y) z = pair x z - pair y z := by
  simp only [← pairing_apply, map_sub]
  rfl

theorem pair_sub_right (x y z : P) : pair x (y - z) = pair x y - pair x z :=
  map_sub (pairing x) y z

def orth (H : Submodule K (t → M)) : Submodule K (t → M) :=
  H.dualAnnihilator.comap pairing

theorem mem_orth {H : Submodule K (t → M)} {u : P} :
    u ∈ orth H ↔ ∀ x ∈ H, pair x u = 0 := by
  rw [orth, mem_comap, mem_dualAnnihilator]
  simp only [pairing_apply, pair_comm u]

@[simp] theorem orth_orth (H : Submodule K (t → M)) : orth (orth H) = H := by
  ext x
  rw [mem_orth]
  constructor
  · intro h
    by_contra hn
    have hx : H.mkQ x ≠ 0 := by simpa [mkQ_apply, Quotient.mk_eq_zero] using hn
    obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero K hx
    obtain ⟨u, hu⟩ := pair_rep (f.comp H.mkQ)
    have he : u ∈ orth H := by
      apply mem_orth.mpr
      intro y hy
      rw [hu, LinearMap.comp_apply, mkQ_apply, (Quotient.mk_eq_zero _).mpr hy, map_zero]
    apply hf
    rw [← LinearMap.comp_apply, ← hu, pair_comm, h u he]
  · intro hx u hu
    rw [pair_comm]
    exact mem_orth.mp hu x hx

def visible (O : (t → M) →ₗ[K] Y) : Submodule K (t → M) := orth (LinearMap.ker O)

theorem mem_visible {O : (t → M) →ₗ[K] Y} {ξ : P} :
    ξ ∈ visible O ↔ ∃ f : Module.Dual K Y, ∀ U, f (O U) = pair ξ U := by
  rw [visible, orth, mem_comap, ← LinearMap.range_dualMap_eq_dualAnnihilator_ker,
    LinearMap.mem_range]
  exact ⟨fun ⟨f,hf⟩ => ⟨f, fun x => LinearMap.congr_fun hf x⟩,
    fun ⟨f,hf⟩ => ⟨f, LinearMap.ext hf⟩⟩

def Bounded (B : ℕ) (O : (t → M) →ₗ[K] Y) : Prop :=
  ∀ f : Module.Dual K Y, ∃ ξ : P, cost ξ ≤ B ∧ ∀ U, f (O U) = pair ξ U

theorem visible_cost {B : ℕ} {O : (t → M) →ₗ[K] Y} (h : Bounded B O) {ξ : P}
    (hξ : ξ ∈ visible O) : cost ξ ≤ B := by
  obtain ⟨f, hf⟩ := mem_visible.mp hξ
  obtain ⟨η, hη, e⟩ := h f
  have he : ξ = η := pair_ext fun U => by
    rw [pair_comm U, pair_comm U, ← hf, ← e]
  exact he.symm ▸ hη

variable (O : α → (t → Matrix n n K) →ₗ[K] Y)

def seen (S : Finset α) : Submodule K (t → M) := S.sup (fun x => visible (O x))
theorem seen_mono {S R : Finset α} (h : S ⊆ R) : seen O S ≤ seen O R :=
  Finset.sup_mono h
theorem visible_le {S : Finset α} {x : α} (hx : x ∈ S) : visible (O x) ≤ seen O S :=
  Finset.le_sup (f := fun a => visible (O a)) hx

theorem seen_cost {B : ℕ} (h : ∀ x, Bounded B (O x)) (S : Finset α) :
    ∀ ξ ∈ seen O S, cost ξ ≤ S.card * B := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro ξ hξ
    simp [seen] at hξ
    simp [hξ]
  | @insert x S hx ih =>
    intro ξ hξ
    rw [seen, Finset.sup_insert, mem_sup] at hξ
    obtain ⟨y, hy, z, hz, rfl⟩ := hξ
    rw [Finset.card_insert_of_notMem hx, Nat.add_mul, one_mul, Nat.add_comm]
    exact (cost_add y z).trans (Nat.add_le_add (visible_cost (h x) hy) (ih z hz))

theorem undetected {S : Finset α} {U : P} :
    U ∈ orth (seen O S) ↔ ∀ x ∈ S, O x U = 0 := by
  constructor
  · intro h x hx
    have hh : U ∈ orth (visible (O x)) :=
      mem_orth.mpr fun y hy => mem_orth.mp h y (visible_le O hx hy)
    rw [visible, orth_orth] at hh
    exact hh
  · intro h
    have hh : seen O S ≤ orth (K ∙ U) := by
      apply Finset.sup_le
      intro x hx y hy
      obtain ⟨f, hf⟩ := mem_visible.mp hy
      apply mem_orth.mpr
      intro z hz
      obtain ⟨a, rfl⟩ := mem_span_singleton.mp hz
      rw [pair_smul_left, pair_comm, ← hf, h x hx, map_zero, mul_zero]
    apply mem_orth.mpr
    intro y hy
    rw [pair_comm]
    exact mem_orth.mp (hh hy) U (mem_span_singleton_self _)

theorem seen_eq (S : Finset α) :
    seen O S = orth (⨅ x ∈ S, LinearMap.ker (O x)) := by
  have e : orth (seen O S) = ⨅ x ∈ S, LinearMap.ker (O x) := by
    ext u
    simp [undetected O, mem_iInf]
  rw [← e, orth_orth]

end PersistentTrace
