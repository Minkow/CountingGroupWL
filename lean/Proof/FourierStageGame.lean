module
public import Proof.FourierJoinGame
public import Proof.GroupSwaps

@[expose] public section

/-!
A stage exchange reads both source inputs. For the inverse half of the
exchange, observation invariance moves the old reading to the forward
input at its preimage. This gives one observation of cost 2B per element
and one bijection for all replacements in the semidirect product.
-/

set_option autoImplicit false
noncomputable section
namespace PersistentTrace.Fourier
open Game Encoding Synch
open scoped Classical
variable {K V W n t : Type} [Field K] [Fintype n] [Fintype t] [DecidableEq n]
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {A : t → Matrix n n K} {B k : ℕ} {i : n}
variable {L : Layer K V W} (D : LocalData A i B L.lo L.hi)
local notation "P" => t → Matrix n n K
local notation "Y" => V × Module.Dual K (n → K)

lemma inverse_obs (U : P) (x : V) : D.O ((D.T U).symm x) = D.O x := by
  simpa using (D.inv U ((D.T U).symm x)).symm

lemma inverse_fixed (U V' : P) (x : V) (he : D.O x U = D.O x V') :
    (D.T U).symm x = (D.T V').symm x := by
  have eq := D.fixed U V' ((D.T U).symm x) (by rw [inverse_obs]; exact he)
  apply (D.T V').injective
  rw [← eq, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

section Exchange
variable {Z : Type} [Group Z] (χ χ' : C₃ →* Kˣ) (ψ ψ' : C₃ →* MulAut Z)
    (ν : MulAut C₃)

def stageObs (x : Stage L χ ψ) : P →ₗ[K] (Y × Y) :=
  (D.O x.left.1.1.x).prod (D.O x.left.1.2.x)

def targetObs (x : Stage L χ' ψ') : P →ₗ[K] (Y × Y) :=
  (D.O x.left.1.2.x).prod (D.O x.left.1.1.x)

theorem stage_inv (U : P) (x : Stage L χ ψ) :
    targetObs D χ' ψ' (stageSwap L (D.T U) χ χ' ψ ψ' ν x) = stageObs D χ ψ x := by
  change (D.O (D.T U x.left.1.1.x)).prod (D.O ((D.T U).symm x.left.1.2.x)) = _
  rw [D.inv, inverse_obs]
  rfl

theorem stage_fixed (U U' : P) (x : Stage L χ ψ)
    (h : stageObs D χ ψ x U = stageObs D χ ψ x U') :
    stageSwap L (D.T U) χ χ' ψ ψ' ν x = stageSwap L (D.T U') χ χ' ψ ψ' ν x := by
  refine SemidirectProduct.ext ?_ rfl
  refine Prod.ext ?_ rfl
  exact Prod.ext (Form.Point.ext (inverse_fixed D U U' _ (congrArg Prod.snd h)) rfl)
    (Form.Point.ext (D.fixed U U' _ (congrArg Prod.fst h)) rfl)

theorem stage_mem {S : Finset (Stage L χ ψ)} {U : P}
    {h : Data (delta A) cost} (hd : 33 < Fintype.card n)
    (hu : Compatible (stageObs D χ ψ) h i S U) (x : Stage L χ ψ) (hx : x ∈ S) :
    x ∈ L.lifted (D.T U) (localDomain A i D.ell U) χ ψ := by
  let f := fun z : Stage L χ ψ => z.left.1.1.x
  let g := fun z : Stage L χ ψ => (D.T U).symm z.left.1.2.x
  have hf : ∀ z, LinearMap.ker (stageObs D χ ψ z) ≤ LinearMap.ker (D.O (f z)) := by
    intro z X hX
    exact congrArg Prod.fst (LinearMap.mem_ker.mp hX)
  have hg : ∀ z, LinearMap.ker (stageObs D χ ψ z) ≤ LinearMap.ker (D.O (g z)) := by
    intro z X hX
    unfold g
    rw [inverse_obs]
    exact congrArg Prod.snd (LinearMap.mem_ker.mp hX)
  have hu₁ := compatible_subreading _ (fun z => D.O (f z)) hf hu
  have hu₂ := compatible_subreading _ (fun z => D.O (g z)) hg hu
  exact ⟨compatible_row _ (fun z => D.ell (f z)) (fun z => D.read (f z)) hd hu₁ hx,
    compatible_row _ (fun z => D.ell (g z)) (fun z => D.read (g z)) hd hu₂ hx⟩

def stageStrategy (hχ : ∀ j, χ' (ν j) = (χ j)⁻¹) (hψ : ∀ j, ψ' (ν j) = ψ j)
    (h : Data (delta A) cost) (hd : 33 < Fintype.card n)
    (hk : 48 * (k * (2*B)) < Fintype.card n) :
    GroupStrategy (Stage L χ ψ) (Stage L χ' ψ') k := by
  apply observationStrategy (stageObs D χ ψ) (targetObs D χ' ψ')
    (fun U => stageSwap L (D.T U) χ χ' ψ ψ' ν) h i
    (fun x => bounded_pair (D.bound x.left.1.1.x) (D.bound x.left.1.2.x))
    (stage_inv D χ χ' ψ ψ' ν) (stage_fixed D χ χ' ψ ψ' ν) _ hk
  intro S U hu
  have ha : L.agrees (D.T U) (localDomain A i D.ell U) :=
    fun x hx y hy => D.agree U x y hx hy
  exact ⟨_, stage_mem D χ ψ hd hu, stageSwap_mul L (D.T U) χ χ' ψ ψ' ν hχ hψ _ ha⟩
end Exchange
end PersistentTrace.Fourier
