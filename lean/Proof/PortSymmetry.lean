module
public import Proof.PortExpansion
public import Proof.FourierBad

@[expose] public section

/-! Passing between forward tests and tests with the two tables exchanged. -/

noncomputable section
namespace PersistentTrace.Tests
set_option autoImplicit false
open Fourier
open scoped Classical
variable {A B : Type} {bad : Finset (A × B) → Prop} {bad' : Finset (B × A) → Prop}
    {D : ℕ} {s : Finset (A × B)}

def flip (s : Finset (A × B)) : Finset (B × A) := s.image Prod.swap

@[simp] theorem flip_card (s : Finset (A × B)) : (flip s).card = s.card :=
  Finset.card_image_of_injective _ Prod.swap_injective

@[simp] theorem flip_flip (s : Finset (A × B)) : flip (flip s) = s := by
  simp [flip, Finset.image_image, Function.comp_def]

@[simp] theorem mem_flip {x : B × A} : x ∈ flip s ↔ x.swap ∈ s := by
  constructor
  · rintro hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact hy
  · exact fun hx => Finset.mem_image.mpr ⟨x.swap, hx, rfl⟩

@[simp] theorem flip_insert (x : A × B) (s : Finset (A × B)) :
    flip (insert x s) = insert x.swap (flip s) := Finset.image_insert _ _ _

@[simp] theorem flip_singleton (x : A × B) : flip {x} = {x.swap} := Finset.image_singleton _ _

theorem Exclude.switch (hs : Exclude bad D s) (hb : ∀ t, bad t → bad' (flip t)) :
    Exclude bad' D (flip s) := by
  induction hs with
  | rowConflict a b c h hd => simpa only [flip_insert, flip_singleton, Prod.swap_prod_mk] using
      (Exclude.columnConflict (bad := bad') a b c h hd)
  | columnConflict b a c h hd => simpa only [flip_insert, flip_singleton, Prod.swap_prod_mk] using
      (Exclude.rowConflict (bad := bad') b a c h hd)
  | forbidden h hd => exact .forbidden (hb _ h) (by simpa only [flip_card])
  | weaken _ hst hd ih => exact .weaken ih (Finset.image_mono Prod.swap hst) (by simpa only [flip_card])
  | row a hd _ ih =>
    exact .column a (by simpa only [flip_card]) (fun b => by simpa only [flip_insert, Prod.swap_prod_mk] using ih b)
  | column b hd _ ih =>
    exact .row b (by simpa only [flip_card]) (fun a => by simpa only [flip_insert, Prod.swap_prod_mk] using ih a)

theorem Live.switch (hs : Live bad D s) (hb : ∀ t, bad' t → bad (flip t)) :
    Live bad' D (flip s) := by
  refine ⟨by simpa using hs.bound, fun hn => hs.openBranch ?_⟩
  simpa using hn.switch hb

variable [Group A] [Group B]

theorem table_flip (s : Finset (A × B)) (hs : TableBad s) : TableBad (flip s) := by
  obtain ⟨x,y,z,rfl,h⟩ := hs
  exact ⟨x.swap,y.swap,z.swap, by rw [flip_insert, flip_insert, flip_singleton],
    fun he => h he.symm⟩

theorem Live.reverseTable (h : Live TableBad D s) : Live TableBad D (flip s) :=
  h.switch table_flip

theorem Live.table (h : Live TableBad D s) {x y z : A × B}
    (hx : x ∈ s) (hy : y ∈ s) (hz : z ∈ s) :
    x.1 * y.1 = z.1 ↔ x.2 * y.2 = z.2 := by
  by_contra hn
  exact h.good (Finset.insert_subset hx (Finset.insert_subset hy (Finset.singleton_subset_iff.mpr hz)))
    ⟨x,y,z,rfl,hn⟩

end PersistentTrace.Tests
