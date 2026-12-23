module
public import Proof.FourierProducts
public import Proof.FourierSparseCheck
public import Proof.NativeBounds

@[expose] public section

/-!
Literal table and graph bounds also apply to explicit term lists with
repetitions. The length comparison uses a single bit per occurrence,
hence allows arbitrary additional coefficient and addressing costs.
-/
set_option autoImplicit false
noncomputable section
namespace PersistentTrace.Fourier
open scoped Classical
universe u

section
variable {G H : Type} [Group G] [Group H]

def FullBad (s : Finset (G × H)) := TableBad s ∨ MarkedBad s

theorem full_sound : BadOnSubgroup (FullBad (G := G) (H := H)) := by
  intro s h f hf S hs hm
  rcases h with ht | ht
  · exact table_sound s ht f hf S hs hm
  · exact marked_sound s ht f hf S hs hm
end

section
variable {σ α : Type}

/-- The occurrence list may include unneeded entries. -/
def listed (label : α → σ) (xs : List α) : Finset σ :=
  (xs.map label).toFinset

theorem listing_length (label : α → σ) (payload : α → List Bool)
    (xs : List α) (h : ∀ a ∈ xs, 1 ≤ (payload a).length) :
    (listed label xs).card ≤ (xs.flatMap payload).length := by
  have hc : (listed label xs).card ≤ xs.length :=
    by simpa [listed] using List.toFinset_card_le (xs.map label)
  apply hc.trans
  clear hc
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.length_cons, List.flatMap_cons, List.length_append]
    have ha := h a List.mem_cons_self
    have hx := ih (fun x h' => h x (List.mem_cons_of_mem _ h'))
    omega

end

end PersistentTrace.Fourier

namespace PersistentTrace.Native.Bounds
open Fourier MvPolynomial
universe u
variable {A B α : Type} [Fintype A] [Fintype B] {F : Type u} [Field F]
    {ax : MvPolynomial (A × B) F → Prop} {realAx : MvPolynomial (A × B) ℝ → Prop}
    {D L : ℕ} (h : Bounds ax realAx L D)
    (label : α → ((A × B) →₀ ℕ)) (payload : α → List Bool)
    (xs : List α) (hc : ∀ a ∈ xs, 1 ≤ (payload a).length)

include h hc

theorem sparse_bits (p : Sparse ax (listed label xs) 1) :
    L ≤ (xs.flatMap payload).length :=
  (h.sparse _ p).trans (listing_length _ _ _ hc)

theorem pc_bits (p : PC ax (Charged (listed label xs)) 1) :
    L ≤ (xs.flatMap payload).length :=
  (h.pc _ p).trans (listing_length _ _ _ hc)

theorem sos_bits (c : SOS realAx) (p : c.Charges (listed label xs)) :
    L ≤ (xs.flatMap payload).length :=
  (h.sos _ _ p).trans (listing_length _ _ _ hc)

end PersistentTrace.Native.Bounds
