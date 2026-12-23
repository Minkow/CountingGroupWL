module
public import Proof.FourierBridgeSupport

@[expose] public section

/-!
Specialization to the literal inputs. These results compare different
representations of one accepted proof, on exactly the variables of its
native permutation instance.
-/
set_option autoImplicit false
noncomputable section
namespace PersistentTrace
open Fourier RO RO.Tape RO.Bridge

section Scripts
variable {X F : Type} [Field F] [DecidableEq X] [DecidableEq F] {k : ℕ}
    {C : RO.System X F} {Ax : MvPolynomial X F → Prop}
    {book : List (Word X C.width)} {l : List (Fn X F)}

/-- Compile a functional script to a command stream retaining its exact
sequence of lines. Expand the arithmetic programs of that same stream. -/
theorem RO.System.Script.to_sparse (h : C.Script (1::l)) (hk : (1::l).length ≤ k)
    (hb : Inputs C book) (src : FromInputs C Ax) :
    ∃ s : Files X C.width k, lines C s.val = 1::l ∧
      (refute C book s.val).ok = true ∧ Sparse Ax (footprint src s.val) 1 := by
  obtain ⟨s,e,hv⟩ := refute_complete C book hb h hk
  exact ⟨s,e,hv,footprint_sparse src hb hv⟩

end Scripts

namespace Native
variable {A B K : Type} [Fintype A] [Fintype B] [Field K]
  {ax : MvPolynomial (A × B) K → Prop} {realAx : MvPolynomial (A × B) ℝ → Prop}
  {L D w k q : ℕ}

theorem source [Nonempty A] [Nonempty B] (o : RO.Order (A × B)) (hw : 1 ≤ w)
    (extra : MvPolynomial (A × B) K → Prop) :
    FromInputs (Native.program o w hw extra) (Input extra) := by
  rintro f ⟨P, hp, rfl⟩
  exact ⟨P,hp,fun _ => rfl⟩

namespace Bounds
variable [DecidableEq (A × B)] [DecidableEq K]
  {C : RO.System (A × B) K} {book : List (Word (A × B) C.width)}
  {s : List (Line (A × B) C.width k)} {S : Finset ((A × B) →₀ ℕ)}

/-- Arbitrary, potentially nonmultilinear, representations of individual
occurrences. Only actual commands and their supplied multipliers count. -/
theorem tape_lower (h : Bounds ax realAx L D)
    (hv : (refute C book s).ok = true) (hc : Charges ax S C.order s) :
    L ≤ S.card := h.sparse _ (refute_sparse hv hc)

theorem binary_lower (h : Bounds ax realAx L D)
    {u : Bits (proofBits C.order.vars.length C.width k)}
    (hv : (binary C book k u).ok = true)
    (hc : Charges ax S C.order ((deserialize C.order C.width k).run u).val) :
    L ≤ S.card := h.sparse _ (binary_sparse hv hc)

/-- A concrete choice of supports obtained by expanding each machine. -/
theorem expansion_lower (h : Bounds ax realAx L D) (src : FromInputs C ax)
    (hb : Inputs C book) (hv : (refute C book s).ok = true) :
    L ≤ (footprint src s).card := h.sparse _ (footprint_sparse src hb hv)

theorem binary_expansion_lower (h : Bounds ax realAx L D) (src : FromInputs C ax)
    (hb : Inputs C book) {u : Bits (proofBits C.order.vars.length C.width k)}
    (hv : (binary C book k u).ok = true) :
    L ≤ (footprint src ((deserialize C.order C.width k).run u).val).card := by
  obtain ⟨file,rfl,hf⟩ := (binary_iff _ _ _ _).mp hv
  rw [roundTrip]
  exact h.expansion_lower src hb hf

/-- The bit bound and the sparse monomial bound refer to exactly the
same accepted file, even when the order is prescribed externally. -/
theorem same_file [Nonempty A] [Nonempty B] {extra : MvPolynomial (A × B) K → Prop}
    {d : ℕ} (h : Bounds (Input extra) realAx L D) (p : BitScripts extra q d)
    (o : RO.Order (A × B)) :
    ∃ (hw : 1 ≤ room q) (b : List (Word (A × B) (room q))),
      let c := Native.program o (room q) hw extra
      let n := proofLines d (Fintype.card (A × B))
      Checked c n b ∧
      ∃ u : Bits (proofBits o.vars.length (room q) n),
        (binary c b n u).ok = true ∧
        L ≤ (footprint (source o hw extra) ((deserialize o (room q) n).run u).val).card := by
  obtain ⟨hw,b,hb⟩ := p o
  obtain ⟨u,hu⟩ := hb.binary_certificate.1
  exact ⟨hw,b,hb,u,hu,h.binary_expansion_lower (source o hw extra) hb.inputs hu⟩

end Bounds
end Native
end PersistentTrace
