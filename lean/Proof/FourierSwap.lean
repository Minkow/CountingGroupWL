module
public import Proof.FourierConcrete
public import Proof.FourierDouble
public import Proof.GroupSwaps

@[expose] public section

/-!
The two reads of an exchanged layer. A backwards condition on the
second input is recorded as a forward test at its proposed preimage.
In particular, its column is available in the common subspace used
for the restriction.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 384
noncomputable section
namespace PersistentTrace.Fourier
open Matrix Counting Family Encoding Synch
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {d : ℕ} (T : Full (ZMod p) d) (j : Fin d)
variable {G H : Type} [Group G] [Group H] {bad : Finset (G × H) → Prop}
local notation "Y" => Fin 0 → ZMod p
local notation "E" => single j j (1 : ZMod p)
local notation "L₀" => Table T firstSlot j 0
local notation "L₁" => Table T firstSlot j 1

/-- Common proof of the cost and the local subgroup obligation for the
two orientations of the order-three quotient. -/
def exchangeReader (hbad : BadOnSubgroup bad)
    (π : Full (ZMod p) d → G ≃ H)
    (src : G → L₀ × L₁) (tgt : H → L₀ × L₁) (ok : G × H → Prop)
    (he : ∀ x y U, π U x = y ↔ ok (x,y) ∧
      Pattern.sizePerm Y T firstSlot E U (src x).1 = (tgt y).2 ∧
      Pattern.sizePerm Y T firstSlot E U (tgt y).1 = (src x).2)
    (J : Full (ZMod p) d → Subgroup G)
    (mem : ∀ U x, (src x).1.x ∈ Pattern.columnSpace T firstSlot E U →
      (Pattern.shift T firstSlot U E).symm (src x).2.x ∈ Pattern.columnSpace T firstSlot E U →
      x ∈ J U)
    (mul : ∀ U x, x ∈ J U → ∀ y, y ∈ J U → π U (x*y) = π U x * π U y) :
    Reader T j (2 * Pattern.Bobs Slots) bad := by
  let forward (z : G × H) : L₀ × L₁ := ((src z.1).1, (tgt z.2).2)
  let back (z : G × H) : L₀ × L₁ := ((tgt z.2).1, (src z.1).2)
  let F := Pattern.spec Y T firstSlot E
  let read (z : G × H) := doubleSpec F (ok z) (forward z) (back z)
  have holds (z : G × H) (U) : π U z.1 = z.2 ↔ (read z).Holds U := by
    rw [he, double_holds, ← Pattern.size_holds, ← Pattern.size_holds]
  have bound (z) : (read z).rho ≤ 2 * Pattern.Bobs Slots :=
    double_cost F _ _ _ (Pattern.size_cost Y T firstSlot E)
  apply groupReader hbad π read holds bound
  intro S U hU hz
  refine ⟨J U, ?_, mul U⟩
  intro z hZ
  have e := (he z.1 z.2 U).mp ((holds z U).mpr ((Spec.holds_conj read S U).mp hU z hZ))
  have eq : Pattern.shift T firstSlot U E (tgt z.2).1.x = (src z.1).2.x :=
    congrArg Form.Point.x e.2.2
  have sub := Spec.colSpan_le_conj read hZ firstSlot
  apply mem
  · exact hz _ (sub (double_col_left F (ok z) (forward z) (back z) _
      (Pattern.size_column Y T firstSlot E (forward z))))
  · rw [← eq, LinearEquiv.symm_apply_apply]
    exact hz _ (sub (double_col_right F (ok z) (forward z) (back z) _
      (Pattern.size_column Y T firstSlot E (back z))))

end PersistentTrace.Fourier
