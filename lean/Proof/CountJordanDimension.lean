module
public import Proof.CountJordanSplit

@[expose] public section

/-! The entries of a Jordan list determine kernel dimensions, geometric
multiplicities and the full centralizer dimension. Indices of equal-sized
blocks are counted with their multiplicities. -/

noncomputable section
namespace PersistentTrace.Counting.Jordan
set_option autoImplicit false
open Module
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] {T : Module.End K V} {S : Module.End K W}
    {l r : List (K × ℕ)}

def dimension (l : List (K × ℕ)) : ℕ := (l.map fun b => b.2+1).sum

def weight (l : List (K × ℕ)) (a : K) (m : ℕ) : ℕ :=
  (l.map fun b => if a = b.1 then min m (b.2+1) else 0).sum

/-- Number of blocks at a of size at least h+1. -/
def width (l : List (K × ℕ)) (a : K) (h : ℕ) : ℕ :=
  (l.map fun b => if a = b.1 ∧ h ≤ b.2 then 1 else 0).sum

/-- Sum of the smaller sizes over ordered pairs at equal eigenvalues. -/
def pairs (l r : List (K × ℕ)) : ℕ :=
  (l.map fun b => weight r b.1 (b.2+1)).sum

omit [Field K] in
theorem width_zero (l : List (K × ℕ)) (a : K) : width l a 0 = weight l a 1 := by
  simp [width,weight]

omit [Field K] in
theorem width_le (l : List (K × ℕ)) (a : K) (h : ℕ) :
    width l a h ≤ width l a 0 := by
  induction l with
  | nil => exact le_rfl
  | cons b l ih =>
    change (if a = b.1 ∧ h ≤ b.2 then 1 else 0) + width l a h ≤
      (if a = b.1 ∧ 0 ≤ b.2 then 1 else 0) + width l a 0
    apply Nat.add_le_add _ ih
    split
    · next h' => rw [ite_eq_left ⟨h'.1,Nat.zero_le _⟩]
    · exact Nat.zero_le _

theorem Form.finite (h : Form K T l) : FiniteDimensional K V := by
  induction h with
  | empty _ hs =>
    have := hs
    infer_instance
  | extend _ _ e _ _ ih => exact e.finiteDimensional

theorem Form.dim (h : Form K T l) :
    finrank K V = dimension l := by
  induction h with
  | empty _ hs =>
    have := hs
    exact finrank_zero_of_subsingleton
  | extend W U e _ hh ih =>
    have := hh.finite
    rw [← e.finrank_eq, finrank_prod, finrank_pi, Fintype.card_fin, ih]
    rfl

theorem Form.nullity (h : Form K T l) (a : K) (m : ℕ) :
    finrank K (LinearMap.ker ((T-a • 1)^m)) = weight l a m := by
  induction h with
  | empty _ hs =>
    have := hs
    exact finrank_zero_of_subsingleton
  | extend _ _ e he hh ih =>
    have := hh.finite
    rw [kernel_split e he,block_kernel,ih]
    rfl

theorem Form.geom (h : Form K T l) (a : K) :
    finrank K (T.eigenspace a) = width l a 0 := by
  rw [Module.End.eigenspace_def,width_zero,← h.nullity,pow_one]

theorem Form.hom 
    (h : Form K T l) (h' : Form K S r) : finrank K (intertwine T S) = pairs l r := by
  induction h with
  | empty _ hs =>
    have := hs
    exact finrank_zero_of_subsingleton
  | extend _ _ e he hh ih =>
    have := hh.finite
    have := h'.finite
    rw [hom_split S e he, hom_block, h'.nullity, ih]
    rfl

theorem Form.centralizer (h : Form K T l) :
    finrank K (intertwine T T) = pairs l l := h.hom h

end PersistentTrace.Counting.Jordan
