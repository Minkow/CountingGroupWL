module
public import Proof.PortDiffChart

@[expose] public section

/-! Shared linear rows for the ordinary PC and Boolean ROABP proofs.
Both interpretations derive equations of two rows by asking their images.
The reference row is an ordinary full row sum. It represents the constant
one without introducing affine variables. -/

noncomputable section
namespace PersistentTrace.Differences
set_option autoImplicit false
open Encoding Fourier Tests Module
open scoped Classical

abbrev LinearRow (K X : Type) [Field K] := Module.Dual K (X → K)

variable {K X G H V W : Type} [Field K] [Group G] [Group H] [Fintype H]
    [AddCommGroup V] [AddCommGroup W] {c : G} {d : H}

def linear (idx : G × H → X) (a : G) (w : H → K) : LinearRow K X :=
  ∑ b, w b • LinearMap.proj (idx (a,b))

omit [Group G] [Group H] in
theorem linear_apply (idx : G × H → X) (a : G) (w : H → K) (u : X → K) :
    linear idx a w u = ∑ b, w b * u (idx (a,b)) := by
  simp [linear, LinearMap.sum_apply]

omit [Group G] [Group H] in
theorem linear_smul (idx : G × H → X) (a : G) (w : H → K) (z : K) :
    linear idx a (fun b => z * w b) = z • linear idx a w := by
  simp only [linear, Finset.smul_sum, smul_smul]

variable (P : Chart c V) (Q : Chart d W)

/-- Outside the target subgroup all weights are zero. -/
def weight (Q : Chart d W) (f : W → K) (b : H) : K :=
  if h : b ∈ Q.group then f (Q.q ⟨b,h⟩) else 0

omit [Fintype H] in
theorem weight_mem (f : W → K) {b : H} (h : b ∈ Q.group) :
    weight Q f b = f (Q.q ⟨b,h⟩) := dite_eq_left h

def pull (idx : G × H → X) : (W → K) →ₗ[K] (P.group → LinearRow K X) where
  toFun f x := linear idx x.val (weight Q f)
  map_add' f g := by
    funext x
    apply LinearMap.ext
    intro u
    simp only [Pi.add_apply, LinearMap.add_apply, linear_apply, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro b _
    by_cases hb : b ∈ Q.group <;> simp [weight, hb, add_mul]
  map_smul' z f := by
    funext x
    apply LinearMap.ext
    intro u
    simp only [RingHom.id_apply, Pi.smul_apply, LinearMap.smul_apply, smul_eq_mul, linear_apply,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    by_cases hb : b ∈ Q.group <;> simp [weight, hb, mul_assoc]

def guarded (g : Finset (G × H)) : Option (P.group × Q.group) → Finset (G × H)
  | none => g
  | some (a,b) => insert (a.val,b.val) g

def Compare {S : Type} (idx : G × H → X) (g : Finset (G × H)) (D n : ℕ)
    (E : Engine K P.group Q.group (LinearRow K X) S) : Prop :=
  ∀ (s : S) (t : Option (P.group × Q.group)) (a a' : G) (w w' : H → K),
    (∀ r : Finset (G × H), Live TableBad D r → guarded P Q g t ⊆ r →
       ∀ b b', (a,b) ∈ r → (a',b') ∈ r → w b = w' b') →
    E.cost s n t (linear idx a w - linear idx a' w')

variable {D n : ℕ} {S : Type} {g : Finset (G × H)} {idx : G × H → X}
    {E : Engine K P.group Q.group (LinearRow K X) S}

/-- Both local rules use membership and a single multiplication entry.
The larger linear-algebra calculation is independent of the encoding. -/
def rows (hd : 5 ≤ D) (hc : (c,d) ∈ g) (cmp : Compare P Q idx g D n E) :
    Inputs E P.q Q.q where
  P := pull P Q idx
  ref := linear idx 1 (fun _ => 1)
  localCost := n
  initial s x := by
    rw [← linear_smul]
    apply cmp s none x.val 1 _ _
    intro r hr hg b b' hb _
    have h := membership P Q hr hd (hg hc) hb
    have he := null_test P Q hr hd (hg hc) (x := x) (y := ⟨b,h⟩) hb
    rw [weight_mem Q _ h, mul_one]
    simp only [deltaZero, he]
  move s h b x f := by
    apply cmp s (some (h,b)) (x*h).val x.val _ _
    intro r hr hg z y hz hy
    have hc' := hg (Finset.mem_insert_of_mem hc)
    have hb := hg (Finset.mem_insert_self _ _)
    have hy' := membership P Q hr hd hc' hy
    have hz' := membership P Q hr hd hc' hz
    have he : y*b.val = z := (hr.table hy hb hz).mp rfl
    rw [weight_mem Q _ hz', weight_mem Q _ hy', translate_apply, ← Q.additive]
    exact congrArg (fun a => f (Q.q a)) (Subtype.ext he.symm)

end PersistentTrace.Differences
