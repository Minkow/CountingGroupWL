module
public import Proof.FourierVerify

@[expose] public section

/-!
A field-independent two-bit sign code, with zero-padded state sets.
Both transition matrices at every variable are part of the tape.
-/
set_option autoImplicit false
namespace PersistentTrace.RO
namespace Tape

abbrev Sign := Bool × Bool
abbrev Word (X : Type) (w : ℕ) :=
  (Fin w → Sign) × (X → Bool → Fin w → Fin w → Sign) × (Fin w → Sign)

variable {F S X : Type} [Field F] {w : ℕ}

def read (F : Type) [Field F] (b : Sign) : F :=
  if b.1 then (if b.2 then -1 else 1) else 0

theorem read_ok (b : Sign) : Signed (read F b) := by
  unfold read
  split
  · split <;> simp
  · simp

def machine (F : Type) [Field F] (c : Word X w) : Machine X F (Fin w) where
  start i := read F (c.1 i)
  step x b i j := read F (c.2.1 x b i j)
  stop i := read F (c.2.2 i)
  start_ok _ := read_ok _
  step_ok _ _ _ _ := read_ok _
  stop_ok _ := read_ok _

noncomputable def value (F : Type) [Field F] (o : Order X) (c : Word X w) : Fn X F :=
  (machine F c).eval o

theorem realizes (o : Order X) (c : Word X w) : Width o w (value F o c) :=
  ⟨Fin w, inferInstance, machine F c, (Fintype.card_fin w).le, rfl⟩

section
variable [DecidableEq F]

def write (c : F) : Sign := (decide (c ≠ 0), decide (c ≠ 1))

theorem read_write {c : F} (h : Signed c) : read F (write c) = c := by
  rcases h with rfl|rfl|rfl
  · simp [write, read]
  · simp [write, read]
  · by_cases h : (-1 : F) = 1 <;> simp [write, read, h]

variable (e : S ↪ Fin w)
noncomputable def pad (u : S → F) : Fin w → Sign :=
  Function.extend e (fun i => write (u i)) (fun _ => (false, false))

theorem pad_on (u : S → F) (h : ∀ i, Signed (u i)) (i : S) :
    read F (pad e u (e i)) = u i := by
  rw [pad, e.injective.extend_apply]
  exact read_write (h _)

theorem pad_off (u : S → F) {j : Fin w} (hj : j ∉ Set.range e) :
    read F (pad e u j) = 0 := by
  rw [pad, Function.extend_apply' _ _ _ hj]
  rfl

variable (P : Machine X F S)
noncomputable def pack : Word X w :=
  (pad e P.start,
    fun x b => Function.extend e (fun i => pad e (P.step x b i)) (fun _ _ => (false, false)),
    pad e P.stop)

variable [Fintype S]
theorem pack_value (o : Order X) : value F o (pack e P) = P.eval o := by
  let Q := machine F (pack e P)
  have hs (x : X) (b : Bool) (i : S) (j : Fin w) :
      Q.step x b (e i) j = read F (pad e (P.step x b i) j) := by
    simp only [Q, machine, pack, e.injective.extend_apply]
  have hw (b : X → Bool) (l : List X) (i : S) :
      P.walk b l i = Q.walk b l (e i) := by
    induction l generalizing i with
    | nil => exact (pad_on e _ P.stop_ok i).symm
    | cons x l ih =>
      rw [Machine.walk, Machine.walk]
      apply Fintype.sum_of_injective e e.injective
      · intro j hj
        rw [hs, pad_off e _ hj, zero_mul]
      · intro j
        rw [hs, pad_on e _ (P.step_ok x (b x) i), ih]
  funext b
  symm
  change (∑ i, P.start i * P.walk b o.vars i) = ∑ j, Q.start j * Q.walk b o.vars j
  apply Fintype.sum_of_injective e e.injective
  · intro j hj
    rw [show Q.start j = 0 from pad_off e _ hj, zero_mul]
  · intro i
    rw [show Q.start (e i) = P.start i from pad_on e _ P.start_ok i, hw]

end

theorem represent {o : Order X} {f : Fn X F} (hf : Width o w f) :
    ∃ c : Word X w, value F o c = f := by
  classical
  obtain ⟨S, _, P, hp, rfl⟩ := hf
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (β := Fin w)
    (hp.trans (Fintype.card_fin w).ge)
  exact ⟨pack e P, pack_value e P o⟩
end Tape
end PersistentTrace.RO
