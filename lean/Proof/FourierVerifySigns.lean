module
public import Proof.FourierVerifyTape

@[expose] public section

/-!
Build the comparison matrices at the sign level. Forming a tensor entry
or changing the sign of a start vector needs only Boolean operations.
The field arithmetic in the verifier begins at the matrix-vector test.
-/
set_option autoImplicit false
namespace PersistentTrace.RO.Tape

def negateSign (s : Sign) : Sign := (s.1, !s.2)
def productSign (s t : Sign) : Sign := (s.1 && t.1, xor s.2 t.2)

variable (F : Type) [Field F] {X : Type} {w : ℕ}

theorem negateSign_read (s : Sign) : read F (negateSign s) = -read F s := by
  rcases s with ⟨_|_,_|_⟩ <;> simp [read, negateSign]

theorem productSign_read (s t : Sign) :
    read F (productSign s t) = read F s * read F t := by
  rcases s with ⟨_|_,_|_⟩ <;> rcases t with ⟨_|_,_|_⟩ <;> simp [read, productSign]

def negative (p : Word X w) : Machine X F (Fin w) :=
  machine F (show Word X w from (negateSign ∘ p.1, p.2))

def tensor (p q : Word X w) : Machine X F (Fin w × Fin w) where
  start i := read F (productSign (p.1 i.1) (q.1 i.2))
  step x b i j := read F (productSign (p.2.1 x b i.1 j.1) (q.2.1 x b i.2 j.2))
  stop i := read F (productSign (p.2.2 i.1) (q.2.2 i.2))
  start_ok _ := read_ok _
  step_ok _ _ _ _ := read_ok _
  stop_ok _ := read_ok _

theorem negative_eq (p : Word X w) :
    negative F p = (machine F p).opposite := by
  simp only [negative, machine, Machine.opposite, Function.comp_apply, negateSign_read]

theorem tensor_eq (p q : Word X w) :
    tensor F p q = (machine F p).prod (machine F q) := by
  simp only [tensor, machine, Machine.prod, productSign_read]

end PersistentTrace.RO.Tape
