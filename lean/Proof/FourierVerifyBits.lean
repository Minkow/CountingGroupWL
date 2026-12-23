module
public import Proof.FourierVerifyScript

@[expose] public section

/-!
Binary serialization with fixed-length slots. Tags distinguish inputs,
additions, subtractions and products. An absent line occupies one tag
and a zero-padded slot. The public order indexes the transition tables.
-/
set_option autoImplicit false
namespace PersistentTrace.RO.Tape

abbrev Bits (n : ℕ) := Fin n → Bool
abbrev Pack (A : Type) (n : ℕ) := A ↪ Bits n

namespace Pack
variable {A B : Type} {a b n : ℕ}

def bool : Pack Bool 1 := ⟨fun z _ => z, fun _ _ h => congrFun h 0⟩

def pair (c : Pack A a) (d : Pack B b) : Pack (A × B) (a+b) where
  toFun p := Fin.append (c p.1) (d p.2)
  inj' := by
    intro p q h
    change Fin.append _ _ = Fin.append _ _ at h
    apply Prod.ext
    · exact c.injective (funext fun i => by simpa using congrFun h (Fin.castAdd b i))
    · exact d.injective (funext fun i => by simpa using congrFun h (Fin.natAdd a i))

/-- Inspect just the requested position. This avoids traversing a
prefix of a nested slot when one bit of it is requested. -/
def tag (z : Bool) (u : Bits a) : Bits (a+1)
  | ⟨0,_⟩ => z
  | ⟨j+1,h⟩ => u ⟨j,Nat.lt_of_succ_lt_succ h⟩

theorem tag_eq (z : Bool) (u : Bits a) : tag z u = @Fin.cons a (fun _ => Bool) z u := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j => rfl

theorem tag_inj {x y : Bool} {u v : Bits a} (e : tag x u = tag y v) :
    x = y ∧ u = v :=
  ⟨congrFun e 0, funext fun i => congrFun e i.succ⟩

def optional (c : Pack A a) : Pack (Option A) (a+1) where
  toFun p := match p with
    | none => tag false (fun _ => false)
    | some x => tag true (c x)
  inj' := by
    rintro (_|x) (_|y) h
    · rfl
    · exact Bool.false_ne_true (tag_inj h).1 |>.elim
    · exact Bool.false_ne_true (tag_inj h).1.symm |>.elim
    · exact congrArg some (c.injective (tag_inj h).2)

def either (c : Pack A a) (d : Pack B b) : Pack (A ⊕ B) (a+b+1) where
  toFun p := match p with
    | .inl x => tag false (Fin.append (c x) (fun _ => false))
    | .inr y => tag true (Fin.append (fun _ => false) (d y))
  inj' := by
    rintro (x|x) (y|y) h
    · apply congrArg Sum.inl
      apply c.injective
      ext i
      simpa using congrFun (tag_inj h).2 (Fin.castAdd b i)
    · exact Bool.false_ne_true (tag_inj h).1 |>.elim
    · exact Bool.false_ne_true (tag_inj h).1.symm |>.elim
    · apply congrArg Sum.inr
      apply d.injective
      ext i
      simpa using congrFun (tag_inj h).2 (Fin.natAdd a i)

def array (e : Fin n → A) (he : Function.Surjective e) (c : Pack B b) :
    Pack (A → B) (n*b) where
  toFun f i :=
    let j : Fin n × Fin b := finProdFinEquiv.symm i
    c (f (e j.1)) j.2
  inj' := by
    intro f g h
    funext x
    obtain ⟨i, rfl⟩ := he x
    apply c.injective
    funext j
    simpa using congrFun h (finProdFinEquiv (i,j))

def index (n : ℕ) : Pack (Fin n) (Nat.clog 2 n) where
  toFun i j := i.val.testBit j.val
  inj' := by
    intro i j h
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases hk : k < Nat.clog 2 n
    · exact congrFun h ⟨k,hk⟩
    have hn := (Nat.le_pow_clog (b := 2) (by decide) n).trans
      (Nat.pow_le_pow_right (by decide) (le_of_not_gt hk))
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
      Nat.div_eq_of_lt (i.isLt.trans_le hn), Nat.div_eq_of_lt (j.isLt.trans_le hn)]

abbrev Bounded (A : Type) (L : ℕ) := {s : List A // s.length ≤ L}

def list (L : ℕ) (c : Pack A a) : Pack (Bounded A L) (L*(a+1)) :=
  let send : Bounded A L → (Fin L → Option A) := fun s i => s.val[i.val]?
  let e : Bounded A L ↪ (Fin L → Option A) := ⟨send, by
    intro s t h
    apply Subtype.ext
    apply List.ext_getElem?
    intro i
    by_cases hi : i < L
    · exact congrFun h ⟨i, hi⟩
    rw [List.getElem?_eq_none (s.property.trans (le_of_not_gt hi)),
      List.getElem?_eq_none (t.property.trans (le_of_not_gt hi))]⟩
  e.trans (array id Function.surjective_id (optional c))

end Pack

def wordBits (n w : ℕ) := w*2 + (n*(2*(w*(w*2))) + w*2)
def slotBits (n w L : ℕ) :=
  let a := Nat.clog 2 (L+1)
  let b := wordBits n w
  b + (a + ((1+a)+b+1) + 1) + 1

def proofBits (n w L : ℕ) := L * slotBits n w L

theorem exact_cost (n w L : ℕ) :
    proofBits n w L = L * (8*n*w^2 + 8*w + 2*Nat.clog 2 (L+1) + 4) := by
  unfold proofBits slotBits wordBits
  ring

theorem polynomial_cost (n w L : ℕ) :
    proofBits n w L ≤ L * (8*n*w^2 + 8*w + 2*L + 4) := by
  have h : Nat.clog 2 (L+1) ≤ L :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr Nat.lt_two_pow_self
  rw [exact_cost]
  exact Nat.mul_le_mul_left _ (by omega)

variable {X F : Type} [Field F] (o : Order X)

def wordPack (w : ℕ) : Pack (Word X w) (wordBits o.vars.length w) :=
  let sign := Pack.pair Pack.bool Pack.bool
  let vec := Pack.array (id : Fin w → _) Function.surjective_id sign
  let mat := Pack.array (id : Fin w → _) Function.surjective_id vec
  let both := Pack.array finTwoEquiv finTwoEquiv.surjective mat
  let step := Pack.array o.vars.get (fun x => List.mem_iff_get.mp (o.complete x)) both
  Pack.pair vec (Pack.pair step vec)

def linePack (w L : ℕ) : Pack (Line X w L) (slotBits o.vars.length w L - 1) :=
  let addr := Pack.index (L+1)
  let word := wordPack o w
  Pack.pair word (Pack.optional
    (Pack.pair addr (Pack.either (Pack.pair Pack.bool addr) word)))

abbrev Files (X : Type) (w L : ℕ) := Pack.Bounded (Line X w L) L

def serialize (w L : ℕ) : Pack (Files X w L) (proofBits o.vars.length w L) :=
  Pack.list L (linePack o w L)

theorem order_length [Fintype X] : o.vars.length = Fintype.card X := by
  classical
  rw [← List.toFinset_card_of_nodup o.unique,
    show o.vars.toFinset = Finset.univ from
      Finset.eq_univ_of_forall (fun x => List.mem_toFinset.mpr (o.complete x))]
  rfl

variable {C : System X F} {L : ℕ} {book : List (Word X C.width)}

theorem serialized_script [DecidableEq F] (hb : Inputs C book)
    {l : List (Fn X F)} (hl : l.length ≤ L) :
    C.Script l ↔ ∃ bits : Bits (proofBits C.order.vars.length C.width L),
      ∃! s : Files X C.width L, serialize C.order C.width L s = bits ∧
      verify C book s.val = true ∧ lines C s.val = l := by
  constructor
  · intro h
    obtain ⟨s, hv, e⟩ := verify_complete hb h hl
    let u : Files X C.width L :=
      ⟨s, by rw [← e, lines, List.length_map] at hl; exact hl⟩
    exact ⟨_, u, ⟨rfl, hv, e⟩, fun _ h' => (serialize _ _ _).injective h'.1⟩
  · rintro ⟨_, s, ⟨_, hv, rfl⟩, _⟩
    exact verify_sound hb hv

end PersistentTrace.RO.Tape
