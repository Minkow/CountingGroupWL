module
public import Proof.FourierVerifier

@[expose] public section

/-!
Explicit left inverses for the bit encodings. A decoder always returns
a bounded file. The final comparison with a fresh serialization rejects
noncanonical tags, addresses and padding.
-/
set_option autoImplicit false
namespace PersistentTrace.RO.Tape

structure Parse {A : Type} {a : ℕ} (e : Pack A a) where
  run : Bits a → A
  inverse : ∀ x, run (e x) = x

namespace Parse
variable {A B : Type} {a b n : ℕ} {e : Pack A a} {f : Pack B b}

def bool : Parse Pack.bool := ⟨fun u => u 0, fun _ => rfl⟩

def left (b : ℕ) (u : Bits (a+b)) : Bits a := fun i => u (Fin.castAdd b i)
def right (a : ℕ) (u : Bits (a+b)) : Bits b := fun i => u (Fin.natAdd a i)
def tail (u : Bits (a+1)) : Bits a := fun i => u i.succ

theorem left_back (x : Bits a) (y : Bits b) : left b (Fin.append x y) = x :=
  funext (Fin.append_left x y)
theorem right_back (x : Bits a) (y : Bits b) : right a (Fin.append x y) = y :=
  funext (Fin.append_right x y)
theorem tail_back (z : Bool) (u : Bits a) : tail (Pack.tag z u) = u :=
  funext fun _ => rfl

def pair (p : Parse e) (q : Parse f) : Parse (Pack.pair e f) where
  run u := (p.run (left b u), q.run (right a u))
  inverse x := by
    change (p.run (left b (Fin.append (e x.1) (f x.2))),
      q.run (right a (Fin.append (e x.1) (f x.2)))) = x
    rw [left_back, right_back, p.inverse, q.inverse]

def optional (p : Parse e) : Parse (Pack.optional e) where
  run u := if u 0 then some (p.run (tail u)) else none
  inverse x := by
    cases x with
    | none => rfl
    | some x =>
      change some (p.run (tail (Pack.tag true (e x)))) = _
      rw [tail_back, p.inverse]

def either (p : Parse e) (q : Parse f) : Parse (Pack.either e f) where
  run u := if u 0 then .inr (q.run (right a (tail u))) else .inl (p.run (left b (tail u)))
  inverse x := by
    cases x with
    | inl x =>
      change Sum.inl (p.run (left b (tail (Pack.tag false
        (Fin.append (e x) (fun _ => false)))))) = _
      rw [tail_back, left_back, p.inverse]
    | inr x =>
      change Sum.inr (q.run (right a (tail (Pack.tag true
        (Fin.append (fun _ => false) (f x)))))) = _
      rw [tail_back, right_back, q.inverse]

def array {g : Fin n → A} {hg : Function.Surjective g} (idx : A → Fin n)
    (hi : Function.RightInverse idx g) (q : Parse f) : Parse (Pack.array g hg f) where
  run u x := q.run (fun j => u (finProdFinEquiv (idx x, j)))
  inverse v := by
    funext x
    change q.run (fun j => f (v (g ((finProdFinEquiv.symm
      (finProdFinEquiv (idx x,j))).1))) ((finProdFinEquiv.symm
      (finProdFinEquiv (idx x,j))).2)) = v x
    simp only [Equiv.symm_apply_apply, hi x, q.inverse]

def address (L : ℕ) : Parse (Pack.index (L+1)) where
  run u := ((List.finRange (L+1)).find? fun i => decide (Pack.index (L+1) i = u)).getD 0
  inverse i := by
    cases h : (List.finRange (L+1)).find?
        (fun j => decide (Pack.index (L+1) j = Pack.index (L+1) i)) with
    | none =>
      have he := List.find?_eq_none.mp h i (List.mem_finRange _)
      simp at he
    | some j =>
      have he : Pack.index (L+1) j = Pack.index (L+1) i := by
        simpa only [decide_eq_true_eq] using List.find?_some h
      exact (Pack.index _).injective he

def slots (L : ℕ) (d : Fin L → Option A) :=
  (List.ofFn d).filterMap id

theorem slots_size (L : ℕ) (d : Fin L → Option A) : (slots L d).length ≤ L :=
  (List.length_filterMap_le _ _).trans (by rw [List.length_ofFn])

theorem slots_inverse (L : ℕ) (s : List A) (hs : s.length ≤ L) :
    slots L (fun i => s[i.val]?) = s := by
  unfold slots
  induction L generalizing s with
  | zero =>
    have he := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hs)
    simp [he]
  | succ L ih =>
    cases s with
    | nil =>
      rw [List.ofFn_succ, List.filterMap_cons]
      exact ih [] (Nat.zero_le _)
    | cons x s =>
      rw [List.length_cons] at hs
      rw [List.ofFn_succ, List.filterMap_cons]
      simpa using congrArg (List.cons x) (ih s (Nat.le_of_succ_le_succ hs))

def list (L : ℕ) (p : Parse e) : Parse (Pack.list L e) :=
  let q : Parse (Pack.array (id : Fin L → _) Function.surjective_id (Pack.optional e)) :=
    array id (fun _ => rfl) (optional p)
  ⟨fun u => ⟨slots L (q.run u), slots_size _ _⟩, by
    intro s
    apply Subtype.ext
    let d := fun i : Fin L => s.val[i.val]?
    change slots L (q.run (Pack.array id Function.surjective_id (Pack.optional e) d)) = s.val
    rw [q.inverse]
    exact slots_inverse _ _ s.property⟩

end Parse

variable {X F : Type} [DecidableEq X] (o : Order X)

def readIndex (x : X) : Fin o.vars.length :=
  ⟨o.vars.idxOf x, List.idxOf_lt_length_iff.mpr (o.complete x)⟩

theorem readIndex_correct : Function.RightInverse (readIndex o) o.vars.get :=
  fun x => List.getElem_idxOf (readIndex o x).isLt

def wordParser (w : ℕ) : Parse (wordPack o w) := by
  unfold wordPack
  dsimp only
  let sign := Parse.pair Parse.bool Parse.bool
  let vec := Parse.array (g := (id : Fin w → _)) (hg := Function.surjective_id)
    id (fun _ => rfl) sign
  let mat := Parse.array (g := (id : Fin w → _)) (hg := Function.surjective_id)
    id (fun _ => rfl) vec
  let both := Parse.array (g := finTwoEquiv) (hg := finTwoEquiv.surjective)
    finTwoEquiv.symm finTwoEquiv.right_inv mat
  exact Parse.pair vec (Parse.pair (Parse.array _ (readIndex_correct o) both) vec)

def lineParser (w L : ℕ) : Parse (linePack o w L) :=
  let addr := Parse.address L
  let word := wordParser o w
  Parse.pair word (Parse.optional
    (Parse.pair addr (Parse.either (Parse.pair Parse.bool addr) word)))

def deserialize (w L : ℕ) : Parse (serialize o w L) := Parse.list L (lineParser o w L)

@[simp] theorem roundTrip (w L : ℕ) (s : Files X w L) :
    (deserialize o w L).run (serialize o w L s) = s :=
  (deserialize o w L).inverse s

variable [Field F] [DecidableEq F] (C : System X F) (book : List (Word X C.width))
    (L : ℕ)

def binary (u : Bits (proofBits C.order.vars.length C.width L)) :
    Meter (totalWork C.order.vars.length C.width book.length L) :=
  let s := (deserialize C.order C.width L).run u
  if serialize C.order C.width L s = u then
    Meter.grow (Nat.add_le_add_right (work_mono le_rfl s.property) _)
      (refute C book s.val)
  else Meter.reject _

theorem binary_iff (u : Bits (proofBits C.order.vars.length C.width L)) :
    (binary C book L u).ok = true ↔ ∃ s : Files X C.width L,
      serialize C.order C.width L s = u ∧ (refute C book s.val).ok = true := by
  constructor
  · unfold binary
    dsimp only
    split
    · rename_i h
      exact fun hv => ⟨_, h, hv⟩
    · intro h
      cases h
  · rintro ⟨s, rfl, h⟩
    simp only [binary, roundTrip, ↓reduceIte, Meter.grow]
    exact (congrArg (fun v : Files X C.width L => (refute C book v.val).ok)
      (roundTrip C.order C.width L s)).trans h

theorem binary_sound (hb : Inputs C book)
    (u : Bits (proofBits C.order.vars.length C.width L)) (h : (binary C book L u).ok = true) :
    ∃ s : Files X C.width L, serialize C.order C.width L s = u ∧
      ∃ l, lines C s.val = 1::l ∧ C.Script (1::l) := by
  obtain ⟨s, e, hv⟩ := (binary_iff _ _ _ _).mp h
  exact ⟨s, e, refute_sound _ _ hb _ hv⟩

theorem binary_complete (hb : Inputs C book) {l : List (Fn X F)}
    (hl : C.Script (1::l)) (hL : (1::l).length ≤ L) :
    ∃ u, (binary C book L u).ok = true := by
  obtain ⟨s, _, hv⟩ := refute_complete _ _ hb hl hL
  exact ⟨_, (binary_iff _ _ _ _).mpr ⟨s, rfl, hv⟩⟩

end PersistentTrace.RO.Tape
