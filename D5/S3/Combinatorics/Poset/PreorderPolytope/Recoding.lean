/- GID: D5/S3/Combinatorics/Poset/PreorderPolytope/Recoding
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Poset/PreorderPolytope/Recoding
   mirror-E: none(waiver:symbolic-preorder-polytope-proof)
   anchors: []
   utility: none
   digest: Recode cover-transition paths as accepted column words. -/

import Mathlib.Logic.Equiv.Defs

/-! Column words and cover-transition paths for the bijection in Remark 4.4. -/

namespace ClarkeDavisHigashitani

inductive State where
  | S | A
  deriving DecidableEq, Repr

inductive Letter where
  | B | U | L | X | D
  deriving DecidableEq, Repr

/-- Column paths must finish at S. -/
inductive ColumnPath : State → Nat → Type where
  | nil : ColumnPath .S 0
  | B : ColumnPath s n → ColumnPath s (n + 1)
  | U : ColumnPath .S n → ColumnPath s (n + 1)
  | L : ColumnPath .A n → ColumnPath s (n + 1)
  | X : ColumnPath .S n → ColumnPath s (n + 1)
  | D : ColumnPath .S n → ColumnPath .S (n + 1)

/-- The constructor names give the digits in the two poset transition tables.
A path may end in either state. -/
inductive PosetPath : State → Nat → Type where
  | nil : PosetPath s 0
  | zero : PosetPath .S n → PosetPath s (n + 1)
  | one : PosetPath .S n → PosetPath s (n + 1)
  | two : PosetPath .S n → PosetPath s (n + 1)
  | three : PosetPath .A n → PosetPath s (n + 1)
  | four : PosetPath .A n → PosetPath .A (n + 1)
  | five : PosetPath .A n → PosetPath .A (n + 1)

namespace PosetPath

/-- Reinterpret an empty path or the first common digit with incoming state A. -/
def fromA : PosetPath .S n → PosetPath .A n
  | .nil => .nil
  | .zero p => .zero p
  | .one p => .one p
  | .two p => .two p
  | .three p => .three p

end PosetPath

/-- At A, the left summand signals an empty 4/5 prefix. The right summand
encodes a nonempty 4/5 prefix by B/L ending at U/X, followed by its suffix. -/
@[reducible] def Recoded : State → Nat → Type
  | .S, n => ColumnPath .S n
  | .A, n => ColumnPath .S n ⊕ ColumnPath .A n

private def withEmptyRun (s : State) (w : ColumnPath .S n) : Recoded s n :=
  match s with
  | .S => w
  | .A => .inl w

/-- At a digit 3, an empty run emits D and a nonempty run emits L followed by
the encoded run. Digits 4 and 5 prepend B and L to a pending run, or U and X
if they are its last bit. -/
def recode : PosetPath s n → Recoded s n
  | .nil => withEmptyRun _ .nil
  | .zero p => withEmptyRun _ (.B (recode p))
  | .one p => withEmptyRun _ (.U (recode p))
  | .two p => withEmptyRun _ (.X (recode p))
  | .three p =>
    withEmptyRun _ (match recode p with
      | .inl w => .D w
      | .inr w => .L w)
  | .four p => .inr (match recode p with
      | .inl w => .U w
      | .inr w => .B w)
  | .five p => .inr (match recode p with
      | .inl w => .X w
      | .inr w => .L w)

private theorem recode_fromA (p : PosetPath .S n) :
    recode p.fromA = Sum.inl (recode p) := by
  cases p <;> rfl

/-- Read a column path. After L at S, the A cases consume B/L until
the first U/X, restoring the incoming A of the remaining poset suffix. -/
def decode : ColumnPath s n → PosetPath s n
  | .nil => .nil
  | @ColumnPath.B s _ w =>
    match s with
    | .S => .zero (decode w)
    | .A => .four (decode w)
  | @ColumnPath.U _ s w =>
    match s with
    | .S => .one (decode w)
    | .A => .four (decode w).fromA
  | @ColumnPath.L _ s w =>
    match s with
    | .S => .three (decode w)
    | .A => .five (decode w)
  | @ColumnPath.X _ s w =>
    match s with
    | .S => .two (decode w)
    | .A => .five (decode w).fromA
  | .D w => .three (decode w).fromA

private def decodeRecoded (s : State) (w : Recoded s n) : PosetPath s n :=
  match s with
  | .S => decode w
  | .A =>
    match w with
    | .inl w => (decode w).fromA
    | .inr w => decode w

private theorem decodeRecoded_recode (p : PosetPath s n) :
    decodeRecoded s (recode p) = p := by
  induction p with
  | @nil s => cases s <;> rfl
  | @zero _ s _ ih => cases s <;> simp_all [recode, withEmptyRun, decodeRecoded, decode, PosetPath.fromA]
  | @one _ s _ ih => cases s <;> simp_all [recode, withEmptyRun, decodeRecoded, decode, PosetPath.fromA]
  | @two _ s _ ih => cases s <;> simp_all [recode, withEmptyRun, decodeRecoded, decode, PosetPath.fromA]
  | @three _ s p ih =>
    cases s <;> cases h : recode p <;>
      simp_all [recode, withEmptyRun, decodeRecoded, decode, PosetPath.fromA]
  | four p ih =>
    cases h : recode p <;> simp_all [recode, decodeRecoded, decode]
  | five p ih =>
    cases h : recode p <;> simp_all [recode, decodeRecoded, decode]

private theorem recode_decode (w : ColumnPath s n) :
    recode (decode w) =
      (match s with
        | .S => w
        | .A => Sum.inr w : Recoded s n) := by
  induction w with
  | nil => rfl
  | @B s _ _ ih => cases s <;> simp_all [decode, recode, withEmptyRun]
  | @U _ s _ ih => cases s <;> simp_all [decode, recode, withEmptyRun, recode_fromA]
  | @L _ s _ ih => cases s <;> simp_all [decode, recode, withEmptyRun]
  | @X _ s _ ih => cases s <;> simp_all [decode, recode, withEmptyRun, recode_fromA]
  | D _ ih => simp_all [decode, recode, withEmptyRun, recode_fromA]

def pathEquiv (n : Nat) : PosetPath .S n ≃ ColumnPath .S n where
  toFun := recode
  invFun := decode
  left_inv p := decodeRecoded_recode p
  right_inv w := recode_decode w

/-- Acceptance in the partial column automaton. -/
def wordAccepted (s : State) : List Letter → Prop
  | [] => s = .S
  | .B :: w => wordAccepted s w
  | .U :: w => wordAccepted .S w
  | .L :: w => wordAccepted .A w
  | .X :: w => wordAccepted .S w
  | .D :: w => s = .S ∧ wordAccepted .S w

abbrev TerminalWords (n : Nat) :=
  {w : List Letter // w.length = n ∧ wordAccepted .S w}

namespace ColumnPath

def letters : ColumnPath s n → List Letter
  | .nil => []
  | .B w => .B :: w.letters
  | .U w => .U :: w.letters
  | .L w => .L :: w.letters
  | .X w => .X :: w.letters
  | .D w => .D :: w.letters

@[simp] theorem letters_length (w : ColumnPath s n) : w.letters.length = n := by
  induction w <;> simp_all [letters]

theorem letters_accepted (w : ColumnPath s n) : wordAccepted s w.letters := by
  induction w <;> simp_all [letters, wordAccepted]

def ofLetters : (s : State) → (w : List Letter) → wordAccepted s w → ColumnPath s w.length
  | .S, [], _ => .nil
  | .A, [], h => nomatch h
  | s, .B :: w, h => .B (ofLetters s w h)
  | _, .U :: w, h => .U (ofLetters .S w h)
  | _, .L :: w, h => .L (ofLetters .A w h)
  | _, .X :: w, h => .X (ofLetters .S w h)
  | .S, .D :: w, h => .D (ofLetters .S w h.2)
  | .A, .D :: _, h => nomatch h.1

@[simp] theorem letters_ofLetters (h : wordAccepted s w) : (ofLetters s w h).letters = w := by
  induction w generalizing s with
  | nil =>
    cases s with
    | S => rfl
    | A => cases h
  | cons a _ ih =>
    cases a <;> cases s <;> first
    | exact congrArg (List.cons _) (ih _)
    | exact False.elim (State.noConfusion h.1)

theorem letters_injective : Function.Injective (@letters s n) := by
  intro w
  induction w with
  | nil => intro v _; cases v; rfl
  | B w ih => intro v h; cases v <;> first | exact congrArg _ (ih (List.cons.inj h).2) | simp [letters] at h
  | U w ih => intro v h; cases v <;> first | exact congrArg _ (ih (List.cons.inj h).2) | simp [letters] at h
  | L w ih => intro v h; cases v <;> first | exact congrArg _ (ih (List.cons.inj h).2) | simp [letters] at h
  | X w ih => intro v h; cases v <;> first | exact congrArg _ (ih (List.cons.inj h).2) | simp [letters] at h
  | D w ih => intro v h; cases v <;> first | exact congrArg _ (ih (List.cons.inj h).2) | simp [letters] at h

theorem letters_cast (h : n = m) (w : ColumnPath s n) :
    (h ▸ w : ColumnPath s m).letters = w.letters := by
  subst m
  rfl

def wordEquiv (n : Nat) : ColumnPath .S n ≃ TerminalWords n where
  toFun w := ⟨w.letters, w.letters_length, w.letters_accepted⟩
  invFun w := w.property.1 ▸ ofLetters .S w.val w.property.2
  left_inv w := by
    apply letters_injective
    rw [letters_cast, letters_ofLetters]
  right_inv w := by
    apply Subtype.ext
    exact (letters_cast w.property.1 _).trans (letters_ofLetters w.property.2)

end ColumnPath

/-- The length is preserved in both directions for every n, including zero. -/
def wordPosetPathEquiv (n : Nat) : TerminalWords n ≃ PosetPath .S n :=
  ((pathEquiv n).trans (ColumnPath.wordEquiv n)).symm

theorem decode_encode_word (n : Nat) (w : TerminalWords n) :
    (wordPosetPathEquiv n).symm (wordPosetPathEquiv n w) = w :=
  (wordPosetPathEquiv n).left_inv w

theorem encode_decode_path (n : Nat) (p : PosetPath .S n) :
    wordPosetPathEquiv n ((wordPosetPathEquiv n).symm p) = p :=
  (wordPosetPathEquiv n).right_inv p

example : wordPosetPathEquiv 0 ⟨[], rfl, rfl⟩ = PosetPath.nil := rfl
example : (wordPosetPathEquiv 0).symm PosetPath.nil = ⟨[], rfl, rfl⟩ := rfl

end ClarkeDavisHigashitani
