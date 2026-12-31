/- GID: D5/S0/Computability/WordNetwork/WordROMTapeKernel
   generality: G
   mirror-B: D5/B/S0/Computability/WordNetwork/WordROMTapeKernel
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Computability.TuringMachine.StackTuringMachine]
   utility: none
   digest: The original tape move is an explicit finite statement on two binary stacks with an injective legal-tape encoding. -/

import Mathlib.Computability.TuringMachine.StackTuringMachine
import Mathlib.Data.Fintype.Basic
import D5.S0.Computability.WordNetwork.Tape

set_option autoImplicit false

namespace D5.S0.Computability.WordNetwork.WordROMTapeKernel

open D5.S0.Computability.WordNetwork
open Turing TM2

inductive Side where | left | right
  deriving DecidableEq, Inhabited

instance : Fintype Side where
  elems := {.left, .right}
  complete := by intro s; cases s <;> simp

abbrev Alphabet (_ : Side) := Bool
abbrev Store := Fin 4 × Fin 4
abbrev Stmt := TM2.Stmt Alphabet Unit Store

private def bits (w : Fin 4) : List Bool :=
  [w.val.testBit 0, w.val.testBit 1]

private def sideBits (ws : List (Fin 4)) : List Bool := ws.flatMap bits

private def bitValue (b : Bool) : Nat := b.toNat

private def setLow (s : Store) (b : Option Bool) : Store :=
  (s.1, ⟨bitValue (b.getD false), by cases b with
    | none => decide
    | some b => cases b <;> decide⟩)

private def setHigh (s : Store) (b : Option Bool) : Store :=
  (s.1, ⟨s.2.val % 2 + 2 * bitValue (b.getD false), by
    have hs := Nat.mod_lt s.2.val (by decide : 0 < 2)
    cases b with
    | none => simp [bitValue]; omega
    | some b => cases b <;> simp [bitValue] <;> omega⟩)

private def popWord (side : Side) (next : Stmt) : Stmt :=
  .pop side setLow (.pop side setHigh next)

private def pushWord (side : Side) (read : Store → Fin 4) (next : Stmt) : Stmt :=
  .push side (fun s => (read s).val.testBit 1)
    (.push side (fun s => (read s).val.testBit 0) next)

private def finish : Stmt := .halt

def move : Direction → Stmt
  | .stay => popWord .right (pushWord .right Prod.fst finish)
  | .right => popWord .right (pushWord .left Prod.fst finish)
  | .left => popWord .right (pushWord .right Prod.fst
      (popWord .left (pushWord .right Prod.snd finish)))

private def rails (left right : List (Fin 4)) : ∀ s, List (Alphabet s)
  | .left => sideBits left
  | .right => sideBits right

private theorem word_roundtrip (w : Fin 4) (s : Store) :
    setHigh (setLow s (some (w.val.testBit 0))) (some (w.val.testBit 1)) = (s.1, w) := by
  have reconstructed : ∀ w : Fin 4, ∀ old : Fin 4,
      (setHigh (setLow (old, 0) (some (w.val.testBit 0))) (some (w.val.testBit 1))).2 = w :=
    by decide
  exact Prod.ext rfl (reconstructed w s.1)

private theorem update_left (old new right : List (Fin 4)) :
    Function.update (rails old right) Side.left (sideBits new) = rails new right := by
  funext s
  cases s <;> simp [rails, Function.update]

private theorem update_right (left old new : List (Fin 4)) :
    Function.update (rails left old) Side.right (sideBits new) = rails left new := by
  funext s
  cases s <;> simp [rails, Function.update]

private theorem side_cons (w : Fin 4) (tail : List (Fin 4)) :
    sideBits (w :: tail) = w.val.testBit 0 :: w.val.testBit 1 :: sideBits tail := rfl

private theorem pop_eq (side : Side) (left right : List (Fin 4)) (s : Store) (next : Stmt) :
    stepAux (popWord side next) s (rails left right) =
      match side with
      | .left => stepAux next (s.1, left.headD 0) (rails left.tail right)
      | .right => stepAux next (s.1, right.headD 0) (rails left right.tail) := by
  cases side
  · cases left with
    | nil =>
      change stepAux next (s.1, 0)
        (Function.update (Function.update (rails [] right) Side.left (sideBits []))
          Side.left (sideBits [])) = _
      rw [update_left, update_left]
      rfl
    | cons w tail =>
      change stepAux next (setHigh (setLow s (some (w.val.testBit 0))) (some (w.val.testBit 1)))
        (Function.update (Function.update (rails (w :: tail) right) Side.left
          (w.val.testBit 1 :: sideBits tail)) Side.left (sideBits tail)) = _
      rw [word_roundtrip, Function.update_idem, update_left]
      rfl
  · cases right with
    | nil =>
      change stepAux next (s.1, 0)
        (Function.update (Function.update (rails left []) Side.right (sideBits []))
          Side.right (sideBits [])) = _
      rw [update_right, update_right]
      rfl
    | cons w tail =>
      change stepAux next (setHigh (setLow s (some (w.val.testBit 0))) (some (w.val.testBit 1)))
        (Function.update (Function.update (rails left (w :: tail)) Side.right
          (w.val.testBit 1 :: sideBits tail)) Side.right (sideBits tail)) = _
      rw [word_roundtrip, Function.update_idem, update_right]
      rfl

private theorem push_eq (side : Side) (left right : List (Fin 4)) (s : Store)
    (read : Store → Fin 4) (next : Stmt) :
    stepAux (pushWord side read next) s (rails left right) =
      match side with
      | .left => stepAux next s (rails (read s :: left) right)
      | .right => stepAux next s (rails left (read s :: right)) := by
  cases side
  · change stepAux next s (Function.update (Function.update (rails left right) Side.left
        ((read s).val.testBit 1 :: sideBits left)) Side.left (sideBits (read s :: left))) = _
    rw [Function.update_idem, update_left]
  · change stepAux next s (Function.update (Function.update (rails left right) Side.right
        ((read s).val.testBit 1 :: sideBits right)) Side.right (sideBits (read s :: right))) = _
    rw [Function.update_idem, update_right]

/-- One actual finite stack statement updates both complete encoded tape sides. -/
private theorem move_eq (left right : List (Fin 4)) (written : Fin 4) (d : Direction) :
    (stepAux (move d) (written, 0) (rails left right)).stk =
      match d with
      | .stay => rails left (written :: right.tail)
      | .left => rails left.tail (left.headD 0 :: written :: right.tail)
      | .right => rails (written :: left) right.tail := by
  cases d <;> simp [move, pop_eq, push_eq, finish]

private def cell (w : Word) : Fin 4 := ⟨w.val % 4, Nat.mod_lt _ (by decide)⟩

/-- Correctly reconstruct every cell of an admissible source tape from its
two-digit representation. Faulting state/symbol inputs are decided by the
dispatch layer before the tape kernel is entered. -/
def tapeRails (t : Tape) : ∀ s, List (Alphabet s) :=
  rails (t.left.map cell) (t.right.map cell)

theorem source_move (t : Tape) (written : Fin 4) (d : Direction) :
    (stepAux (move d) (written, 0) (tapeRails t)).stk =
      tapeRails (t.update written d) := by
  unfold tapeRails
  rw [move_eq]
  rcases t with ⟨left, right⟩
  cases d <;> cases left <;> cases right <;> simp [Tape.update, cell, Nat.mod_eq_of_lt written.isLt]

private theorem sideBits_inj : Function.Injective sideBits := by
  intro a b equal
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons w tail =>
      simp only [sideBits, List.flatMap_nil, List.flatMap_cons, bits, List.cons_append,
        List.nil_append] at equal
      cases equal
  | cons w tail ih =>
    cases b with
    | nil =>
      simp only [sideBits, List.flatMap_nil, List.flatMap_cons, bits, List.cons_append,
        List.nil_append, List.cons_ne_nil] at equal
    | cons v rest =>
      rw [side_cons, side_cons] at equal
      have first := List.cons.inj equal
      have second := List.cons.inj first.2
      have same : w = v := by
        have letters : ∀ x y : Fin 4,
          x.val.testBit 0 = y.val.testBit 0 → x.val.testBit 1 = y.val.testBit 1 → x = y := by decide
        exact letters w v first.1 second.1
      rw [same, ih second.2]

private theorem cell_inverse (w : Word) (legal : w.val < 4) :
    Fin.castLE (by decide : 4 ≤ 4096) (cell w) = w :=
  Fin.ext (Nat.mod_eq_of_lt legal)

private theorem legal_map_inj (a b : List Word)
    (ha : ∀ w ∈ a, w.val < 4) (hb : ∀ w ∈ b, w.val < 4)
    (same : a.map cell = b.map cell) : a = b := by
  have recover (xs : List Word) (legal : ∀ w ∈ xs, w.val < 4) :
      (xs.map cell).map (Fin.castLE (by decide : 4 ≤ 4096)) = xs := by
    induction xs with
    | nil => rfl
    | cons w xs ih =>
      simp only [List.map_cons, cell_inverse w (legal _ (by simp)),
        ih (fun u hu => legal u (List.mem_cons_of_mem _ hu))]
  rw [← recover a ha, ← recover b hb, same]

/-- On legal four-symbol tapes the two-bit encoding uniquely recovers both
sides including the exact number of explicitly stored blank words. -/
theorem tapeRails_inj (a b : Tape) (ha : a.Valid) (hb : b.Valid)
    (same : tapeRails a = tapeRails b) : a = b := by
  rcases a with ⟨al, ar⟩
  rcases b with ⟨bl, br⟩
  have left : al.map cell = bl.map cell := sideBits_inj (congrFun same .left)
  have right : ar.map cell = br.map cell := sideBits_inj (congrFun same .right)
  rw [legal_map_inj al bl ha.1 hb.1 left, legal_map_inj ar br ha.2 hb.2 right]


end D5.S0.Computability.WordNetwork.WordROMTapeKernel
