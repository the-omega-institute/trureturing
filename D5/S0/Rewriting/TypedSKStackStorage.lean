/- GID: D5/S0/Rewriting/TypedSKStackStorage
   generality: I
   mirror-B: D5/B/S0/Rewriting/TypedSKStackStorage
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The storage operations split and select complete types, maintain the context, and write a canonical result. -/

import D5.S0.Computability.BinaryMachine.StackWords
import D5.S0.Rewriting.TypedSKStackFrames
import D5.S0.Rewriting.TypedSKCodec

set_option autoImplicit false

namespace D5.S0.Rewriting.TypedSKCheckMachine

theorem unary_atom_packet (name : Nat) (tail : List Bool) :
    TypedSKCodec.putToken (.atom name) tail =
      false :: false :: false :: (List.replicate name true ++ false :: tail) := by
  induction name with
  | zero => rfl
  | succ n ih =>
    have payload := congrArg (fun xs : List Bool => xs.drop 3) ih
    rw [List.replicate_succ, List.cons_append]
    exact congrArg (fun xs : List Bool => false :: false :: false :: true :: xs) payload

/-- The variable tag precedes the same unary payload as an atomic type. -/
theorem unary_variable_packet (name : Nat) (tail : List Bool) :
    TypedSKCodec.putToken (.var name) tail =
      false :: true :: false :: (List.replicate name true ++ false :: tail) := by
  have payload := congrArg (fun xs : List Bool => xs.drop 3) (unary_atom_packet name tail)
  exact congrArg (fun xs : List Bool => false :: true :: false :: xs) payload

end D5.S0.Rewriting.TypedSKCheckMachine

namespace D5.S0.Rewriting.TypedSKStackCompile

open Complexity
open D5.S0.Rewriting.TypedSKCheckMachine (unary_atom_packet unary_variable_packet)

def prefixCost : TypedSK.Ty → Nat
  | .atom n => 2 * n + 5
  | .arr a b => prefixCost a + prefixCost b + 5

private def typeSegmentFor (delimited : Bool) : StackProgram.Program 2 (Fin 12) where
  start := 11
  code q :=
    let instructions : Vector (StackProgram.Op 2 (Fin 12)) 12 := #v[
      .pop 2 8 (if delimited then 8 else 9) 1, .pop 0 9 2 5, .push 1 false 3, .pop 0 9 4 7,
      .push 1 false 0, .push 1 true 6, .push 2 true 10, .push 1 true 3,
      .halt true, .halt false, .push 2 true 0, .push 2 true 0]
    instructions[q]

/-- Move a single type out of a concatenation of internal prefix words.
Register 2 counts the subtrees still to be traversed. Moving an arrow
consumes one marker and adds two. The selected word is written in reverse
bit order on register 1, ready for a transfer back to forward order. -/
def typeSegmentProgram : StackProgram.Program 2 (Fin 12) := typeSegmentFor false

/-- In the shared packet reader the counter has a delimiter below its
markers, immediately above the caller's saved return codes. -/
def delimitedTypeSegment : StackProgram.Program 2 (Fin 12) := typeSegmentFor true

def segmentSlots (src dst pending : List Bool) : StackMachine.Registers 2 :=
  fun slot => if slot = 0 then src else if slot = 1 then dst else pending

private theorem segment_read_src (src dst pending : List Bool) :
    segmentSlots src dst pending 0 = src := rfl

private theorem segment_read_dst (src dst pending : List Bool) :
    segmentSlots src dst pending 1 = dst := rfl

private theorem segment_read_pending (src dst pending : List Bool) :
    segmentSlots src dst pending 2 = pending := rfl

private theorem segment_set_src (src dst pending bits : List Bool) :
    StackMachine.set (segmentSlots src dst pending) 0 bits = segmentSlots bits dst pending := by
  funext slot
  by_cases h : slot = 0 <;> simp [segmentSlots, StackMachine.set, h]

private theorem segment_set_dst (src dst pending bits : List Bool) :
    StackMachine.set (segmentSlots src dst pending) 1 bits = segmentSlots src bits pending := by
  funext slot
  by_cases h : slot = 1 <;> simp [segmentSlots, StackMachine.set, h]

private theorem segment_set_pending (src dst pending bits : List Bool) :
    StackMachine.set (segmentSlots src dst pending) 2 bits = segmentSlots src dst bits := by
  funext slot
  fin_cases slot <;> rfl

namespace SegmentSlots

attribute [scoped simp] segment_read_src segment_read_dst segment_read_pending
  segment_set_src segment_set_dst segment_set_pending

end SegmentSlots

open scoped SegmentSlots

private theorem segment_atom_name (delimited : Bool) (n fuel : Nat) (rest saved pending : List Bool) :
    StackProgram.run (typeSegmentFor delimited) (fuel + (2 * n + 2)) 3
        (segmentSlots (List.replicate n true ++ false :: rest) saved pending) =
      StackProgram.run (typeSegmentFor delimited) fuel 0
        (segmentSlots rest (false :: (List.replicate n true ++ saved)) pending) := by
  induction n generalizing saved with
  | zero =>
    simp [StackProgram.run, StackProgram.step, typeSegmentFor, StackMachine.branch]
  | succ n ih =>
    have time : fuel + (2 * (n + 1) + 2) = (fuel + (2 * n + 2)) + 2 := by omega
    rw [time]
    have take : List.replicate (n + 1) true ++ false :: rest =
        true :: (List.replicate n true ++ false :: rest) := rfl
    have two :
        StackProgram.run (typeSegmentFor delimited) ((fuel + (2 * n + 2)) + 2) 3
            (segmentSlots (true :: (List.replicate n true ++ false :: rest)) saved pending) =
          StackProgram.run (typeSegmentFor delimited) (fuel + (2 * n + 2)) 3
            (segmentSlots (List.replicate n true ++ false :: rest) (true :: saved) pending) := by
      simp [StackProgram.run, StackProgram.step, typeSegmentFor, StackMachine.branch]
    have put : List.replicate (n + 1) true ++ saved =
        List.replicate n true ++ true :: saved := by
      rw [List.replicate_succ', List.append_assoc] <;> rfl
    rw [take, two, ih, put]

private theorem segment_prefix (delimited : Bool) (a : TypedSK.Ty) (fuel : Nat)
    (rest saved pending : List Bool) :
    StackProgram.run (typeSegmentFor delimited) (fuel + prefixCost a) 0
        (segmentSlots (typePrefix a ++ rest) saved (true :: pending)) =
      StackProgram.run (typeSegmentFor delimited) fuel 0
        (segmentSlots rest ((typePrefix a).reverse ++ saved) pending) := by
  induction a generalizing fuel rest saved pending with
  | atom n =>
    have time : fuel + prefixCost (.atom n) = (fuel + (2 * n + 2)) + 3 := by
      simp only [prefixCost]
      omega
    rw [time]
    have three :
        StackProgram.run (typeSegmentFor delimited) ((fuel + (2 * n + 2)) + 3) 0
            (segmentSlots (typePrefix (.atom n) ++ rest) saved (true :: pending)) =
          StackProgram.run (typeSegmentFor delimited) (fuel + (2 * n + 2)) 3
            (segmentSlots (List.replicate n true ++ false :: rest) (false :: saved) pending) := by
      simp [typePrefix, List.append_assoc, StackProgram.run, StackProgram.step,
        typeSegmentFor, StackMachine.branch]
    rw [three, segment_atom_name]
    simp [typePrefix, List.reverse_append, List.reverse_cons, List.append_assoc]
  | arr a b ha hb =>
    have time : fuel + prefixCost (.arr a b) = (fuel + prefixCost b + prefixCost a) + 5 := by
      simp only [prefixCost]
      omega
    rw [time]
    have five :
        StackProgram.run (typeSegmentFor delimited) ((fuel + prefixCost b + prefixCost a) + 5) 0
            (segmentSlots (typePrefix (.arr a b) ++ rest) saved (true :: pending)) =
          StackProgram.run (typeSegmentFor delimited) (fuel + prefixCost b + prefixCost a) 0
            (segmentSlots (typePrefix a ++ (typePrefix b ++ rest))
              (true :: saved) (true :: true :: pending)) := by
      simp [typePrefix, List.append_assoc, StackProgram.run, StackProgram.step,
        typeSegmentFor, StackMachine.branch]
    rw [five, ha, hb]
    simp [typePrefix, List.reverse_append, List.reverse_cons, List.append_assoc]

/-- The splitter consumes the complete first type, keeps every suffix bit,
and clears the temporary counter. An application can split its function
type at the domain boundary without re-parsing its argument. -/
theorem typeSegment_run (ty : TypedSK.Ty) (rest saved : List Bool) :
    StackProgram.run typeSegmentProgram ((2 + prefixCost ty) + 1) typeSegmentProgram.start
        (segmentSlots (typePrefix ty ++ rest) saved []) =
      some (true, segmentSlots rest ((typePrefix ty).reverse ++ saved) []) := by
  have start :
      StackProgram.run typeSegmentProgram ((2 + prefixCost ty) + 1) typeSegmentProgram.start
          (segmentSlots (typePrefix ty ++ rest) saved []) =
        StackProgram.run typeSegmentProgram (2 + prefixCost ty) 0
          (segmentSlots (typePrefix ty ++ rest) saved [true]) := by
    simp [StackProgram.run, StackProgram.step, typeSegmentProgram, typeSegmentFor]
  rw [start]
  change StackProgram.run (typeSegmentFor false) (2 + prefixCost ty) 0 _ = _
  rw [segment_prefix]
  simp [StackProgram.run, StackProgram.step, typeSegmentFor, StackMachine.branch]

/-- The delimited splitter retains all of the caller's return code bits
below the counter and preserves the complete type and suffix. -/
theorem delimitedTypeSegment_run (ty : TypedSK.Ty) (rest saved pending : List Bool) :
    StackProgram.run delimitedTypeSegment (2 + prefixCost ty + 1) delimitedTypeSegment.start
      (segmentSlots (typePrefix ty ++ rest) saved (false :: pending)) =
      some (true, segmentSlots rest ((typePrefix ty).reverse ++ saved) pending) := by
  have start :
      StackProgram.run delimitedTypeSegment (2 + prefixCost ty + 1) delimitedTypeSegment.start
          (segmentSlots (typePrefix ty ++ rest) saved (false :: pending)) =
        StackProgram.run (typeSegmentFor true) (2 + prefixCost ty) 0
          (segmentSlots (typePrefix ty ++ rest) saved (true :: false :: pending)) := by
    simp [StackProgram.run, StackProgram.step, delimitedTypeSegment, typeSegmentFor]
  rw [start, segment_prefix]
  simp [StackProgram.run, StackProgram.step, typeSegmentFor, StackMachine.branch]

private def indexSelect (delimited : Bool) : StackProgram.Program 3 (Fin 15) where
  start := 0
  code q :=
    let code : Vector (StackProgram.Op 3 (Fin 15)) 15 := #v[
      .pop 1 7 (if delimited then 7 else 14) 1,
      .pop 0 14 2 6, .push 2 false 3, .pop 0 14 4 5,
      .push 2 false 1, .push 2 true 1, .push 2 true 0,
      .pop 0 14 8 12, .push 3 false 9, .pop 0 14 10 11,
      .push 3 false 7, .push 3 true 7, .push 3 true 13,
      .halt true, .halt false]
    code[q]

/-- Select an internal frame by unary index. The input and the index are
in registers 0 and 1. Skipped frames go to register 2 and the selected
frame goes to register 3. Both destinations receive bits in reverse. -/
def frameIndexProgram : StackProgram.Program 3 (Fin 15) := indexSelect false

def indexSlots (input index saved selected : List Bool) : StackMachine.Registers 3 :=
  fun r => if r = 0 then input else if r = 1 then index else if r = 2 then saved else selected

private theorem index_read_input (input index saved selected : List Bool) :
    indexSlots input index saved selected 0 = input := rfl

private theorem index_read_index (input index saved selected : List Bool) :
    indexSlots input index saved selected 1 = index := rfl

private theorem index_read_saved (input index saved selected : List Bool) :
    indexSlots input index saved selected 2 = saved := rfl

private theorem index_read_selected (input index saved selected : List Bool) :
    indexSlots input index saved selected 3 = selected := rfl

private theorem index_set_input (input index saved selected value : List Bool) :
    StackMachine.set (indexSlots input index saved selected) 0 value =
      indexSlots value index saved selected := by
  funext r
  fin_cases r <;> rfl

private theorem index_set_index (input index saved selected value : List Bool) :
    StackMachine.set (indexSlots input index saved selected) 1 value =
      indexSlots input value saved selected := by
  funext r
  fin_cases r <;> rfl

private theorem index_set_saved (input index saved selected value : List Bool) :
    StackMachine.set (indexSlots input index saved selected) 2 value =
      indexSlots input index value selected := by
  funext r
  fin_cases r <;> rfl

private theorem index_set_selected (input index saved selected value : List Bool) :
    StackMachine.set (indexSlots input index saved selected) 3 value =
      indexSlots input index saved value := by
  funext r
  fin_cases r <;> rfl

attribute [local simp] index_read_input index_read_index index_read_saved index_read_selected
  index_set_input index_set_index index_set_saved index_set_selected

private theorem index_move_bit (picked bit : Bool) (fuel : Nat) (delimited : Bool)
    (input index saved selected : List Bool) :
    StackProgram.run (indexSelect delimited) (fuel + 4) (if picked then 7 else 1)
      (indexSlots (false :: bit :: input) index saved selected) =
    StackProgram.run (indexSelect delimited) fuel (if picked then 7 else 1)
      (indexSlots input index (if picked then saved else bit :: false :: saved)
        (if picked then bit :: false :: selected else selected)) := by
  cases picked <;> cases bit <;>
    simp [indexSelect, StackProgram.run, StackProgram.step, StackMachine.branch]

private theorem index_move_frame (picked : Bool) (payload : List Bool) (fuel : Nat)
    (delimited : Bool)
    (input index saved selected : List Bool) :
    StackProgram.run (indexSelect delimited) (fuel + (4 * payload.length + 2))
        (if picked then 7 else 1) (indexSlots (frameBits payload ++ input) index saved selected) =
      StackProgram.run (indexSelect delimited) fuel (if picked then 13 else 0)
        (indexSlots input index
          (if picked then saved else (frameBits payload).reverse ++ saved)
          (if picked then (frameBits payload).reverse ++ selected else selected)) := by
  induction payload generalizing saved selected with
  | nil =>
    cases picked <;>
      simp [indexSelect, StackProgram.run, StackProgram.step, StackMachine.branch, frameBits]
  | cons bit rest ih =>
    have time : fuel + (4 * (bit :: rest).length + 2) = (fuel + (4 * rest.length + 2)) + 4 := by
      simp only [List.length_cons]
      omega
    simp only [time, frameBits, List.cons_append, index_move_bit]
    cases picked
    · simpa [List.reverse_cons, List.append_assoc] using ih (bit :: false :: saved) selected
    · simpa [List.reverse_cons, List.append_assoc] using ih saved (bit :: false :: selected)

private theorem index_skip_frame (payload : List Bool) (fuel : Nat) (delimited : Bool)
    (input index saved selected : List Bool) :
    StackProgram.run (indexSelect delimited) (fuel + (4 * payload.length + 2)) 1
      (indexSlots (frameBits payload ++ input) index saved selected) =
    StackProgram.run (indexSelect delimited) fuel 0
      (indexSlots input index ((frameBits payload).reverse ++ saved) selected) :=
  index_move_frame false payload fuel delimited input index saved selected

private theorem index_pick_frame (payload : List Bool) (fuel : Nat) (delimited : Bool)
    (input index saved selected : List Bool) :
    StackProgram.run (indexSelect delimited) (fuel + (4 * payload.length + 2)) 7
      (indexSlots (frameBits payload ++ input) index saved selected) =
    StackProgram.run (indexSelect delimited) fuel 13
      (indexSlots input index saved ((frameBits payload).reverse ++ selected)) :=
  index_move_frame true payload fuel delimited input index saved selected

def skippedFrameCost : List (List Bool) → Nat
  | [] => 0
  | frame :: frames => skippedFrameCost frames + (4 * frame.length + 3)

/-- The selector consumes one encoded frame for every unary index bit and
puts those frames in a reversible order on the saved stack. The first
frame at index zero is left in the input for the next instruction. -/
private theorem index_skip (frames : List (List Bool)) (fuel : Nat)
    (input saved selected : List Bool) (delimited : Bool) (afterIndex : List Bool) :
    StackProgram.run (indexSelect delimited) (fuel + skippedFrameCost frames) 0
        (indexSlots (frames.flatMap frameBits ++ input) (List.replicate frames.length true ++ afterIndex)
          saved selected) =
      StackProgram.run (indexSelect delimited) fuel 0
        (indexSlots input afterIndex ((frames.flatMap frameBits).reverse ++ saved) selected) := by
  induction frames generalizing saved with
  | nil => rfl
  | cons frame frames ih =>
    have time : fuel + skippedFrameCost (frame :: frames) =
        ((fuel + skippedFrameCost frames) + (4 * frame.length + 2)) + 1 := by
      simp only [skippedFrameCost]
      omega
    rw [time]
    have pop :
        StackProgram.run (indexSelect delimited) (((fuel + skippedFrameCost frames) +
            (4 * frame.length + 2)) + 1) 0
          (indexSlots ((frame :: frames).flatMap frameBits ++ input)
            (List.replicate (frame :: frames).length true ++ afterIndex) saved selected) =
          StackProgram.run (indexSelect delimited) ((fuel + skippedFrameCost frames) +
            (4 * frame.length + 2)) 1
            (indexSlots (frameBits frame ++ (frames.flatMap frameBits ++ input))
              (List.replicate frames.length true ++ afterIndex) saved selected) := by
      simp [indexSelect, StackProgram.run, StackProgram.step, StackMachine.branch,
        List.replicate_succ, List.append_assoc]
    rw [pop]
    rw [index_skip_frame frame (fuel + skippedFrameCost frames) delimited]
    simpa [List.reverse_append, List.append_assoc] using
      ih ((frameBits frame).reverse ++ saved)

/-- The exact indexed selection on complete internal frames, with
the frame after the skipped prefix read from the input stack. -/
theorem frameIndex_hit (earlier : List (List Bool)) (payload rest saved output : List Bool) :
    StackProgram.run frameIndexProgram (4 * payload.length + 4 + skippedFrameCost earlier)
        frameIndexProgram.start
        (indexSlots (earlier.flatMap frameBits ++ (frameBits payload ++ rest))
          (List.replicate earlier.length true) saved output) =
      some (true, indexSlots rest [] ((earlier.flatMap frameBits).reverse ++ saved)
        ((frameBits payload).reverse ++ output)) := by
  rw [← List.append_nil (List.replicate earlier.length true)]
  change StackProgram.run (indexSelect false) (4 * payload.length + 4 + skippedFrameCost earlier) 0
    (indexSlots _ _ _ _) = _
  rw [index_skip]
  have time : 4 * payload.length + 4 = (1 + (4 * payload.length + 2)) + 1 := by omega
  rw [time]
  have pop :
      StackProgram.run (indexSelect false) ((1 + (4 * payload.length + 2)) + 1) 0
        (indexSlots (frameBits payload ++ rest) [] ((earlier.flatMap frameBits).reverse ++ saved) output) =
        StackProgram.run (indexSelect false) (1 + (4 * payload.length + 2)) 7
          (indexSlots (frameBits payload ++ rest) [] ((earlier.flatMap frameBits).reverse ++ saved)
            output) := by
    simp [indexSelect, StackProgram.run, StackProgram.step, StackMachine.branch]
  rw [pop, index_pick_frame payload 1 false] <;> rfl

/-- The selector rejects an index at or beyond the end of the context.
The bound counts the complete skipped frames and the final failed read. -/
theorem frameIndex_miss (frames : List (List Bool)) (extra : Nat) (saved output : List Bool) :
    ∃ registers, StackProgram.run frameIndexProgram (3 + skippedFrameCost frames)
      frameIndexProgram.start (indexSlots (frames.flatMap frameBits)
        (List.replicate (frames.length + extra) true) saved output) = some (false, registers) := by
  change ∃ registers, StackProgram.run (indexSelect false) (3 + skippedFrameCost frames) 0
    (indexSlots (frames.flatMap frameBits) (List.replicate (frames.length + extra) true) saved output) =
      some (false, registers)
  rw [List.replicate_add, ← List.append_nil (frames.flatMap frameBits), index_skip]
  cases extra <;>
    simp [indexSelect, StackProgram.run, StackProgram.step, StackMachine.branch, List.replicate_succ]

private theorem frameIndex_delimited_hit (earlier : List (List Bool))
    (payload rest suffix : List Bool) :
    StackProgram.run (indexSelect true) (4 * payload.length + 4 + skippedFrameCost earlier) 0
      (indexSlots (earlier.flatMap frameBits ++ (frameBits payload ++ rest))
        (List.replicate earlier.length true ++ false :: suffix) [] []) =
    some (true, indexSlots rest suffix (earlier.flatMap frameBits).reverse
      (frameBits payload).reverse) := by
  rw [index_skip]
  have time : 4 * payload.length + 4 = (1 + (4 * payload.length + 2)) + 1 := by omega
  rw [time]
  have pop :
      StackProgram.run (indexSelect true) ((1 + (4 * payload.length + 2)) + 1) 0
        (indexSlots (frameBits payload ++ rest) (false :: suffix)
          ((earlier.flatMap frameBits).reverse ++ []) []) =
      StackProgram.run (indexSelect true) (1 + (4 * payload.length + 2)) 7
        (indexSlots (frameBits payload ++ rest) suffix ((earlier.flatMap frameBits).reverse ++ []) []) := by
    simp [indexSelect, StackProgram.run, StackProgram.step, StackMachine.branch]
  rw [pop, index_pick_frame payload 1 true]
  simp [indexSelect, StackProgram.run, StackProgram.step]

private theorem frameIndex_delimited_miss (frames : List (List Bool))
    (extra : Nat) (suffix : List Bool) :
    ∃ registers, StackProgram.run (indexSelect true) (3 + skippedFrameCost frames) 0
      (indexSlots (frames.flatMap frameBits)
        (List.replicate (frames.length + extra) true ++ false :: suffix) [] []) =
      some (false, registers) := by
  have name : List.replicate (frames.length + extra) true ++ false :: suffix =
      List.replicate frames.length true ++ (List.replicate extra true ++ false :: suffix) := by
    rw [List.replicate_add, List.append_assoc]
  rw [name, ← List.append_nil (frames.flatMap frameBits), index_skip]
  cases extra <;> simp [indexSelect, StackProgram.run, StackProgram.step, StackMachine.branch,
    List.replicate_succ]

section TypeResult

open TypedSKCodec (Token encodeResult putToken putTokens tyTokens)

private def emitPostfix : StackProgram.Program 2 (Fin 16) where
  start := 0
  code q :=
    let instructions : Vector (StackProgram.Op 2 (Fin 16)) 16 := #v[
      .pop 0 14 1 8,
      .push 1 false 2, .push 1 false 3, .push 1 false 4,
      .pop 0 14 6 5, .push 1 true 4, .push 1 false 7,
      .pop 2 13 9 10, .push 2 false 0, .push 2 true 0,
      .push 1 false 11, .push 1 false 12, .push 1 true 7,
      .peek 0 15 14 14, .halt false, .halt true]
    instructions[q]

/-- Bound the postfix emitter by the type constructors and their unary payloads. -/
def emitTime : TypedSK.Ty → Nat
  | .atom n => 2 * n + 6
  | .arr a b => emitTime a + emitTime b + 8

theorem putTokens_eq_foldr (tokens : List Token) :
    putTokens tokens = tokens.foldr putToken [] := by
  induction tokens with
  | nil => rfl
  | cons token tokens ih => simp only [putTokens, List.foldr, ih]

private theorem packet_append (token : Token) (tail : List Bool) :
    putToken token tail = putToken token [] ++ tail := by
  cases token with
  | atom n => simp only [unary_atom_packet, List.nil_append, List.cons_append, List.append_assoc]
  | var n => simp only [unary_variable_packet, List.nil_append, List.cons_append, List.append_assoc]
  | arrow | k | s | app | emptyContext | addAssumption => rfl

private theorem packets_append (left right : List Token) :
    putTokens (left ++ right) = putTokens left ++ putTokens right := by
  induction left with
  | nil => rfl
  | cons token left ih =>
    simp only [List.cons_append, putTokens, ih]
    rw [packet_append token (putTokens left ++ putTokens right),
      packet_append token (putTokens left), List.append_assoc]

private theorem emit_unary (n fuel : Nat) (rest saved pending : List Bool) :
    StackProgram.run emitPostfix (fuel + (2 * n + 2)) 4
        (segmentSlots (List.replicate n true ++ false :: rest) saved pending) =
      StackProgram.run emitPostfix fuel 7
        (segmentSlots rest (false :: (List.replicate n true ++ saved)) pending) := by
  induction n generalizing saved with
  | zero =>
    simp [emitPostfix, StackProgram.run, StackProgram.step, StackMachine.branch]
  | succ n ih =>
    have time : fuel + (2 * (n + 1) + 2) = (fuel + (2 * n + 2)) + 2 := by omega
    have input : List.replicate (n + 1) true ++ false :: rest =
        true :: (List.replicate n true ++ false :: rest) := rfl
    have take :
        StackProgram.run emitPostfix ((fuel + (2 * n + 2)) + 2) 4
          (segmentSlots (true :: (List.replicate n true ++ false :: rest)) saved pending) =
        StackProgram.run emitPostfix (fuel + (2 * n + 2)) 4
          (segmentSlots (List.replicate n true ++ false :: rest) (true :: saved) pending) := by
      simp [emitPostfix, StackProgram.run, StackProgram.step, StackMachine.branch]
    have ordered : List.replicate (n + 1) true ++ saved =
        List.replicate n true ++ true :: saved := by
      rw [List.replicate_succ', List.append_assoc] <;> rfl
    rw [time, input, take, ih, ordered]

/-- States 0 and 7 delimit the processing of a single prefix type. State 7
then reads the continuation marker that was saved when its parent opened. -/
private theorem emit_type (ty : TypedSK.Ty) (fuel : Nat) (rest saved pending : List Bool) :
    StackProgram.run emitPostfix (fuel + emitTime ty) 0
        (segmentSlots (typePrefix ty ++ rest) saved pending) =
      StackProgram.run emitPostfix fuel 7
        (segmentSlots rest ((putTokens (tyTokens ty)).reverse ++ saved) pending) := by
  induction ty generalizing fuel rest saved pending with
  | atom n =>
    have time : fuel + emitTime (.atom n) = (fuel + (2 * n + 2)) + 4 := by
      simp only [emitTime]
      omega
    rw [time]
    have start :
        StackProgram.run emitPostfix ((fuel + (2 * n + 2)) + 4) 0
          (segmentSlots (typePrefix (.atom n) ++ rest) saved pending) =
        StackProgram.run emitPostfix (fuel + (2 * n + 2)) 4
          (segmentSlots (List.replicate n true ++ false :: rest)
            (false :: false :: false :: saved) pending) := by
      simp [emitPostfix, StackProgram.run, StackProgram.step, StackMachine.branch,
        typePrefix, List.append_assoc]
    rw [start, emit_unary]
    simp [tyTokens, putTokens, unary_atom_packet, List.reverse_cons, List.reverse_append,
      List.append_assoc]
  | arr a b ha hb =>
    let outer := fuel + 4
    let right := outer + emitTime b
    let left := (right + 2) + emitTime a
    let aBits := (putTokens (tyTokens a)).reverse
    let bBits := (putTokens (tyTokens b)).reverse
    have time : fuel + emitTime (.arr a b) = left + 2 := by
      simp only [emitTime, left, right, outer]
      omega
    rw [time]
    have start :
        StackProgram.run emitPostfix (left + 2) 0
          (segmentSlots (typePrefix (.arr a b) ++ rest) saved pending) =
        StackProgram.run emitPostfix left 0
          (segmentSlots (typePrefix a ++ (typePrefix b ++ rest)) saved (false :: pending)) := by
      simp [emitPostfix, StackProgram.run, StackProgram.step, StackMachine.branch,
        typePrefix, List.append_assoc]
    have middle :
        StackProgram.run emitPostfix (right + 2) 7
          (segmentSlots (typePrefix b ++ rest) (aBits ++ saved) (false :: pending)) =
        StackProgram.run emitPostfix right 0
          (segmentSlots (typePrefix b ++ rest) (aBits ++ saved) (true :: pending)) := by
      simp [emitPostfix, StackProgram.run, StackProgram.step, StackMachine.branch]
    have finish :
        StackProgram.run emitPostfix outer 7
          (segmentSlots rest (bBits ++ (aBits ++ saved)) (true :: pending)) =
        StackProgram.run emitPostfix fuel 7
          (segmentSlots rest (true :: false :: false :: (bBits ++ (aBits ++ saved))) pending) := by
      simp [outer, emitPostfix, StackProgram.run, StackProgram.step, StackMachine.branch]
    calc
      _ = StackProgram.run emitPostfix left 0
            (segmentSlots (typePrefix a ++ (typePrefix b ++ rest)) saved (false :: pending)) := start
      _ = StackProgram.run emitPostfix (right + 2) 7
            (segmentSlots (typePrefix b ++ rest) (aBits ++ saved) (false :: pending)) :=
              ha (right + 2) (typePrefix b ++ rest) saved (false :: pending)
      _ = StackProgram.run emitPostfix right 0
            (segmentSlots (typePrefix b ++ rest) (aBits ++ saved) (true :: pending)) := middle
      _ = StackProgram.run emitPostfix outer 7
            (segmentSlots rest (bBits ++ (aBits ++ saved)) (true :: pending)) :=
              hb outer rest (aBits ++ saved) (true :: pending)
      _ = StackProgram.run emitPostfix fuel 7
            (segmentSlots rest (true :: false :: false :: (bBits ++ (aBits ++ saved))) pending) :=
              finish
      _ = _ := by
        simp [tyTokens, packets_append, putTokens, putToken, aBits, bBits,
          List.reverse_append, List.append_assoc]

private def putAccepted : StackProgram.Program 2 Bool where
  start := false
  code done := if done then .halt true else .push 0 true true

/-- Convert an internal prefix type into the canonical accepted result
frame in register zero. The other two registers are left empty. -/
def typeResultProgram : StackProgram.Program 2 (Sum (Fin 16) (Sum (Fin 4) Bool)) :=
  StackProgram.seq emitPostfix (StackProgram.seq (StackWords.transfer 1 0) putAccepted)

theorem typeResult_exec (ty : TypedSK.Ty) :
    ∃ steps, steps ≤ emitTime ty + 2 * (putTokens (tyTokens ty)).length + 7 ∧
      StackProgram.Exec typeResultProgram typeResultProgram.start
        (segmentSlots (typePrefix ty) [] []) steps
        (true, segmentSlots (encodeResult (.accepted ty)) [] []) := by
  let bits := putTokens (tyTokens ty)
  let input := segmentSlots (typePrefix ty) [] []
  let mid := segmentSlots [] bits.reverse []
  let output := segmentSlots bits [] []
  have collected : StackProgram.run emitPostfix (3 + emitTime ty) 0 input =
      some (true, mid) := by
    have run := emit_type ty 3 [] [] []
    simp only [List.append_nil] at run
    exact run.trans (by
      simp [mid, bits, emitPostfix, StackProgram.run, StackProgram.step, StackMachine.branch])
  obtain ⟨n, bound, collect⟩ := StackProgram.run_exists_exec _ _ _ _ _ collected
  have restore : StackProgram.Exec (StackWords.transfer 1 0) 0 mid
      (2 * bits.length + 2) (true, output) := by
    simpa only [mid, output, segment_read_src, segment_read_dst, segment_set_src,
      segment_set_dst, List.length_reverse, List.reverse_reverse, List.append_nil] using
      (StackWords.exec_transfer (k := 2) 1 0 (by decide) mid)
  have status : StackProgram.Exec putAccepted putAccepted.start output 2
      (true, segmentSlots (encodeResult (.accepted ty)) [] []) := by
    apply StackProgram.Exec.next (q' := true)
      (r' := segmentSlots (encodeResult (.accepted ty)) [] [])
    · simp [StackProgram.step, putAccepted, output, bits, encodeResult]
    · apply StackProgram.Exec.halt
      simp [StackProgram.step, putAccepted, encodeResult]
  have linked := StackProgram.exec_seq (StackWords.transfer 1 0) putAccepted restore status
  refine ⟨n + (2 * bits.length + 2 + 2), by dsimp [bits]; omega, ?_⟩
  exact StackProgram.exec_seq emitPostfix _ collect linked

end TypeResult

section ContextFrames

/-- Front of the context register is de Bruijn index zero. Types use the
same prefix representation consumed by application and result emission. -/
def contextBits (types : List TypedSK.Ty) : List Bool :=
  types.flatMap (fun ty => frameBits (typePrefix ty))

private def escaped : List Bool → List Bool
  | [] => []
  | bit :: rest => false :: bit :: escaped rest

private theorem escaped_append (left right : List Bool) :
    escaped (left ++ right) = escaped left ++ escaped right := by
  induction left <;> simp_all [escaped]

private theorem frame_end (bits : List Bool) : frameBits bits = escaped bits ++ [true] := by
  induction bits <;> simp_all [escaped, frameBits]

private def installFrame : StackProgram.Program 2 (Fin 7) where
  start := 0
  code state :=
    let instructions : Vector (StackProgram.Op 2 (Fin 7)) 7 := #v[
      .push 1 true 1, .pop 2 5 2 3, .push 1 false 4, .push 1 true 4,
      .push 1 false 1, .halt true, .halt false]
    instructions[state]

private theorem install_frame_bit (bit : Bool) (fuel : Nat) (saved pending : List Bool) :
    StackProgram.run installFrame (fuel + 3) 1 (segmentSlots [] saved (bit :: pending)) =
      StackProgram.run installFrame fuel 1 (segmentSlots [] (false :: bit :: saved) pending) := by
  cases bit <;> simp [installFrame, StackProgram.run, StackProgram.step, StackMachine.branch]

private theorem install_frame_payload (bits saved : List Bool) :
    StackProgram.run installFrame (3 * bits.length + 2) 1
        (segmentSlots [] saved bits.reverse) =
      some (true, segmentSlots [] (escaped bits ++ saved) []) := by
  induction bits using List.reverseRecOn generalizing saved with
  | nil => simp [installFrame, StackProgram.run, StackProgram.step, StackMachine.branch, escaped]
  | append_singleton bits bit ih =>
    have time : 3 * (bits ++ [bit]).length + 2 = (3 * bits.length + 2) + 3 := by
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    rw [time, List.reverse_append, List.reverse_singleton]
    change StackProgram.run installFrame ((3 * bits.length + 2) + 3) 1
      (segmentSlots [] saved (bit :: bits.reverse)) = _
    rw [install_frame_bit, ih]
    simp [escaped_append, escaped, List.append_assoc]

/-- Install the sole completed type of an assumption as the newest
context frame, consuming that type from the temporary stack. -/
def contextBindProgram : StackProgram.Program 2 (Sum (Fin 4) (Fin 7)) :=
  StackProgram.seq (StackWords.transfer 0 2) installFrame

theorem contextBind_exec (ty : TypedSK.Ty) (Γ : List TypedSK.Ty) :
    ∃ time, time ≤ 5 * (typePrefix ty).length + 5 ∧
      StackProgram.Exec contextBindProgram contextBindProgram.start
        (segmentSlots (typePrefix ty) (contextBits Γ) []) time
        (true, segmentSlots [] (contextBits (ty :: Γ)) []) := by
  let bits := typePrefix ty
  let old := contextBits Γ
  let input := segmentSlots bits old []
  let reversed := segmentSlots [] old bits.reverse
  have transfer : StackProgram.Exec (StackWords.transfer 0 2) 0 input
      (2 * bits.length + 2) (true, reversed) := by
    simpa only [input, reversed, segment_read_src, segment_read_pending, segment_set_src,
      segment_set_pending, List.append_nil] using
      (StackWords.exec_transfer (k := 2) 0 2 (by decide) input)
  have built : StackProgram.run installFrame (3 * bits.length + 3) 0 reversed =
      some (true, segmentSlots [] (frameBits bits ++ old) []) := by
    have start : StackProgram.step installFrame 0 reversed =
        .inr (1, segmentSlots [] (true :: old) bits.reverse) := by
      simp [StackProgram.step, installFrame, reversed]
    change StackProgram.run installFrame ((3 * bits.length + 2) + 1) 0 reversed = _
    rw [StackProgram.run, start]
    change StackProgram.run installFrame (3 * bits.length + 2) 1
      (segmentSlots [] (true :: old) bits.reverse) = _
    rw [install_frame_payload bits (true :: old), frame_end]
    simp only [List.append_assoc, List.singleton_append]
  obtain ⟨time, le, exec⟩ := StackProgram.run_exists_exec _ _ _ _ _ built
  exact ⟨2 * bits.length + 2 + time, by dsimp only [bits] at le ⊢; omega,
    StackProgram.exec_seq _ _ transfer exec⟩

/-- Restore the selected context frame and push its full payload onto the
type stack. Only the saved frame is inspected during reconstruction. -/
private def restoreFound : StackProgram.Program 3 (Fin 13) where
  start := 0
  code state :=
    let instructions : Vector (StackProgram.Op 3 (Fin 13)) 13 := #v[
      .pop 3 12 12 1, .push 0 true 2, .pop 3 11 3 4,
      .pop 3 12 5 12, .pop 3 12 6 12, .push 0 false 7, .push 0 true 8,
      .push 1 false 9, .push 1 true 9, .push 0 false 2,
      .halt false, .halt true, .halt false]
    instructions[state]

private theorem restore_frame_bit (bit : Bool) (fuel : Nat) (context stack saved pending : List Bool) :
    StackProgram.run restoreFound (fuel + 5) 2
      (indexSlots context stack saved (bit :: false :: pending)) =
    StackProgram.run restoreFound fuel 2
      (indexSlots (false :: bit :: context) (bit :: stack) saved pending) := by
  cases bit <;> simp [restoreFound, StackProgram.run, StackProgram.step, StackMachine.branch]

private theorem restore_frame_bits (bits : List Bool) (context stack saved : List Bool) :
    StackProgram.run restoreFound (5 * bits.length + 2) 2
      (indexSlots context stack saved (escaped bits).reverse) =
    some (true, indexSlots
      (escaped bits ++ context) (bits ++ stack) saved []) := by
  induction bits using List.reverseRecOn generalizing context stack with
  | nil => simp [restoreFound, StackProgram.run, StackProgram.step, StackMachine.branch, escaped]
  | append_singleton bits bit ih =>
    have time : 5 * (bits ++ [bit]).length + 2 = (5 * bits.length + 2) + 5 := by
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    have packed : (escaped (bits ++ [bit])).reverse = bit :: false :: (escaped bits).reverse := by
      rw [escaped_append, List.reverse_append]
      rfl
    rw [time, packed, restore_frame_bit, ih]
    simp [escaped_append, escaped, List.append_assoc]

private theorem restore_found (bits rest stack saved : List Bool) :
    StackProgram.run restoreFound (5 * bits.length + 4) restoreFound.start
        (indexSlots rest stack saved (frameBits bits).reverse) =
      some (true, indexSlots (frameBits bits ++ rest) (bits ++ stack) saved []) := by
  have first : (frameBits bits).reverse = true :: (escaped bits).reverse := by
    simp [frame_end, List.reverse_append]
  have start :
      StackProgram.run restoreFound ((5 * bits.length + 2) + 2) restoreFound.start
          (indexSlots rest stack saved (frameBits bits).reverse) =
        StackProgram.run restoreFound (5 * bits.length + 2) 2
          (indexSlots (true :: rest) stack saved (escaped bits).reverse) := by
    conv_lhs => rw [first]
    simp [restoreFound, StackProgram.run, StackProgram.step, StackMachine.branch]
  rw [show 5 * bits.length + 4 = (5 * bits.length + 2) + 2 by omega, start, restore_frame_bits]
  simp [frame_end, List.append_assoc]

private abbrev VariableControl := Sum (Fin 15) (Sum (Fin 13) (Fin 4))

/-- Read a unary variable index ahead of the item stack, duplicate its
type onto that stack and restore the context in its original order. -/
def contextVariableProgram : StackProgram.Program 3 VariableControl :=
  StackProgram.seq (indexSelect true)
    (StackProgram.seq restoreFound (StackWords.transfer 2 0))

private theorem contextBits_append (left right : List TypedSK.Ty) :
    contextBits (left ++ right) = contextBits left ++ contextBits right := by
  unfold contextBits
  rw [List.flatMap_append]

private theorem contextBits_frames (Γ : List TypedSK.Ty) :
    (Γ.map typePrefix).flatMap frameBits = contextBits Γ := by
  induction Γ <;> simp_all [contextBits]

private theorem context_frame_budget (Γ : List TypedSK.Ty) :
    skippedFrameCost (Γ.map typePrefix) ≤ 3 * (contextBits Γ).length := by
  have frameLength (bits : List Bool) : (frameBits bits).length = 2 * bits.length + 1 := by
    induction bits <;> simp_all [frameBits] <;> omega
  induction Γ with
  | nil => rfl
  | cons a rest ih =>
    simp only [contextBits, List.map_cons, List.flatMap_cons, List.length_append,
      skippedFrameCost, frameLength]
    unfold contextBits at ih
    omega

theorem contextVariable_hit (earlier : List TypedSK.Ty) (ty : TypedSK.Ty)
    (later : List TypedSK.Ty) (stack : List Bool) :
    let Γ := earlier ++ ty :: later
    ∃ time, time ≤ 5 * (contextBits earlier).length + 9 * (typePrefix ty).length + 10 ∧
      StackProgram.Exec contextVariableProgram contextVariableProgram.start
        (indexSlots (contextBits Γ) (List.replicate earlier.length true ++ false :: stack) [] [])
        time (true, indexSlots (contextBits Γ) (typePrefix ty ++ stack) [] []) := by
  let payload := typePrefix ty
  let seen := contextBits earlier
  let rest := contextBits later
  let frames := earlier.map typePrefix
  let marked := frameBits payload
  let middle := indexSlots rest stack seen.reverse marked.reverse
  let ready := indexSlots (marked ++ rest) (payload ++ stack) seen.reverse []
  have budget : skippedFrameCost frames ≤ 3 * seen.length := context_frame_budget earlier
  have selected : StackProgram.run (indexSelect true)
      (4 * payload.length + 4 + skippedFrameCost frames) 0
      (indexSlots (seen ++ (marked ++ rest)) (List.replicate earlier.length true ++ false :: stack)
        [] []) = some (true, middle) := by
    simpa only [frames, List.length_map, contextBits_frames, marked, middle, seen] using
      frameIndex_delimited_hit frames payload rest stack
  obtain ⟨chooseTime, chooseBound, choose⟩ := StackProgram.run_exists_exec _ _ _ _ _ selected
  have reconstructed :
      StackProgram.run restoreFound (5 * payload.length + 4) restoreFound.start middle =
        some (true, ready) := restore_found payload rest stack seen.reverse
  obtain ⟨restoreTime, restoreBound, restore⟩ :=
    StackProgram.run_exists_exec _ _ _ _ _ reconstructed
  have back : StackProgram.Exec (StackWords.transfer 2 0) 0 ready
      (2 * seen.length + 2) (true, indexSlots (seen ++ (marked ++ rest)) (payload ++ stack) [] []) := by
    simpa only [ready, index_read_input, index_read_saved, index_set_input, index_set_saved,
      List.length_reverse, List.reverse_reverse] using
      (StackWords.exec_transfer (k := 3) 2 0 (by decide) ready)
  have united := StackProgram.exec_seq _ _ choose (StackProgram.exec_seq _ _ restore back)
  refine ⟨chooseTime + (restoreTime + (2 * seen.length + 2)), by
    change _ ≤ 5 * seen.length + 9 * payload.length + 10
    omega, ?_⟩
  change StackProgram.Exec contextVariableProgram contextVariableProgram.start
    (indexSlots (contextBits (earlier ++ ty :: later))
      (List.replicate earlier.length true ++ false :: stack) [] [])
    _ (true, indexSlots (contextBits (earlier ++ ty :: later)) (payload ++ stack) [] [])
  rw [contextBits_append, show contextBits (ty :: later) = marked ++ rest from rfl]
  exact united

theorem contextVariable_miss (Γ : List TypedSK.Ty) (extra : Nat) (stack : List Bool) :
    ∃ time result, time ≤ 3 * (contextBits Γ).length + 3 ∧
      StackProgram.Exec contextVariableProgram contextVariableProgram.start
        (indexSlots (contextBits Γ) (List.replicate (Γ.length + extra) true ++ false :: stack) [] [])
        time (false, result) := by
  let frames := Γ.map typePrefix
  obtain ⟨out, selected⟩ := frameIndex_delimited_miss frames extra stack
  rw [contextBits_frames, List.length_map] at selected
  obtain ⟨time, bound, run⟩ := StackProgram.run_exists_exec _ _ _ _ _ selected
  have budget : skippedFrameCost frames ≤ 3 * (contextBits Γ).length := context_frame_budget Γ
  exact ⟨time, out, by omega, StackProgram.exec_seq_failure _ _ run⟩

end ContextFrames

end D5.S0.Rewriting.TypedSKStackCompile
