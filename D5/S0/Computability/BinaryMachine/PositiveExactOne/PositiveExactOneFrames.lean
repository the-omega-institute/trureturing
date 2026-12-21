/- GID: D5/S0/Computability/BinaryMachine/PositiveExactOne/PositiveExactOneFrames
   generality: G
   mirror-B: none(waiver:covered-by-foucaud-rational-threshold-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Positive Exact One Frames for the binary uni-domination reduction. -/

import D5.S0.Computability.BinaryMachine.PositiveExactOne.PositiveExactOneClauseMachine

set_option autoImplicit false

namespace Foucaud45946.PositiveExactOne.Stack

open Complexity
open Complexity.StackMachine (set branch)

def Preserves (p : Code) (j : Reg) : Prop :=
  ∀ r : Registers, (p.eval r).registers j = r j

theorem preserves_seq {p q : Code} {j : Reg} (hp : Preserves p j) (hq : Preserves q j) :
    Preserves (p >>> q) j := by
  intro r
  cases h : (p.eval r).success with
  | false => simpa [seqResult, h] using hp r
  | true => simpa [seqResult, h] using (hq (p.eval r).registers).trans (hp r)

theorem preserves_peek {src j : Reg} {e z o : Code}
    (he : Preserves e j) (hz : Preserves z j) (ho : Preserves o j) :
    Preserves (Routine.peek src e z o) j := by
  intro r
  cases h : r src with
  | nil => simpa [Routine.peek, branch, h] using he r
  | cons b tl =>
    cases b with
    | false => simpa [Routine.peek, branch, h] using hz r
    | true => simpa [Routine.peek, branch, h] using ho r

theorem preserves_stop (b : Bool) (j : Reg) : Preserves (Routine.stop 10 b) j :=
  fun _ => rfl

theorem preserves_drop {src j : Reg} (h : j ≠ src) : Preserves (Routine.drop src) j :=
  fun r => StackMachine.set_other r h (r src).tail

theorem preserves_clear {src j : Reg} (h : j ≠ src) : Preserves (Routine.clear src) j :=
  fun r => StackMachine.set_other r h []

theorem preserves_prepend {src j : Reg} (w : Word) (h : j ≠ src) :
    Preserves (Routine.prepend src w) j :=
  fun r => StackMachine.set_other r h (w ++ r src)

theorem preserves_increment {dst j : Reg} (n : Nat) (h : j ≠ dst) :
    Preserves (increment dst n) j := preserves_prepend _ h

theorem preserves_unary {src dst j : Reg} (hd : src ≠ dst) (hs : j ≠ src) (ht : j ≠ dst) :
    Preserves (Routine.unary src dst hd) j :=
  fun r => StackParse.readUnaryResult_frame src dst j hs ht r

theorem preserves_addLength {src dst tmp j : Reg}
    (hsd : src ≠ dst) (hst : src ≠ tmp) (hdt : dst ≠ tmp)
    (hd : j ≠ dst) (ht : j ≠ tmp) :
    Preserves (Routine.addLength src dst tmp hsd hst hdt) j :=
  fun r => by simp [Routine.addLength, hd, ht]

theorem preserves_emitNumber (x : Number) {j : Reg} (hw : j ≠ work)
    (hs : j ≠ scratch) : Preserves (emitNumber x) j := by
  cases x with
  | constant k => exact preserves_prepend _ hw
  | counter k => exact preserves_seq (preserves_addLength _ _ _ hw hs) (preserves_prepend _ hw)
  | index i => exact preserves_seq (preserves_addLength _ _ _ hw hs) (preserves_prepend _ hw)

theorem preserves_emitFields (xs : List Number) {j : Reg} (hw : j ≠ work)
    (hs : j ≠ scratch) : Preserves (emitFields xs) j := by
  induction xs with
  | nil => exact preserves_stop _ _
  | cons x xs ih => exact preserves_seq (preserves_emitNumber x hw hs) ih

theorem preserves_emitRep {j : Reg} (hw : j ≠ work) (hs : j ≠ scratch)
    (hf : j ≠ fresh) (hc : j ≠ count) : Preserves emitRep j :=
  preserves_seq (preserves_emitFields _ hw hs)
    (preserves_seq (preserves_increment _ hf) (preserves_increment _ hc))

theorem preserves_emitBlock (x y z : Fin 3) {j : Reg} (hw : j ≠ work) (hs : j ≠ scratch)
    (hf : j ≠ fresh) (hc : j ≠ count) : Preserves (emitBlock x y z) j :=
  preserves_seq (preserves_emitFields _ hw hs)
    (preserves_seq (preserves_increment _ hf) (preserves_increment _ hc))

theorem preserves_readSigned (i : Fin 3) (b : Bool) {j : Reg}
    (hi : j ≠ input) (hr : j ≠ raw) (hl : j ≠ literal i) (hs : j ≠ scratch) :
    Preserves (readSigned i b) j :=
  preserves_seq (preserves_drop hi) (preserves_seq (preserves_unary _ hi hr)
    (preserves_seq (preserves_clear hl) (preserves_seq (preserves_addLength _ _ _ hl hs)
      (preserves_seq (preserves_addLength _ _ _ hl hs) (preserves_increment _ hl)))))

theorem preserves_readSlots (slots : List (Fin 3)) {j : Reg}
    (hi : j ≠ input) (hr : j ≠ raw) (hl : ∀ i : Fin 3, j ≠ literal i) (hs : j ≠ scratch) :
    Preserves (readSlots slots) j := by
  induction slots with
  | nil => exact preserves_stop _ _
  | cons i slots ih =>
    exact preserves_seq
      (preserves_peek (preserves_stop _ _) (preserves_readSigned i false hi hr (hl i) hs)
        (preserves_readSigned i true hi hr (hl i) hs)) ih

theorem preserves_dispatch {src j : Reg} (h : j ≠ src) (table : List Code)
    (hall : ∀ p ∈ table, Preserves p j) : Preserves (dispatch src table) j := by
  induction table with
  | nil => exact preserves_stop _ _
  | cons p table ih =>
    exact preserves_peek (preserves_stop _ _)
      (preserves_seq (preserves_drop h) (hall p (by simp)))
      (preserves_seq (preserves_drop h) (ih (fun a ha => hall a (by simp [ha]))))

theorem readClause_preserves_outer : Preserves readClause outer := by
  refine preserves_dispatch (by decide) clauseTable ?_
  intro p hp
  simp only [clauseTable, List.mem_cons, List.not_mem_nil, or_false] at hp
  have h (w : Width) : Preserves (clauseOfWidth w) outer :=
    preserves_seq (preserves_readSlots _ (by decide) (by decide) (fun i => Ne.symm (louter i)) (by decide))
      (preserves_emitBlock _ _ _ (by decide) (by decide) (by decide) (by decide))
  rcases hp with rfl | rfl | rfl | rfl
  · exact preserves_stop _ _
  · exact h .one
  · exact h .two
  · exact h .three

end Foucaud45946.PositiveExactOne.Stack
