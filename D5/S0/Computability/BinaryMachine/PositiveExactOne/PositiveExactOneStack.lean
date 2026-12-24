/- GID: D5/S0/Computability/BinaryMachine/PositiveExactOne/PositiveExactOneStack
   generality: G
   mirror-B: none(waiver:covered-by-foucaud-rational-threshold-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Positive Exact One Stack for the binary uni-domination reduction. -/

import D5.S0.Computability.BinaryMachine.StackThreeSAT
import D5.S0.Computability.BinaryMachine.StackCompile
import Lean.Elab.Tactic.Omega

set_option autoImplicit false

namespace Foucaud45946.PositiveExactOne.Stack

open Complexity
open Complexity.StackMachine (Registers set branch)
open Complexity.StackProgram (Program Encoding Exec)

structure Result (k : Nat) where
  time : Nat
  success : Bool
  registers : Registers k

/-- A finite controller together with its exact register semantics and instruction count. -/
structure Routine (k : Nat) where
  Label : Type
  program : Program k Label
  encoding : Encoding Label
  eval : Registers k → Result k
  exec : ∀ r, Exec program program.start r (eval r).time ((eval r).success, (eval r).registers)

def seqResult {k : Nat} (first : Result k) (second : Registers k → Result k) : Result k :=
  if first.success then
    let last := second first.registers
    ⟨first.time + last.time, last.success, last.registers⟩
  else first

def Routine.seq {k : Nat} (p q : Routine k) : Routine k where
  Label := Sum p.Label q.Label
  program := StackProgram.seq p.program q.program
  encoding := p.encoding.sum q.encoding
  eval r := seqResult (p.eval r) q.eval
  exec r := by
    have h := p.exec r
    cases hb : (p.eval r).success with
    | false =>
      rw [hb] at h
      simpa [seqResult, hb, StackProgram.seq] using
        StackProgram.exec_seq_failure p.program q.program h
    | true =>
      rw [hb] at h
      simpa [seqResult, hb, StackProgram.seq] using
        StackProgram.exec_seq p.program q.program h (q.exec (p.eval r).registers)

infixr:55 " >>> " => Routine.seq

@[simp] theorem Routine.eval_seq {k : Nat} (p q : Routine k) (r : Registers k) :
    (p >>> q).eval r = seqResult (p.eval r) q.eval := rfl

def branchResult {k : Nat} (first : Result k) (yes no : Registers k → Result k) : Result k :=
  let last := (if first.success then yes else no) first.registers
  ⟨first.time + last.time, last.success, last.registers⟩

def Routine.choose {k : Nat} (p yes no : Routine k) : Routine k where
  Label := Sum p.Label (Sum yes.Label no.Label)
  program := StackThreeSAT.branchResult p.program yes.program no.program
  encoding := p.encoding.sum (yes.encoding.sum no.encoding)
  eval r := branchResult (p.eval r) yes.eval no.eval
  exec r := by
    have h := p.exec r
    cases hb : (p.eval r).success with
    | false =>
      rw [hb] at h
      simpa [branchResult, hb, StackThreeSAT.branchResult] using
        StackThreeSAT.exec_branchResult_false p.program yes.program no.program h
          (no.exec (p.eval r).registers)
    | true =>
      rw [hb] at h
      simpa [branchResult, hb, StackThreeSAT.branchResult] using
        StackThreeSAT.exec_branchResult_true p.program yes.program no.program h
          (yes.exec (p.eval r).registers)

def Routine.peek {k : Nat} (j : Fin (k + 1)) (empty zero one : Routine k) : Routine k where
  Label := Sum Unit (Sum empty.Label (Sum zero.Label one.Label))
  program := StackProgram.peekCase j empty.program zero.program one.program
  encoding := Encoding.unit.sum (empty.encoding.sum (zero.encoding.sum one.encoding))
  eval r :=
    let last := branch (r j) (empty.eval r) (zero.eval r) (one.eval r)
    { last with time := last.time + 1 }
  exec r := by
    cases h : r j with
    | nil =>
      simpa [branch, h, StackProgram.peekCase] using StackProgram.exec_peekCase_empty j
        empty.program zero.program one.program h (empty.exec r)
    | cons b tl =>
      cases b with
      | false =>
        simpa [branch, h, StackProgram.peekCase] using StackProgram.exec_peekCase_zero j
          empty.program zero.program one.program h (zero.exec r)
      | true =>
        simpa [branch, h, StackProgram.peekCase] using StackProgram.exec_peekCase_one j
          empty.program zero.program one.program h (one.exec r)

def Routine.stop (k : Nat) (b : Bool) : Routine k where
  Label := Unit
  program := StackProgram.stop k b
  encoding := Encoding.unit
  eval r := ⟨1, b, r⟩
  exec := StackProgram.exec_stop k b

def Routine.drop {k : Nat} (j : Fin (k + 1)) : Routine k where
  Label := Bool
  program := StackProgram.pop j
  encoding := Encoding.bool
  eval r := ⟨2, true, set r j (r j).tail⟩
  exec := StackProgram.exec_pop j

def Routine.clear {k : Nat} (j : Fin (k + 1)) : Routine k where
  Label := Bool
  program := StackWords.clear j
  encoding := Encoding.bool
  eval r := ⟨(r j).length + 2, true, set r j []⟩
  exec := StackWords.exec_clear j

def Routine.prepend {k : Nat} (j : Fin (k + 1)) (w : Word) : Routine k where
  Label := Fin (w.length + 1)
  program := StackThreeSAT.prependWord j w
  encoding := StackThreeSAT.prependWordEncoding w
  eval r := ⟨w.length + 1, true, set r j (w ++ r j)⟩
  exec := StackThreeSAT.exec_prependWord j w

def Routine.transfer {k : Nat} (src dst : Fin (k + 1)) (hne : src ≠ dst) : Routine k where
  Label := Fin 4
  program := StackWords.transfer src dst
  encoding := Encoding.fin 3
  eval r := ⟨2 * (r src).length + 2, true, set (set r src []) dst ((r src).reverse ++ r dst)⟩
  exec := StackWords.exec_transfer src dst hne

def Routine.unary {k : Nat} (src dst : Fin (k + 1)) (hne : src ≠ dst) : Routine k where
  Label := Sum Bool (Fin 4)
  program := StackParse.readUnary src dst
  encoding := StackParse.readUnaryEncoding
  eval r :=
    let result := StackParse.readUnaryResult src dst r
    ⟨StackParse.readUnaryTime src dst r, result.1, result.2⟩
  exec := StackParse.exec_readUnary src dst hne

def Routine.addLength {k : Nat} (src dst tmp : Fin (k + 1))
    (hsd : src ≠ dst) (hst : src ≠ tmp) (hdt : dst ≠ tmp) : Routine k where
  Label := Sum Bool StackTableauArithmetic.AddLabel
  program := StackProgram.seq (StackWords.clear tmp) (StackTableauArithmetic.addLength src dst tmp)
  encoding := Encoding.bool.sum StackTableauArithmetic.addEncoding
  eval r :=
    ⟨(r tmp).length + 5 * (r src).length + 6, true,
      set (set r tmp []) dst (List.replicate (r src).length true ++ r dst)⟩
  exec r := by
    have h := StackProgram.exec_seq (StackWords.clear tmp)
      (StackTableauArithmetic.addLength src dst tmp) (StackWords.exec_clear tmp r)
      (StackTableauArithmetic.exec_addLength src dst tmp hsd hst hdt
        (set r tmp []) (by simp))
    have ht : (r tmp).length + 2 + (5 * (r src).length + 4) =
        (r tmp).length + 5 * (r src).length + 6 := by omega
    simpa [hst, hdt, ht, StackProgram.seq, StackWords.clear] using h

def counterResult {k : Nat} (counter : Fin (k + 1)) (body : Registers k → Result k) :
    Nat → Registers k → Result k
  | 0, r => ⟨2, true, r⟩
  | n + 1, r =>
    let middle := body (set r counter (r counter).tail)
    if middle.success then
      let last := counterResult counter body n middle.registers
      ⟨middle.time + last.time + 1, last.success, last.registers⟩
    else { middle with time := middle.time + 1 }

theorem counterExec {k : Nat} (counter : Fin (k + 1)) (body : Routine k)
    (frame : ∀ r, (body.eval r).success = true → (body.eval r).registers counter = r counter)
    (n : Nat) (r : Registers k) (hlen : (r counter).length = n) :
    let out := counterResult counter body.eval n r
    Exec (StackProgram.whileCounter counter body.program) (.inl false)
      r out.time (out.success, out.registers) := by
  induction n generalizing r with
  | zero =>
    exact StackProgram.exec_whileCounter_done counter body.program r (List.length_eq_zero_iff.mp hlen)
  | succ n ih =>
    cases hr : r counter with
    | nil => simp [hr] at hlen
    | cons b rest =>
      have hrest : rest.length = n := by simpa [hr] using hlen
      let prior := set r counter rest
      have he := body.exec prior
      cases hb : (body.eval prior).success with
      | false =>
        rw [hb] at he
        simpa [counterResult, hr, prior, hb] using
          StackProgram.exec_whileCounter_failure counter body.program hr he
      | true =>
        have hn : ((body.eval prior).registers counter).length = n := by
          rw [frame prior hb]
          simpa [prior] using hrest
        have ht := ih (body.eval prior).registers hn
        rw [hb] at he
        simpa [counterResult, hr, prior, hb] using
          StackProgram.exec_whileCounter_next counter body.program hr he ht

def Routine.counter {k : Nat} (j : Fin (k + 1)) (body : Routine k)
    (preserves : ∀ r, (body.eval r).success = true → (body.eval r).registers j = r j) : Routine k where
  Label := Sum Bool body.Label
  program := StackProgram.whileCounter j body.program
  encoding := Encoding.bool.sum body.encoding
  eval := fun r => counterResult j body.eval (r j).length r
  exec r := counterExec j body preserves (r j).length r rfl

def Routine.compile {k : Nat} (p : Routine k) : StackMachine.Machine :=
  StackProgram.compile p.program p.encoding

theorem Routine.compile_runs {k : Nat} (p : Routine k) (r : Registers k) :
    StackMachine.run p.compile (p.eval r).time ⟨p.compile.start, r⟩ =
      some ((p.eval r).success, (p.eval r).registers) :=
  StackProgram.compile_exec p.encoding (p.exec r)

end Foucaud45946.PositiveExactOne.Stack
