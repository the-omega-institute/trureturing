/- GID: D5/S0/Computability/BinaryMachine/PositiveExactOne/PositiveExactOneEmitter
   generality: G
   mirror-B: none(waiver:covered-by-foucaud-rational-threshold-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Positive Exact One Emitter for the binary uni-domination reduction. -/

import D5.S0.Computability.BinaryMachine.PositiveExactOne.PositiveExactOneWords
import D5.S0.Computability.BinaryMachine.PositiveExactOne.PositiveExactOneStack
import Lean.Elab.Tactic.Omega

set_option autoImplicit false

namespace Foucaud45946.PositiveExactOne.Stack

open Complexity
open Complexity.StackMachine (set)
open Complexity.StackWords (set_unchanged)

abbrev Reg := Fin 11
abbrev Registers := StackMachine.Registers 10
abbrev Code := Routine 10

def input : Reg := 0
def work : Reg := 1
def scratch : Reg := 2
def supply : Reg := 3
def fresh : Reg := 4
def outer : Reg := 5
def count : Reg := 6
def raw : Reg := 7
def literal (i : Fin 3) : Reg := ⟨8 + i.val, by omega⟩

def ones (n : Nat) : Word := List.replicate n true

theorem ones_add (a b : Nat) : ones a ++ ones b = ones (a + b) := by
  simp [ones]

@[simp] theorem ones_length (n : Nat) : (ones n).length = n := by simp [ones]

@[simp] theorem ones_zero : ones 0 = [] := rfl

theorem literal_ne_fixed (i : Fin 3) {a : Reg} (ha : a.val < 8) : literal i ≠ a := by
  intro h
  have hv := congrArg Fin.val h
  simp only [literal] at hv
  omega

theorem literal_injective {i j : Fin 3} (h : literal i = literal j) : i = j := by
  have hv := congrArg Fin.val h
  simp only [literal] at hv
  exact Fin.ext (by omega)

theorem literal_ne_literal {i j : Fin 3} (h : i ≠ j) : literal i ≠ literal j :=
  fun h' => h (literal_injective h')

def increment (j : Reg) (n : Nat) : Code := Routine.prepend j (ones n)

theorem increment_eval (j : Reg) (n : Nat) (r : Registers) :
    (increment j n).eval r = ⟨n + 1, true, set r j (ones n ++ r j)⟩ := by
  simp [increment, Routine.prepend]

inductive Number where
  | constant (n : Nat)
  | counter (offset : Nat)
  | index (slot : Fin 3)

def Number.value (r : Registers) : Number → Nat
  | .constant n => n
  | .counter offset => (r fresh).length + offset
  | .index slot => (r (literal slot)).length

def Number.time (r : Registers) : Number → Nat
  | .constant n => n + 2
  | .counter offset => 5 * (r fresh).length + offset + 8
  | .index slot => 5 * (r (literal slot)).length + 8

theorem Number.value_work (r : Registers) (w : Word) (n : Number) :
    n.value (set r work w) = n.value r := by
  cases n <;> simp [Number.value, show fresh ≠ work by decide, literal_ne_fixed _ (by decide : work.val < 8)]

theorem Number.time_work (r : Registers) (w : Word) (n : Number) :
    n.time (set r work w) = n.time r := by
  cases n <;> simp [Number.time, show fresh ≠ work by decide, literal_ne_fixed _ (by decide : work.val < 8)]

theorem Number.time_le (r : Registers) (n : Number) : n.time r ≤ 5 * n.value r + 8 := by
  cases n <;> simp only [Number.time, Number.value] <;> omega

def appendNumber (source : Reg) (offset : Nat) (hwork : source ≠ work)
    (hscratch : source ≠ scratch) : Code :=
  Routine.addLength source work scratch hwork hscratch (by decide) >>>
    Routine.prepend work (false :: ones offset)

theorem writeNat_reverse (n : Nat) : (SAT.writeNat n).reverse = false :: ones n := by
  simp [StackParse.writeNat_eq, ones]

theorem appendNumber_eval (source : Reg) (offset : Nat) (hwork : source ≠ work)
    (hscratch : source ≠ scratch) (r : Registers) (hs : r scratch = []) :
    (appendNumber source offset hwork hscratch).eval r =
      ⟨5 * (r source).length + offset + 8, true,
        set r work ((SAT.writeNat ((r source).length + offset)).reverse ++ r work)⟩ := by
  have hrestore : set r scratch [] = r := by
    rw [← hs, set_unchanged]
  have ha : (ones offset ++ List.replicate (r source).length true) =
      ones ((r source).length + offset) := by
    rw [← show ones (r source).length = List.replicate (r source).length true by rfl,
      ones_add, Nat.add_comm]
  simp only [appendNumber, Routine.eval_seq, Routine.addLength, Routine.prepend, seqResult,
    hs, List.length_nil, Nat.zero_add, hrestore, ite_true,
    StackMachine.set_same, StackWords.set_overwrite, List.length_cons, ones_length,
    writeNat_reverse, List.cons_append, ← List.append_assoc, ha, Result.mk.injEq, and_true]
  omega

def emitNumber : Number → Code
  | .constant n => Routine.prepend work (SAT.writeNat n).reverse
  | .counter offset => appendNumber fresh offset (by decide) (by decide)
  | .index slot => appendNumber (literal slot) 0
      (literal_ne_fixed slot (by decide)) (literal_ne_fixed slot (by decide))

theorem emitNumber_eval (n : Number) (r : Registers) (hs : r scratch = []) :
    (emitNumber n).eval r = ⟨n.time r, true, set r work ((SAT.writeNat (n.value r)).reverse ++ r work)⟩ := by
  cases n with
  | constant => simp [emitNumber, Number.time, Number.value, Routine.prepend, SATBounds.writeNat_length, Nat.add_assoc]
  | counter => exact appendNumber_eval _ _ _ _ _ hs
  | index => simpa [emitNumber, Number.time, Number.value] using appendNumber_eval _ 0 _ _ _ hs

def encodedFields (r : Registers) (ns : List Number) : Word :=
  SAT.writeValues (fun n : Number => SAT.writeNat (n.value r)) ns

def fieldsTime (r : Registers) (ns : List Number) : Nat :=
  (ns.map (Number.time r)).sum + 1

theorem fieldsTime_le (r : Registers) (ns : List Number) (bound : Nat)
    (hb : ∀ n ∈ ns, n.value r ≤ bound) :
    fieldsTime r ns ≤ (5 * bound + 8) * ns.length + 1 := by
  induction ns with
  | nil => exact Nat.le_refl _
  | cons n ns ih =>
    have h₁ := Number.time_le r n
    have h₂ := hb n (by simp)
    have h₃ := ih (fun x hx => hb x (by simp [hx]))
    simp only [fieldsTime, List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ] at *
    omega

def emitFields : List Number → Code
  | [] => Routine.stop 10 true
  | n :: ns => emitNumber n >>> emitFields ns

theorem encodedFields_work (r : Registers) (w : Word) (ns : List Number) :
    encodedFields (set r work w) ns = encodedFields r ns := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    change SAT.writeNat (n.value (set r work w)) ++ encodedFields (set r work w) ns =
      SAT.writeNat (n.value r) ++ encodedFields r ns
    rw [Number.value_work, ih]

theorem fieldsTime_work (r : Registers) (w : Word) (ns : List Number) :
    fieldsTime (set r work w) ns = fieldsTime r ns := by
  have h : Number.time (set r work w) = Number.time r := funext (Number.time_work r w)
  simp [fieldsTime, h]

theorem emitFields_eval (ns : List Number) (r : Registers) (hs : r scratch = []) :
    (emitFields ns).eval r = ⟨fieldsTime r ns, true,
      set r work ((encodedFields r ns).reverse ++ r work)⟩ := by
  induction ns generalizing r with
  | nil => simp [emitFields, encodedFields, SAT.writeValues, fieldsTime, Routine.stop]
  | cons n ns ih =>
    let m := set r work ((SAT.writeNat (n.value r)).reverse ++ r work)
    have hm : m scratch = [] := by simp [m, show scratch ≠ work by decide, hs]
    rw [emitFields, Routine.eval_seq, emitNumber_eval n r hs]
    change seqResult ⟨n.time r, true, m⟩ (emitFields ns).eval = _
    simp only [seqResult, ite_true]
    rw [ih m hm]
    have ht : fieldsTime m ns = fieldsTime r ns := fieldsTime_work _ _ _
    have hw : encodedFields m ns = encodedFields r ns := encodedFields_work _ _ _
    rw [ht, hw]
    simp [m, encodedFields, SAT.writeValues, fieldsTime, Nat.add_assoc, List.append_assoc]

def repFields : List Number := [.counter 0, .counter 1, .constant 1]

def blockFields (x y z : Fin 3) : List Number :=
  [.counter 0, .counter 1, .counter 2,
   .counter 0, .index x, .counter 3,
   .counter 1, .index y, .counter 4,
   .counter 2, .index z, .counter 5]

theorem writeValues_append {α : Type} (enc : α → Word) (xs ys : List α) :
    SAT.writeValues enc (xs ++ ys) = SAT.writeValues enc xs ++ SAT.writeValues enc ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [SAT.writeValues, ih, List.append_assoc]

theorem encodedFields_rep (r : Registers) (v : Nat) (hv : (r fresh).length = positiveRep v) :
    encodedFields r repFields = encodeTriple (repClause v) := by
  have hneg : positiveRep v + 1 = negativeRep v := by
    simp only [positiveRep, negativeRep]
    omega
  simp [encodedFields, repFields, SAT.writeValues, Number.value, hv, repClause, encodeTriple,
    hneg, List.append_assoc]

theorem encodedFields_block (r : Registers) (x y z : Fin 3) (start : Nat) (t : LiteralTriple)
    (hs : (r fresh).length = start)
    (hx : (r (literal x)).length = complementRep t.first)
    (hy : (r (literal y)).length = complementRep t.second)
    (hz : (r (literal z)).length = complementRep t.third) :
    encodedFields r (blockFields x y z) = SAT.writeValues encodeTriple (clauseBlock start t) := by
  simp [encodedFields, blockFields, clauseBlock, SAT.writeValues, Number.value, encodeTriple,
    hs, hx, hy, hz, List.append_assoc]

def emitRep : Code :=
  emitFields repFields >>> increment fresh 2 >>> increment count 1

def emitBlock (x y z : Fin 3) : Code :=
  emitFields (blockFields x y z) >>> increment fresh 6 >>> increment count 4

def commitFields (r : Registers) (w : Word) (df dc : Nat) : Registers :=
  set (set (set r work (w.reverse ++ r work)) fresh (ones df ++ r fresh)) count
    (ones dc ++ r count)

theorem emitRep_eval (r : Registers) (hs : r scratch = []) :
    emitRep.eval r = ⟨fieldsTime r repFields + 5, true, commitFields r (encodedFields r repFields) 2 1⟩ := by
  simp [emitRep, emitFields_eval _ r hs, increment_eval, seqResult, commitFields,
    show fresh ≠ work by decide, show count ≠ work by decide, show count ≠ fresh by decide]

theorem emitBlock_eval (x y z : Fin 3) (r : Registers) (hs : r scratch = []) :
    (emitBlock x y z).eval r =
      ⟨fieldsTime r (blockFields x y z) + 12, true,
        commitFields r (encodedFields r (blockFields x y z)) 6 4⟩ := by
  simp [emitBlock, emitFields_eval _ r hs, increment_eval, seqResult, commitFields,
    show fresh ≠ work by decide, show count ≠ work by decide, show count ≠ fresh by decide]

end Foucaud45946.PositiveExactOne.Stack
