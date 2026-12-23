/- GID: D5/S3/Combinatorics/Graph/UniDomination/PositiveRX3C/PositiveBlocks
   generality: G
   mirror-B: none(waiver:covered-by-foucaud-rational-threshold-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Positive Blocks for the binary uni-domination reduction. -/

import D5.S3.Combinatorics.Graph.UniDomination.PositiveRX3C.PositiveRX3CWord

set_option autoImplicit false

namespace Foucaud45946.PositiveMachine
open Complexity StackProgram
open Complexity.StackMachine (set Registers)
open GraphDomination45946.MachinePadding (Unary CellBlock)
open PositiveExactOne.Stack (Routine Result)

abbrev Reg := Fin 48
abbrev State := Registers 47

/-- A finite stack program with its explicit encoding of control labels. -/
structure Block where
  {Label : Type}
  program : Program 47 Label
  encoding : Encoding Label

def Run (p : Block) (r : State) (ok : Bool) (s : State) (cost : Nat) : Prop :=
  ∃ t ≤ cost, Exec p.program p.program.start r t (ok, s)

namespace Block

def ofRoutine (p : Routine 47) : Block := ⟨p.program, p.encoding⟩

def seq (p q : Block) : Block :=
  ⟨StackProgram.seq p.program q.program, p.encoding.sum q.encoding⟩

infixr:65 " >>>₂ " => Block.seq

def choose (p yes no : Block) : Block :=
  ⟨StackControl.choose p.program (StackControl.widenLeft yes.program)
      (StackControl.widenRight no.program),
    StackControl.chooseEncoding p.encoding (yes.encoding.sum no.encoding)⟩

def counter (j : Reg) (p : Block) : Block :=
  ⟨whileCounter j p.program, Encoding.bool.sum p.encoding⟩

def halt (b : Bool) : Block := ofRoutine (Routine.stop 47 b)

def clear (j : Reg) : Block := ofRoutine (Routine.clear j)

def drop (j : Reg) : Block := ofRoutine (Routine.drop j)

def push (j : Reg) (b : Bool) : Block := ⟨StackProgram.push j b, Encoding.bool⟩

def prepend (j : Reg) (w : Word) : Block := ofRoutine (Routine.prepend j w)

def write (j : Reg) (w : Word) : Block := clear j >>>₂ prepend j w

def transfer (i j : Reg) : Block := ⟨StackWords.transfer i j, Encoding.fin 3⟩

def copy (i j s : Reg) : Block := ⟨StackWords.copy i j s, StackWords.copyMapEncoding⟩

def measure (i j s : Reg) : Block := ⟨StackWords.length i j s, StackWords.copyMapEncoding⟩

def parse (i j : Reg) : Block := ⟨StackParse.readUnary i j, StackParse.readUnaryEncoding⟩

def empty (j : Reg) : Block :=
  ofRoutine (Routine.peek j (Routine.stop 47 true) (Routine.stop 47 false) (Routine.stop 47 false))

def lift (map : Fin 15 → Reg) (p : CellBlock) : Block :=
  ⟨StackFrame.lift map p.program, p.encoding⟩

end Block

open Block

theorem Run.weaken {p : Block} {r s : State} {b : Bool} {c d : Nat} :
    Run p r b s c → c ≤ d → Run p r b s d :=
  fun ⟨t, ht, he⟩ hd => ⟨t, ht.trans hd, he⟩

theorem Run.then {p q : Block} {r s u : State} {b : Bool} {c d : Nat}
    (e : Run p r true s c) (f : Run q s b u d) : Run (p >>>₂ q) r b u (c+d) := by
  obtain ⟨i, hi, he⟩ := e
  obtain ⟨j, hj, hf⟩ := f
  exact ⟨i+j, Nat.add_le_add hi hj, exec_seq _ _ he hf⟩

theorem Run.failed {p : Block} (q : Block) {r s : State} {c : Nat}
    (e : Run p r false s c) : Run (p >>>₂ q) r false s c := by
  obtain ⟨i, hi, he⟩ := e
  exact ⟨i, hi, exec_seq_failure _ _ he⟩

theorem Run.onTrue {p a b : Block} {r s u : State} {z : Bool} {c d : Nat}
    (e : Run p r true s c) (f : Run a s z u d) : Run (choose p a b) r z u (c+d) := by
  obtain ⟨i, hi, he⟩ := e
  obtain ⟨j, hj, hf⟩ := f
  exact ⟨i+j, Nat.add_le_add hi hj, StackControl.exec_choose _ _ _ he
    (StackControl.exec_widenLeft _ hf)⟩

theorem Run.onFalse {p a b : Block} {r s u : State} {z : Bool} {c d : Nat}
    (e : Run p r false s c) (f : Run b s z u d) : Run (choose p a b) r z u (c+d) := by
  obtain ⟨i, hi, he⟩ := e
  obtain ⟨j, hj, hf⟩ := f
  exact ⟨i+j, Nat.add_le_add hi hj, StackControl.exec_choose _ _ _ he
    (StackControl.exec_widenRight _ hf)⟩

theorem run_halt (r : State) (b : Bool) : Run (halt b) r b r 1 :=
  ⟨1, le_rfl, exec_stop _ _ _⟩

theorem run_clear (r : State) (j : Reg) : Run (clear j) r true (set r j []) ((r j).length+2) :=
  ⟨_, le_rfl, StackWords.exec_clear _ _⟩

theorem run_drop (r : State) (j : Reg) : Run (drop j) r true (set r j (r j).tail) 2 :=
  ⟨2, le_rfl, exec_pop _ _⟩

theorem run_push (r : State) (j : Reg) (b : Bool) :
    Run (push j b) r true (set r j (b :: r j)) 2 :=
  ⟨2, le_rfl, exec_push _ _ _⟩

theorem run_prepend (r : State) (j : Reg) (w : Word) :
    Run (prepend j w) r true (set r j (w ++ r j)) (w.length+1) :=
  ⟨_, le_rfl, (Routine.prepend j w).exec r⟩

theorem run_write (r : State) (j : Reg) (w : Word) :
    Run (write j w) r true (set r j w) ((r j).length+w.length+3) := by
  simpa [write, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
    (run_clear r j).then (run_prepend (set r j []) j w)

theorem run_copy (r : State) (i j s : Reg) (hij : i ≠ j) (his : i ≠ s) (hjs : j ≠ s)
    (hs : r s = []) :
    Run (copy i j s) r true (set r j (r i)) ((r j).length+5*(r i).length+6) :=
  ⟨_, le_rfl, StackWords.exec_copy i j s hij his hjs r hs⟩

theorem run_measure (r : State) (i j s : Reg) (hij : i ≠ j) (his : i ≠ s) (hjs : j ≠ s)
    (hs : r s = []) :
    Run (measure i j s) r true (set r j (Unary (r i).length)) ((r j).length+5*(r i).length+6) :=
  ⟨_, le_rfl, StackWords.exec_length i j s hij his hjs r hs⟩

theorem run_transfer (r : State) (i j : Reg) (hne : i ≠ j) :
    Run (transfer i j) r true (set (set r i []) j ((r i).reverse ++ r j))
      (2*(r i).length+2) :=
  ⟨_, le_rfl, StackWords.exec_transfer i j hne r⟩

theorem run_parse (r : State) (i j : Reg) (hne : i ≠ j) :
    Run (parse i j) r (StackParse.readUnaryResult i j r).1
      (StackParse.readUnaryResult i j r).2 ((r j).length+2*(r i).length+4) := by
  obtain ⟨t, ht, he⟩ := StackParse.readUnary_runs i j hne r
  exact ⟨t, ht, he⟩

theorem run_parse_some (r : State) (i j : Reg) (hne : i ≠ j) (n : Nat) (tail : Word)
    (h : r i = SAT.writeNat n ++ tail) :
    Run (parse i j) r true (set (set r i tail) j (Unary n)) ((r j).length+2*n+4) :=
  ⟨_, le_rfl, StackParse.exec_readUnary_encoded i j hne n tail r h⟩

theorem run_empty (r : State) (j : Reg) : Run (empty j) r (decide (r j = [])) r 2 := by
  have e := (Routine.peek j (Routine.stop 47 true) (Routine.stop 47 false)
    (Routine.stop 47 false)).exec r
  refine ⟨2, le_rfl, ?_⟩
  cases h : r j with
  | nil => simpa [empty, ofRoutine, Routine.peek, Routine.stop, StackMachine.branch, h] using e
  | cons b w =>
    cases b <;> simpa [empty, ofRoutine, Routine.peek, Routine.stop, StackMachine.branch, h] using e

theorem run_counter_done (j : Reg) (p : Block) (r : State) (h : r j = []) :
    Run (counter j p) r true r 2 := ⟨2, le_rfl, exec_whileCounter_done _ _ _ h⟩

theorem Run.counter_next {j : Reg} {p : Block} {r s u : State} {b : Bool} {c d : Nat}
    {w : Word} {v : Bool} (hr : r j = v :: w)
    (e : Run p (set r j w) true s c) (f : Run (counter j p) s b u d) :
    Run (counter j p) r b u (c+d+1) := by
  obtain ⟨i,hi,he⟩ := e
  obtain ⟨k,hk,hf⟩ := f
  exact ⟨i+k+1, by omega, exec_whileCounter_next j _ hr he hf⟩

theorem Run.counter_fail {j : Reg} {p : Block} {r s : State} {c : Nat}
    {w : Word} {v : Bool} (hr : r j = v :: w) (e : Run p (set r j w) false s c) :
    Run (counter j p) r false s (c+1) := by
  obtain ⟨i,hi,he⟩ := e
  exact ⟨i+1, by omega, exec_whileCounter_failure j _ hr he⟩

theorem lift_run (map : Fin 15 → Reg) (inj : Function.Injective map)
    {p : CellBlock} {r out : State} {b : Bool} {c : Nat}
    (e : CellBlock.Run p (StackFrame.pull map r) b (StackFrame.pull map out) c)
    (frame : ∀ a, (∀ j, a ≠ map j) → out a = r a) :
    Run (lift map p) r b out c := by
  obtain ⟨t, ht, he⟩ := e
  obtain ⟨s, hs, hp, hf⟩ := StackFrame.exec_lift map inj p.program he r rfl
  have eq : s = out := by
    funext a
    by_cases h : ∃ j, a = map j
    · obtain ⟨j,rfl⟩ := h
      exact congrFun hp j
    · have h' : ∀ j, a ≠ map j := fun j hj => h ⟨j,hj⟩
      exact (hf a h').trans (frame a h').symm
  exact ⟨t,ht,eq ▸ hs⟩

theorem pull_set (map : Fin 15 → Reg) (inj : Function.Injective map) (r : State)
    (j : Fin 15) (w : Word) :
    StackFrame.pull map (set r (map j) w) = set (StackFrame.pull map r) j w := by
  funext a
  simp only [StackFrame.pull, StackMachine.set]
  simp only [inj.eq_iff]

/-- The first five arguments are the operand registers. Other positions of the
15-register library block are mapped above the working register bank. -/
def operands (active : Fin 5 ↪ Fin 32) (i : Fin 15) : Reg :=
  if h : i.val < 5 then ⟨(active ⟨i.val,h⟩).val, by have := (active ⟨i.val,h⟩).isLt; omega⟩
  else ⟨32+i.val-5, by have := i.isLt; omega⟩

theorem operands_inj (active : Fin 5 ↪ Fin 32) : Function.Injective (operands active) := by
  intro i j hij
  apply Fin.ext
  have he := congrArg Fin.val hij
  by_cases hi : i.val < 5 <;> by_cases hj : j.val < 5
  · have h := active.injective (Fin.ext (by simpa [operands, hi, hj] using he))
    exact congrArg (fun k : Fin 5 => k.val) h
  · simp only [operands, hi, hj, dite_true, dite_false] at he
    have := (active ⟨i.val,hi⟩).isLt
    omega
  · simp only [operands, hi, hj, dite_true, dite_false] at he
    have := (active ⟨j.val,hj⟩).isLt
    omega
  · simp only [operands, hi, hj, dite_false] at he
    omega

def compare (a : Fin 5 ↪ Fin 32) : Block :=
  lift (operands a) (CellBlock.compareSub false 0 1 2)

def divide (a : Fin 5 ↪ Fin 32) : Block :=
  lift (operands a) (CellBlock.divmod 0 1 2 3)

def multiplyAdd (a : Fin 5 ↪ Fin 32) : Block :=
  lift (operands a) (CellBlock.mulAdd 0 1 2 3 4)

theorem run_compare (a : Fin 5 ↪ Fin 32) (r : State) (x y : Nat)
    (hx : r (operands a 0) = Unary x) (hy : r (operands a 1) = Unary y)
    (hs : r (operands a 2) = []) :
    Run (compare a) r (decide (y ≤ x)) r (8*min x y+8) :=
  lift_run (operands a) (operands_inj a)
    (by
      have h := CellBlock.run_compareSub false 0 1 2
        (by decide) (by decide) (by decide) (StackFrame.pull (operands a) r) x y hx hy hs
      simpa using h)
    (by intros; rfl)

theorem run_divide (a : Fin 5 ↪ Fin 32) (r : State) (x y z : Nat) (hy₀ : 0 < y)
    (hx : r (operands a 0) = Unary x) (hy : r (operands a 1) = Unary y)
    (hz : r (operands a 2) = Unary z) (hs : r (operands a 3) = []) :
    Run (divide a) r true
      (set (set r (operands a 0) (Unary (x%y))) (operands a 2) (Unary (z+x/y)))
      ((x/y+1)*(8*y+10)) := by
  apply lift_run (operands a) (operands_inj a)
  · simp only [pull_set _ (operands_inj a)]
    exact CellBlock.run_divmod 0 1 2 3
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (StackFrame.pull (operands a) r) x y z hy₀ hx hy hz hs
  · intro i hi
    simp [hi 0, hi 2]

theorem run_multiplyAdd (a : Fin 5 ↪ Fin 32) (r : State) (d x y : Nat)
    (hd : r (operands a 2) = Unary d) (hx : r (operands a 1) = Unary x)
    (hy : r (operands a 0) = Unary y) (ht : r (operands a 3) = [])
    (hs : r (operands a 4) = []) :
    Run (multiplyAdd a) r true
      (set (set r (operands a 1) []) (operands a 2) (Unary (d+x*y)))
      (x*(7*y+9)+2) := by
  apply lift_run (operands a) (operands_inj a)
  · simp only [pull_set _ (operands_inj a)]
    exact CellBlock.run_mulAdd 0 1 2 3 4
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (StackFrame.pull (operands a) r) x y d hx hy hd ht hs
  · intro i hi
    simp [hi 1, hi 2]

end Foucaud45946.PositiveMachine
