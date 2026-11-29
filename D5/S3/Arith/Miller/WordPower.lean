/- GID: D5/S3/Arith/Miller/WordPower
   generality: G
   mirror-B: D5/B/S3/Arith/Miller/WordPower
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact framed execution of binary modular powering on the word RAM. -/
import OmegaBuild.Commands
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Count
import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Omega
compile_only_with_mathlib

/-!
The word-RAM definitions are from lax-archive/lax-submissions, word-ram,
commit 92ae2d6275d09b856c02d6f851755590fdcb30ed, concepts/Lax13/Ram.lean.
Authors: Jan Dreier and Claude Fable 5 (upstream manifest). Apache-2.0;
source and license mapping: Library/Computability/lax2026wordram.md.
The original definitions and namespace are retained. The import list is adapted.
The run-composition helper adapts Lax13Proofs/Machine.lean:236-244 by unfolding run.
The modular-power program and its framed execution proof are project additions.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Lax13.Ram

/-- An instruction. The first cell named is the one written, and every
other number naming a cell is read; `set` is the only instruction
carrying a literal, and `jump`, `jzero` carry a program address. -/
inductive Instr
  /-- Set cell `a` to the literal `n`. -/
  | set (a n : ℕ)
  /-- Set cell `a` to the contents of the cell whose address cell `b`
  holds. -/
  | load (a b : ℕ)
  /-- Set the cell whose address cell `a` holds to the contents of cell
  `b`. -/
  | store (a b : ℕ)
  /-- Set cell `a` to the sum of cells `b` and `c`, wrapping around
  modulo `2 ^ w`. -/
  | add (a b c : ℕ)
  /-- Set cell `a` to the difference of cells `b` and `c`, truncated at
  zero rather than wrapping around. -/
  | sub (a b c : ℕ)
  /-- Set cell `a` to the product of cells `b` and `c`, wrapping around
  modulo `2 ^ w`. -/
  | mul (a b c : ℕ)
  /-- Set cell `a` to the quotient of cells `b` and `c`, rounding
  towards zero; division by zero yields zero. -/
  | div (a b c : ℕ)
  /-- Set cell `a` to the bitwise conjunction of cells `b` and `c`. -/
  | and (a b c : ℕ)
  /-- Set cell `a` to cell `b` shifted left by the number of bits cell
  `c` holds, wrapping around modulo `2 ^ w`; a shift by `w` or more
  yields zero. -/
  | shiftl (a b c : ℕ)
  /-- Set cell `a` to the bitwise complement `2 ^ w - 1 - m[b]` of cell
  `b` within the word length. -/
  | not (a b : ℕ)
  /-- Continue at instruction `l`. -/
  | jump (l : ℕ)
  /-- Continue at instruction `l` if cell `a` is zero. -/
  | jzero (a l : ℕ)
  /-- Halt. -/
  | halt
  /-- Read the next number of the input tape into cell `a`, or halt if
  the tape is exhausted. -/
  | read (a : ℕ)
  /-- Append the contents of cell `a` to the output tape. -/
  | write (a : ℕ)

/-- A program: a finite sequence of instructions, numbered from `0`. -/
abbrev Program : Type := List Instr

/-- A machine state: the program counter, the contents of every memory
cell, the part of the input tape not yet read, and the output tape
written so far. Memory is the only storage there is. -/
structure State where
  /-- The number of the instruction to be executed next. -/
  pc : ℕ
  /-- The contents of the memory cells; only the cells with number below
  `2 ^ w` are ever addressed. -/
  mem : ℕ → ℕ
  /-- The numbers still to be read from the input tape. -/
  inp : List ℕ
  /-- The numbers written to the output tape so far. -/
  out : List ℕ

/-- The memory `m` with cell `a` set to `v`, at word length `w`: the
address and the value written are both taken modulo `2 ^ w`. -/
def setCell (w : ℕ) (m : ℕ → ℕ) (a v : ℕ) : ℕ → ℕ :=
  fun b => if b = a % 2 ^ w then v % 2 ^ w else m b

/-- The effect of one instruction on the state at word length `w`, or
`none` if it halts the machine, which a `halt` instruction and a read
from an exhausted input tape do. Every value produced is reduced modulo
`2 ^ w` and every address used is reduced modulo `2 ^ w`. -/
def Instr.effect (w : ℕ) : Instr → State → Option State
  | set a n, s => some { s with pc := s.pc + 1, mem := setCell w s.mem a n }
  | load a b, s =>
      some
        { s with
          pc := s.pc + 1
          mem := setCell w s.mem a (s.mem (s.mem (b % 2 ^ w) % 2 ^ w)) }
  | store a b, s =>
      some
        { s with
          pc := s.pc + 1
          mem := setCell w s.mem (s.mem (a % 2 ^ w)) (s.mem (b % 2 ^ w)) }
  | add a b c, s =>
      some
        { s with
          pc := s.pc + 1
          mem := setCell w s.mem a (s.mem (b % 2 ^ w) + s.mem (c % 2 ^ w)) }
  | sub a b c, s =>
      some
        { s with
          pc := s.pc + 1
          mem := setCell w s.mem a (s.mem (b % 2 ^ w) - s.mem (c % 2 ^ w)) }
  | mul a b c, s =>
      some
        { s with
          pc := s.pc + 1
          mem := setCell w s.mem a (s.mem (b % 2 ^ w) * s.mem (c % 2 ^ w)) }
  | div a b c, s =>
      some
        { s with
          pc := s.pc + 1
          mem := setCell w s.mem a (s.mem (b % 2 ^ w) / s.mem (c % 2 ^ w)) }
  | and a b c, s =>
      some
        { s with
          pc := s.pc + 1
          mem := setCell w s.mem a (Nat.land (s.mem (b % 2 ^ w)) (s.mem (c % 2 ^ w))) }
  | shiftl a b c, s =>
      some
        { s with
          pc := s.pc + 1
          mem := setCell w s.mem a (s.mem (b % 2 ^ w) * 2 ^ s.mem (c % 2 ^ w)) }
  | not a b, s =>
      some
        { s with
          pc := s.pc + 1
          mem := setCell w s.mem a (2 ^ w - 1 - s.mem (b % 2 ^ w)) }
  | jump l, s => some { s with pc := l }
  | jzero a l, s => some { s with pc := if s.mem (a % 2 ^ w) = 0 then l else s.pc + 1 }
  | halt, _ => none
  | read a, s =>
      s.inp.head?.map fun v =>
        { s with pc := s.pc + 1, mem := setCell w s.mem a v, inp := s.inp.tail }
  | write a, s =>
      some { s with pc := s.pc + 1, out := s.out ++ [s.mem (a % 2 ^ w) % 2 ^ w] }

/-- One step of the machine at word length `w`: fetch the instruction
the program counter points at and execute it. The result is `none` if
the machine has halted, which also happens when the program counter has
run past the program. -/
def step (w : ℕ) (p : Program) (s : State) : Option State :=
  p[s.pc]?.bind fun i => i.effect w s

/-- The state after `t` steps at word length `w`, or `none` if the
machine halts before executing `t` instructions. -/
def run (w : ℕ) (p : Program) : ℕ → State → Option State
  | 0, s => some s
  | t + 1, s => (step w p s).bind (run w p t)

/-- The initial state on input `x`: program counter zero, all memory
cells zero, the input word on the input tape, the output tape empty. -/
def initState (x : List ℕ) : State where
  pc := 0
  mem := fun _ => 0
  inp := x
  out := []

/-- Started on input `x` at word length `w`, the machine executes
exactly `t` instructions and then halts, having written the word `y` to
its output tape. -/
def RunsTo (w : ℕ) (p : Program) (x y : List ℕ) (t : ℕ) : Prop :=
  ∃ s : State, run w p t (initState x) = some s ∧ step w p s = none ∧ s.out = y

end Lax13.Ram


namespace D5.S3.Arith.Miller.WordPower

open Lax13.Ram

/-- Modular-power code, with the continuation starting at instruction twenty. -/
def code : Program := [
  .jzero 2 20, .and 7 2 0, .jzero 7 14,
  .mul 3 3 4, .div 5 3 1, .mul 5 5 1, .sub 3 3 5,
  .mul 4 4 4, .div 5 4 1, .mul 5 5 1, .sub 4 4 5,
  .div 2 2 6, .jump 7]

private def cost (e : ℕ) : ℕ := 9 * e.size + 4 * e.bits.count true

def Ready (n e y x : ℕ) (s : State) : Prop :=
  s.pc = 7 ∧ s.mem 0 = 1 ∧ s.mem 1 = n ∧ s.mem 2 = e ∧
    s.mem 3 = y ∧ s.mem 4 = x ∧ s.mem 6 = 2

/-- The block preserves tapes and every cell outside its five scratch registers. -/
def Frame (s f : State) : Prop :=
  f.inp = s.inp ∧ f.out = s.out ∧
    ∀ i, i ≠ 2 → i ≠ 3 → i ≠ 4 → i ≠ 5 → i ≠ 7 → f.mem i = s.mem i

private theorem run_add (w : ℕ) (p : Program) (a b : ℕ) (s : State) :
    run w p (a + b) s = (run w p a s).bind (run w p b) := by
  induction a generalizing s with
  | zero => rfl
  | succ a ih => simp only [Nat.succ_add, run, ih, Option.bind_assoc]

private theorem round (prefix tail : Program) (hp : prefix.length = 7) (w n e y x : ℕ) (s : State) (b : Bool)
    (hn : 2 ≤ n) (hwidth : n * n ≤ 2 ^ w) (haddr : 8 ≤ 2 ^ w)
    (he : e < 2 ^ w) (hy : y < n) (hx : x < n)
    (hz : e ≠ 0) (hbit : e % 2 = b.toNat) (hs : Ready n e y x s) :
    ∃ s', run w (prefix ++ code ++ tail) (if b then 13 else 9) s = some s' ∧
      Ready n (e / 2) (if b then y * x % n else y) (x * x % n) s' ∧
      Frame s s' := by
  rcases hs with ⟨hpc, hzero, hone, htwo, hthree, hfour, hsix⟩
  have hnfit : n < 2 ^ w := by nlinarith
  have hxy : y * x < 2 ^ w := by
    have := Nat.mul_le_mul (Nat.succ_le_of_lt hy) (Nat.succ_le_of_lt hx)
    nlinarith
  have hxx : x * x < 2 ^ w := by
    have := Nat.mul_le_mul (Nat.succ_le_of_lt hx) (Nat.succ_le_of_lt hx)
    nlinarith
  have hxyq : y * x / n * n < 2 ^ w :=
    lt_of_le_of_lt (Nat.div_mul_le_self _ _) hxy
  have hxxq : x * x / n * n < 2 ^ w :=
    lt_of_le_of_lt (Nat.div_mul_le_self _ _) hxx
  have hxydiv : y * x / n < 2 ^ w :=
    lt_of_le_of_lt (Nat.div_le_self _ _) hxy
  have hxxdiv : x * x / n < 2 ^ w :=
    lt_of_le_of_lt (Nat.div_le_self _ _) hxx
  have hexp : e / 2 < 2 ^ w := lt_of_le_of_lt (Nat.div_le_self _ _) he
  have hyfit : y < 2 ^ w := lt_trans hy hnfit
  have hxfit : x < 2 ^ w := lt_trans hx hnfit
  have hxyr : y * x % n < 2 ^ w := lt_trans (Nat.mod_lt _ (by omega)) hnfit
  have hxxr : x * x % n < 2 ^ w := lt_trans (Nat.mod_lt _ (by omega)) hnfit
  have idx (i : ℕ) (hi : i < 8) : i % 2 ^ w = i := Nat.mod_eq_of_lt (by omega)
  have hrem (a : ℕ) : a - a / n * n = a % n := by
    have : a % n + a / n * n = a := by
      simpa [Nat.mul_comm] using Nat.mod_add_div a n
    omega
  cases b <;>
    simp_all [run, step, code, List.getElem?_append, hp, Instr.effect, setCell, Ready, Frame,
      idx 0, idx 1, idx 2, idx 3, idx 4, idx 5, idx 6, idx 7,
      Nat.mod_eq_of_lt, Nat.and_one_is_mod, hrem]

private theorem loop (e : ℕ) :
    ∀ (prefix tail : Program), prefix.length = 7 → ∀ (w n y x : ℕ) (s : State),
      2 ≤ n → n * n ≤ 2 ^ w → 8 ≤ 2 ^ w → e < 2 ^ w →
      y < n → x < n → Ready n e y x s →
      ∃ f, run w (prefix ++ code ++ tail) (cost e + 1) s = some f ∧
        f.pc = 20 ∧ f.mem 2 = 0 ∧ f.mem 3 = y * x ^ e % n ∧ Frame s f := by
  induction e using Nat.binaryRec' with
  | zero =>
    intro prefix tail hp w n y x s hn hwidth haddr he hy hx hs
    rcases hs with ⟨hpc, hzero, hone, htwo, hthree, hfour, hsix⟩
    have hyfit : y < 2 ^ w := by nlinarith
    have idx (i : ℕ) (hi : i < 8) : i % 2 ^ w = i := Nat.mod_eq_of_lt (by omega)
    simp [cost, run, step, code, List.getElem?_append, hp, Instr.effect, setCell, hpc, htwo, Frame,
      hthree, idx 2 (by omega), idx 3 (by omega), Nat.mod_eq_of_lt hyfit,
      Nat.mod_eq_of_lt hy]
  | bit b e hb ih =>
    intro prefix tail hp w n y x s hn hwidth haddr he hy hx hs
    have hz : Nat.bit b e ≠ 0 := Nat.bit_ne_zero_iff.mpr hb
    obtain ⟨s', hround, hready, hframe⟩ := round prefix tail hp w n (Nat.bit b e) y x s b hn
      hwidth haddr he hy hx hz (Nat.bit_mod_two b e) hs
    have hhalf : Nat.bit b e / 2 = e := Nat.bit_div_two b e
    rw [hhalf] at hready
    have hefit : e < 2 ^ w := by
      have := Nat.div_le_self (Nat.bit b e) 2
      omega
    have hy' : (if b then y * x % n else y) < n := by
      cases b with
      | false => exact hy
      | true => exact Nat.mod_lt _ (by omega)
    have hx' : x * x % n < n := Nat.mod_lt _ (by omega)
    obtain ⟨f, hf, hpc, hezero, hfval, hfFrame⟩ :=
      ih prefix tail hp w n _ _ s' hn hwidth haddr hefit hy' hx' hready
    have hcost : cost (Nat.bit b e) = (if b then 13 else 9) + cost e := by
      cases b <;> simp [cost, Nat.size_bit hz, Nat.bits_append_bit e _ hb] <;> omega
    refine ⟨f, ?_, hpc, hezero, ?_, ?_⟩
    · rw [hcost, Nat.add_assoc, run_add, hround]
      exact hf
    · rw [hfval]
      cases b <;>
        simp [Nat.bit_val, pow_add, pow_mul, pow_two, Nat.mul_mod, Nat.pow_mod,
          Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    · rcases hframe with ⟨hinp, hout, hmem⟩
      rcases hfFrame with ⟨hinp', hout', hmem'⟩
      exact ⟨hinp'.trans hinp, hout'.trans hout,
        fun i h2 h3 h4 h5 h7 => (hmem' i h2 h3 h4 h5 h7).trans (hmem i h2 h3 h4 h5 h7)⟩

/-- The power block reaches any continuation with its exact cost and preserved caller frame. -/
theorem block_runs (prefix tail : Program) (hp : prefix.length = 7) (w n e y x : ℕ) (s : State)
    (hn : 2 ≤ n) (he : e < 2 ^ w) (hy : y < n) (hx : x < n)
    (hw : 2 * n.size ≤ w) (hs : Ready n e y x s) :
    ∃ f, run w (prefix ++ code ++ tail) (9 * e.size + 4 * e.bits.count true + 1) s = some f ∧
      f.pc = 20 ∧ f.mem 2 = 0 ∧ f.mem 3 = y * x ^ e % n ∧ Frame s f := by
  have hsize : 2 ≤ n.size := by
    have := Nat.lt_size.mpr (show 2 ^ 1 ≤ n by simpa using hn)
    omega
  have haddr : 8 ≤ 2 ^ w := by
    have : 4 ≤ w := by omega
    have := Nat.pow_le_pow_right (n := 2) (by omega : 1 ≤ 2) this
    norm_num at this ⊢
    omega
  have hwidth : n * n ≤ 2 ^ w := by
    calc
      n * n ≤ 2 ^ n.size * 2 ^ n.size := Nat.mul_le_mul
        (Nat.le_of_lt (Nat.lt_size_self n)) (Nat.le_of_lt (Nat.lt_size_self n))
      _ = 2 ^ (2 * n.size) := by rw [two_mul, pow_add]
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hw
  exact loop e prefix tail hp w n y x s hn hwidth haddr he hy hx hs

end D5.S3.Arith.Miller.WordPower
