/- GID: D5/S0/Computability/BinaryMachine/StackThreeSATLiteral
   generality: G
   mirror-B: none(waiver:covered-by-foucaud-rational-threshold-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Licensed Cook–Levin and 3-SAT hardness supply. -/

module

/-
Licensed content port from RBarish-UTokyo/NPCompleteness-Lean4,
immutable revision 3e603e795b44fedcf7d6dd65b7d1e30547ead925, Complexity/StackThreeSAT.lean.
Apache-2.0. See docs/reports/licenses/RBarishBinaryMachine.md and
RBarishBinaryMachine-LICENSE.txt. Retained proof bodies are preserved.
-/

public import D5.S0.Computability.BinaryMachine.StackParse
public import D5.S0.Computability.BinaryMachine.StackTableauArithmetic
public import D5.S0.Computability.BinaryMachine.ChainThreeSAT
import Lean.Elab.Tactic.Omega

/-! Literal parsing, emission, and finite register invariants for the 3-SAT transducer. -/
@[expose] public section
namespace Complexity.StackThreeSAT
open StackMachine (Registers set)
open StackProgram StackWords StackParse StackTableauArithmetic
open SAT

/-- Prepend a fixed compile-time word, using one literal push per bit. -/
def prependWord {k : Nat} (output : Fin (k + 1)) (word : Word) :
    Program k (Fin (word.length + 1)) where
  start := ⟨word.length, by omega⟩
  code q := if h : q.val = 0 then .halt true else
    .push output word[q.val - 1] (⟨q.val - 1, by have := q.isLt; omega⟩)

def prependWordEncoding (word : Word) : Encoding (Fin (word.length + 1)) :=
  Encoding.fin word.length

theorem exec_prependWord_aux {k : Nat} (output : Fin (k + 1)) (word : Word)
    (n : Nat) (hn : n ≤ word.length) (r : Registers k) :
    Exec (prependWord output word) ⟨n, by omega⟩ r (n + 1)
      (true, set r output (word.take n ++ r output)) := by
  induction n generalizing r with
  | zero =>
    simpa [set_unchanged] using (Exec.halt (p := prependWord output word)
      (q := (0 : Fin (word.length + 1))) (r := r) (by simp [StackProgram.step, prependWord]))
  | succ n ih =>
    have hlt : n < word.length := by omega
    let r' := set r output (word[n] :: r output)
    have he := ih (by omega) r'
    have hs : StackProgram.step (prependWord output word) ⟨n + 1, by omega⟩ r =
        .inr (⟨n, by omega⟩, r') := by
      simp [StackProgram.step, prependWord, r']
    have h := Exec.next hs he
    have ho : set r' output (word.take n ++ r' output) =
        set r output (word.take (n + 1) ++ r output) := by
      rw [List.take_succ_eq_append_getElem hlt]
      simp only [r', StackMachine.set_same, set_overwrite, List.append_assoc, List.singleton_append]
    simpa only [ho, Nat.add_assoc] using h

theorem exec_prependWord {k : Nat} (output : Fin (k + 1)) (word : Word)
    (r : Registers k) :
    Exec (prependWord output word) (prependWord output word).start r (word.length + 1)
      (true, set r output (word ++ r output)) := by
  simpa [prependWord, List.take_length] using exec_prependWord_aux output word
    word.length (Nat.le_refl _) r

/-- A fixed unary header uses width+2 genuine instructions. -/
def prependHeader {k : Nat} (output : Fin (k + 1)) (width : Nat) :=
  prependWord output (writeNat width)

theorem exec_prependHeader {k : Nat} (output : Fin (k + 1)) (width : Nat)
    (r : Registers k) :
    Exec (prependHeader output width) (prependHeader output width).start r (width + 2)
      (true, set r output (writeNat width ++ r output)) := by
  simpa [prependHeader, SATBounds.writeNat_length, Nat.add_assoc] using
    exec_prependWord output (writeNat width) r

abbrev ReadLiteralLabel := Sum Unit (Sum Unit
  (Sum (Sum Bool (Sum (Sum Bool (Fin 4)) PrependLiteralLabel))
       (Sum Bool (Sum (Sum Bool (Fin 4)) PrependLiteralLabel))))

/-- Consume a literal with known sign; reject a missing variable-index terminator. -/
def readLiteralSign {k : Nat} (source varReg output scratch : Fin (k + 1))
    (sign : Bool) :=
  seq (pop source) (seq (readUnary source varReg)
    (prependLiteral varReg output scratch sign))

def readLiteralSignEncoding :=
  Encoding.bool.sum (readUnaryEncoding.sum prependLiteralEncoding)

/-- Read and prepend one literal. Parsing failure is an actual rejecting halt. -/
def copyLiteral {k : Nat} (source varReg output scratch : Fin (k + 1)) :=
  peekCase source (stop k false)
    (readLiteralSign source varReg output scratch false)
    (readLiteralSign source varReg output scratch true)

def copyLiteralEncoding : Encoding ReadLiteralLabel :=
  Encoding.unit.sum (Encoding.unit.sum (readLiteralSignEncoding.sum readLiteralSignEncoding))

structure LiteralValid {k : Nat} (source varReg output scratch : Fin (k + 1)) : Prop where
  sv : source ≠ varReg
  so : source ≠ output
  ss : source ≠ scratch
  vo : varReg ≠ output
  vs : varReg ≠ scratch
  os : output ≠ scratch

def literalFinish {k : Nat} (source varReg output : Fin (k + 1))
    (r : Registers k) (l : Literal) (rest : Word) : Registers k :=
  set (set (set r source rest) varReg (List.replicate l.var true)) output
    (encodeLiteral l ++ r output)

theorem readLiteralSign_success {k : Nat} (source varReg output scratch : Fin (k + 1))
    (hv : LiteralValid source varReg output scratch) (r : Registers k)
    (hs : r scratch = []) (sign : Bool) (n : Nat) (rest : Word)
    (hi : r source = sign :: (writeNat n ++ rest)) :
    Exec (readLiteralSign source varReg output scratch sign)
      (readLiteralSign source varReg output scratch sign).start r
      ((r varReg).length + 7 * n + 14)
      (true, literalFinish source varReg output r ⟨n, sign⟩ rest) := by
  let r₀ := set r source (writeNat n ++ rest)
  let r₁ := set (set r₀ source rest) varReg (List.replicate n true)
  have hp : Exec (pop source) false r 2 (true, r₀) := by
    simpa [hi, r₀] using exec_pop source r
  have hparse := exec_readUnary_encoded source varReg hv.sv n rest r₀ (by simp [r₀])
  have hscratch : r₁ scratch = [] := by simp [r₁, r₀, Ne.symm hv.vs, Ne.symm hv.ss, hs]
  have hemit := exec_prependLiteral varReg output scratch hv.vo hv.vs hv.os sign r₁ hscratch
  have he := exec_seq (pop source)
    (seq (readUnary source varReg) (prependLiteral varReg output scratch sign)) hp
    (exec_seq (readUnary source varReg) (prependLiteral varReg output scratch sign) hparse hemit)
  have hcost : 2 + ((r₀ varReg).length + 2 * n + 4 +
      (5 * (r₁ varReg).length + 8)) = (r varReg).length + 7 * n + 14 := by
    simp [r₀, r₁, Ne.symm hv.sv]
    omega
  rw [hcost] at he
  simpa [readLiteralSign, seq, pop, literalFinish, r₁, r₀, Ne.symm hv.vo,
    Ne.symm hv.so, set_overwrite] using he

theorem copyLiteral_success {k : Nat} (source varReg output scratch : Fin (k + 1))
    (hv : LiteralValid source varReg output scratch) (r : Registers k)
    (hs : r scratch = []) (l : Literal) (rest : Word)
    (hi : readLiteral (r source) = some (l, rest)) :
    Exec (copyLiteral source varReg output scratch)
      (copyLiteral source varReg output scratch).start r
      ((r varReg).length + 7 * l.var + 15)
      (true, literalFinish source varReg output r l rest) := by
  have hi' := Complexity.SAT.readLiteral_eq_some hi
  cases l with
  | mk n sign =>
    have hh := readLiteralSign_success source varReg output scratch hv r hs sign n rest hi'
    cases sign with
    | false =>
      simpa [copyLiteral, peekCase, Nat.add_assoc] using
        exec_peekCase_zero source (stop k false)
          (readLiteralSign source varReg output scratch false)
          (readLiteralSign source varReg output scratch true) hi' hh
    | true =>
      simpa [copyLiteral, peekCase, Nat.add_assoc] using
        exec_peekCase_one source (stop k false)
          (readLiteralSign source varReg output scratch false)
          (readLiteralSign source varReg output scratch true) hi' hh


theorem copyLiteral_failure {k : Nat} (source varReg output scratch : Fin (k + 1))
    (hv : LiteralValid source varReg output scratch) (r : Registers k)
    (hi : readLiteral (r source) = none) :
    ∃ t out, t ≤ (r varReg).length + 2 * (r source).length + 7 ∧
      Exec (copyLiteral source varReg output scratch)
        (copyLiteral source varReg output scratch).start r t (false, out) := by
  cases hr : r source with
  | nil =>
    refine ⟨2, r, by omega, ?_⟩
    exact exec_peekCase_empty source (stop k false)
      (readLiteralSign source varReg output scratch false)
      (readLiteralSign source varReg output scratch true) hr (exec_stop k false r)
  | cons sign rest =>
    have hp : readNat rest = none := by
      cases hh : readNat rest with
      | none => rfl
      | some value => cases value; simp [readLiteral, hr, hh] at hi
    let r₀ := set r source rest
    let result := set (set r₀ source []) varReg (List.replicate rest.length true)
    have hparse : Exec (readUnary source varReg) (readUnary source varReg).start r₀
        ((r₀ varReg).length + 2 * rest.length + 4) (false, result) :=
      exec_readUnary_malformed source varReg hv.sv rest.length r₀
        (by simpa only [r₀, StackMachine.set_same] using readNat_none_eq hp)
    have hrest := exec_seq_failure (readUnary source varReg)
      (prependLiteral varReg output scratch sign) hparse
    have hpop : Exec (pop source) false r 2 (true, r₀) := by
      simpa [r₀, hr] using exec_pop source r
    have hbody := exec_seq (pop source)
      (seq (readUnary source varReg) (prependLiteral varReg output scratch sign)) hpop hrest
    have hbody' : Exec (readLiteralSign source varReg output scratch sign)
        (readLiteralSign source varReg output scratch sign).start r
        ((r varReg).length + 2 * rest.length + 6) (false, result) := by
      have ht : 2 + ((r₀ varReg).length + 2 * rest.length + 4) =
          (r varReg).length + 2 * rest.length + 6 := by
        simp [r₀, Ne.symm hv.sv]
        omega
      rw [ht] at hbody
      exact hbody
    refine ⟨(r varReg).length + 2 * rest.length + 7, result, by simp; omega, ?_⟩
    cases sign with
    | false =>
      simpa [copyLiteral, peekCase, Nat.add_assoc] using
        exec_peekCase_zero source (stop k false)
          (readLiteralSign source varReg output scratch false)
          (readLiteralSign source varReg output scratch true) hr hbody'
    | true =>
      simpa [copyLiteral, peekCase, Nat.add_assoc] using
        exec_peekCase_one source (stop k false)
          (readLiteralSign source varReg output scratch false)
          (readLiteralSign source varReg output scratch true) hr hbody'

abbrev Reg := Fin 8
def input : Reg := 0
def fresh : Reg := 1
def outer : Reg := 2
def inner : Reg := 3
def work : Reg := 4
def scratch : Reg := 5
def output : Reg := 6
def count : Reg := 7

abbrev ChainLiteralLabel := Sum PrependLiteralLabel
  (Sum ReadLiteralLabel (Sum Bool (Sum PrependLiteralLabel (Sum (Fin 5) Bool))))

/-- One original literal produces the implication clause
`z_(i+1) ∨ literal ∨ ¬z_i`, then increments the output-clause count. -/
def chainLiteral : Program 7 ChainLiteralLabel :=
  seq (prependLiteral fresh output scratch false)
    (seq (copyLiteral input work output scratch)
      (seq (increment fresh)
        (seq (prependLiteral fresh output scratch true)
          (seq (prependHeader output 3) (increment count)))))

def chainLiteralEncoding : Encoding ChainLiteralLabel :=
  prependLiteralEncoding.sum (copyLiteralEncoding.sum (Encoding.bool.sum
    (prependLiteralEncoding.sum ((Encoding.fin 4).sum Encoding.bool))))

abbrev implicationClause := ChainThreeSAT.implicationClause

def chainLiteralFinish (r : Registers 7) (l : Literal) (rest : Word) : Registers 7 :=
  set (set (set (set (set r input rest) work (List.replicate l.var true))
    fresh (true :: r fresh)) output
    (encodeClause (implicationClause (r fresh).length l) ++ r output))
    count (true :: r count)

theorem chainLiteral_success (r : Registers 7) (hs : r scratch = [])
    (l : Literal) (rest : Word) (hp : readLiteral (r input) = some (l, rest)) :
    Exec chainLiteral chainLiteral.start r
      ((r work).length + 7 * l.var + 10 * (r fresh).length + 45)
      (true, chainLiteralFinish r l rest) := by
  let r₀ := set r output (encodeLiteral ⟨(r fresh).length, false⟩ ++ r output)
  let r₁ := literalFinish input work output r₀ l rest
  let r₂ := set r₁ fresh (true :: r₁ fresh)
  let r₃ := set r₂ output (encodeLiteral ⟨(r₂ fresh).length, true⟩ ++ r₂ output)
  let r₄ := set r₃ output (writeNat 3 ++ r₃ output)
  have h₀ := exec_prependLiteral fresh output scratch (by decide) (by decide)
    (by decide) false r hs
  have hs₀ : r₀ scratch = [] := by simpa [r₀, scratch, output] using hs
  have hp₀ : readLiteral (r₀ input) = some (l, rest) := by simpa [r₀, input, output] using hp
  have hv : LiteralValid input work output scratch := by constructor <;> decide
  have h₁ := copyLiteral_success input work output scratch hv r₀ hs₀ l rest hp₀
  have h₂ := exec_push fresh true r₁
  have hs₂ : r₂ scratch = [] := by
    simpa [r₂, r₁, r₀, literalFinish, scratch, input, work, output, fresh] using hs
  have h₃ := exec_prependLiteral fresh output scratch (by decide) (by decide)
    (by decide) true r₂ hs₂
  have h₄ := exec_prependHeader output 3 r₃
  have h₅ := exec_push count true r₄
  have he := exec_seq (prependLiteral fresh output scratch false)
    (seq (copyLiteral input work output scratch)
      (seq (increment fresh) (seq (prependLiteral fresh output scratch true)
        (seq (prependHeader output 3) (increment count))))) h₀
    (exec_seq (copyLiteral input work output scratch)
      (seq (increment fresh) (seq (prependLiteral fresh output scratch true)
        (seq (prependHeader output 3) (increment count)))) h₁
      (exec_seq (increment fresh)
        (seq (prependLiteral fresh output scratch true)
          (seq (prependHeader output 3) (increment count))) h₂
        (exec_seq (prependLiteral fresh output scratch true)
          (seq (prependHeader output 3) (increment count)) h₃
          (exec_seq (prependHeader output 3) (increment count) h₄ h₅))))
  have htime : 5 * (r fresh).length + 8 +
      ((r₀ work).length + 7 * l.var + 15 +
        (2 + (5 * (r₂ fresh).length + 8 + (3 + 2 + 2)))) =
      (r work).length + 7 * l.var + 10 * (r fresh).length + 45 := by
    simp [r₂, r₁, r₀, literalFinish, fresh, input, work, output, Nat.mul_add]
    omega
  rw [htime] at he
  have hout : set r₄ count (true :: r₄ count) = chainLiteralFinish r l rest := by
    funext a
    by_cases hc : a = count
    · subst a
      simp [r₄, r₃, r₂, r₁, r₀, chainLiteralFinish, literalFinish, count, output,
        fresh, input, work]
    · by_cases ho : a = output
      · subst a
        simp [r₄, r₃, r₂, r₁, r₀, chainLiteralFinish, literalFinish, implicationClause, ChainThreeSAT.implicationClause,
          encodeClause, writeList, writeValues, ThreeSAT.pos, ThreeSAT.neg,
          output, count, fresh, input, work, List.append_assoc]
      · by_cases hf : a = fresh
        · subst a
          simp [r₄, r₃, r₂, r₁, r₀, chainLiteralFinish, literalFinish,
            fresh, count, output, input, work]
        · by_cases hw : a = work
          · subst a
            simp [r₄, r₃, r₂, r₁, r₀, chainLiteralFinish, literalFinish,
              work, fresh, count, output, input]
          · by_cases hi : a = input
            · subst a
              simp [r₄, r₃, r₂, r₁, r₀, chainLiteralFinish, literalFinish,
                input, work, fresh, count, output]
            · simp [r₄, r₃, r₂, r₁, r₀, chainLiteralFinish, literalFinish,
                StackMachine.set, hc, ho, hf, hw, hi]
  rw [hout] at he
  exact he


theorem chainLiteral_failure (r : Registers 7)
    (hs : r scratch = []) (hp : readLiteral (r input) = none) :
    ∃ t out, t ≤ (r work).length + 2 * (r input).length + 5 * (r fresh).length + 15 ∧
      Exec chainLiteral chainLiteral.start r t (false, out) := by
  let r₀ := set r output (encodeLiteral ⟨(r fresh).length, false⟩ ++ r output)
  have h₀ := exec_prependLiteral fresh output scratch (by decide) (by decide)
    (by decide) false r hs
  have hp₀ : readLiteral (r₀ input) = none := by simpa [r₀, input, output] using hp
  have hv : LiteralValid input work output scratch := by constructor <;> decide
  obtain ⟨t, out, ht, he⟩ := copyLiteral_failure input work output scratch hv r₀ hp₀
  have hfailed := exec_seq_failure (copyLiteral input work output scratch)
    (seq (increment fresh) (seq (prependLiteral fresh output scratch true)
      (seq (prependHeader output 3) (increment count)))) he
  have h := exec_seq (prependLiteral fresh output scratch false)
    (seq (copyLiteral input work output scratch)
      (seq (increment fresh) (seq (prependLiteral fresh output scratch true)
        (seq (prependHeader output 3) (increment count))))) h₀ hfailed
  refine ⟨5 * (r fresh).length + 8 + t, out, ?_, h⟩
  simp only [r₀, StackMachine.set_other _ (by decide : work ≠ output),
    StackMachine.set_other _ (by decide : input ≠ output)] at ht
  omega

@[simp] theorem chainFinish_input (r : Registers 7) (l : Literal) (rest : Word) :
    chainLiteralFinish r l rest input = rest := by
  simp [chainLiteralFinish, input, work, fresh, output, count]

@[simp] theorem chainFinish_work (r : Registers 7) (l : Literal) (rest : Word) :
    chainLiteralFinish r l rest work = List.replicate l.var true := by
  simp [chainLiteralFinish, input, work, fresh, output, count]

@[simp] theorem chainFinish_fresh (r : Registers 7) (l : Literal) (rest : Word) :
    chainLiteralFinish r l rest fresh = true :: r fresh := by
  simp [chainLiteralFinish, input, work, fresh, output, count]

@[simp] theorem chainFinish_output (r : Registers 7) (l : Literal) (rest : Word) :
    chainLiteralFinish r l rest output =
      encodeClause (implicationClause (r fresh).length l) ++ r output := by
  simp [chainLiteralFinish, input, work, fresh, output, count]

@[simp] theorem chainFinish_count (r : Registers 7) (l : Literal) (rest : Word) :
    chainLiteralFinish r l rest count = true :: r count := by
  simp [chainLiteralFinish]

@[simp] theorem chainFinish_inner (r : Registers 7) (l : Literal) (rest : Word) :
    chainLiteralFinish r l rest inner = r inner := by
  simp [chainLiteralFinish, inner, input, work, fresh, output, count]

@[simp] theorem chainFinish_outer (r : Registers 7) (l : Literal) (rest : Word) :
    chainLiteralFinish r l rest outer = r outer := by
  simp [chainLiteralFinish, outer, input, work, fresh, output, count]

@[simp] theorem chainFinish_scratch (r : Registers 7) (l : Literal) (rest : Word) :
    chainLiteralFinish r l rest scratch = r scratch := by
  simp [chainLiteralFinish, scratch, input, work, fresh, output, count]

structure Bounded (bound : Nat) (r : Registers 7) : Prop where
  input_le : (r input).length ≤ bound
  work_le : (r work).length ≤ bound
  scratch_eq : r scratch = []

theorem Bounded.literal {bound : Nat} {r : Registers 7} (h : Bounded bound r)
    (l : Literal) (rest : Word) (hp : readLiteral (r input) = some (l, rest)) :
    Bounded bound (chainLiteralFinish r l rest) := by
  have he := congrArg List.length (Complexity.SAT.readLiteral_eq_some hp)
  simp only [List.length_append, SATBounds.encodeLiteral_length] at he
  have hin := h.input_le
  constructor
  · simp only [chainFinish_input]; omega
  · simp only [chainFinish_work, List.length_replicate]; omega
  · simpa using h.scratch_eq

theorem Bounded.set_inner {bound : Nat} {r : Registers 7} (h : Bounded bound r)
    (xs : Word) : Bounded bound (set r inner xs) := by
  constructor
  · simpa [input, inner] using h.input_le
  · simpa [work, inner] using h.work_le
  · simpa [scratch, inner] using h.scratch_eq

/-- High-level partial semantics for the exact finite loop body. -/
def literalStep (r : Registers 7) : Option (Registers 7) := do
  let (l, rest) ← readLiteral (r input)
  pure (chainLiteralFinish r l rest)

def literalsStep : Nat → Registers 7 → Option (Registers 7)
  | 0, r => some r
  | n + 1, r => do
      let next ← literalStep (set r inner (List.replicate n true))
      literalsStep n next

def Realizes (expected : Option (Registers 7)) (b : Bool) (r : Registers 7) : Prop :=
  match expected with
  | none => b = false
  | some q => b = true ∧ r = q

theorem chainLiteral_runs (bound capacity : Nat) (r : Registers 7)
    (hb : Bounded bound r) (hc : (r fresh).length ≤ capacity) :
    ∃ t b out, t ≤ 8 * bound + 10 * capacity + 45 ∧
      Exec chainLiteral chainLiteral.start r t (b, out) ∧
      Realizes (literalStep r) b out := by
  cases hp : readLiteral (r input) with
  | none =>
    obtain ⟨t, out, ht, he⟩ := chainLiteral_failure r hb.scratch_eq hp
    refine ⟨t, false, out, ?_, he, ?_⟩
    · have hwork := hb.work_le; have hin := hb.input_le
      omega
    · simp [Realizes, literalStep, hp]
  | some pair =>
    obtain ⟨l, rest⟩ := pair
    have hlen := congrArg List.length (Complexity.SAT.readLiteral_eq_some hp)
    simp only [List.length_append, SATBounds.encodeLiteral_length] at hlen
    refine ⟨(r work).length + 7 * l.var + 10 * (r fresh).length + 45,
      true, chainLiteralFinish r l rest, ?_, chainLiteral_success r hb.scratch_eq l rest hp, ?_⟩
    · have hwork := hb.work_le; have hin := hb.input_le
      omega
    · simp [Realizes, literalStep, hp]

theorem literals_runs (bound capacity n : Nat) (r : Registers 7)
    (hb : Bounded bound r) (hr : r inner = List.replicate n true)
    (hc : (r fresh).length + n ≤ capacity) :
    ∃ t b out, t ≤ n * (8 * bound + 10 * capacity + 46) + 2 ∧
      Exec (whileCounter inner chainLiteral) (.inl false) r t (b, out) ∧
      Realizes (literalsStep n r) b out ∧
      (b = true → Bounded bound out ∧ out inner = [] ∧
        (out fresh).length = (r fresh).length + n ∧ out outer = r outer) := by
  induction n generalizing r with
  | zero =>
    refine ⟨2, true, r, by simp, exec_whileCounter_done inner chainLiteral r (by simpa using hr), ?_, ?_⟩
    · simp [Realizes, literalsStep]
    · intro _; exact ⟨hb, by simpa using hr, by omega, rfl⟩
  | succ n ih =>
    let r₀ := set r inner (List.replicate n true)
    have hb₀ := hb.set_inner (List.replicate n true)
    have hf₀ : (r₀ fresh).length = (r fresh).length := by simp [r₀, fresh, inner]
    have hi₀ : r₀ input = r input := by simp [r₀, input, inner]
    have hcons : r inner = true :: List.replicate n true := by simpa [List.replicate_succ] using hr
    obtain ⟨t, b, mid, ht, he, hspec⟩ := chainLiteral_runs bound capacity r₀ hb₀ (by omega)
    cases hp : readLiteral (r input) with
    | none =>
      have hbf : b = false := by simpa [Realizes, literalStep, hi₀, hp] using hspec
      subst b
      refine ⟨t + 1, false, mid, ?_, exec_whileCounter_failure inner chainLiteral hcons he, ?_, by simp⟩
      · have hm := Nat.mul_le_mul_right (8 * bound + 10 * capacity + 46) (Nat.le_succ n)
        rw [Nat.succ_mul]
        omega
      · simp [Realizes, literalsStep, literalStep, hi₀, hp, r₀]
    | some pair =>
      obtain ⟨l, rest⟩ := pair
      have hspec' : b = true ∧ mid = chainLiteralFinish r₀ l rest := by
        simpa [Realizes, literalStep, hi₀, hp] using hspec
      obtain ⟨rfl, rfl⟩ := hspec'
      have hp₀ : readLiteral (r₀ input) = some (l, rest) := by simpa [hi₀] using hp
      have hbm := hb₀.literal l rest hp₀
      have hinner : chainLiteralFinish r₀ l rest inner = List.replicate n true := by simp [r₀]
      have hfm : (chainLiteralFinish r₀ l rest fresh).length = (r fresh).length + 1 := by
        simp [hf₀]
      obtain ⟨s, b, out, hs, he', hspec', hout⟩ := ih (chainLiteralFinish r₀ l rest)
        hbm hinner (by omega)
      refine ⟨t + s + 1, b, out, ?_, exec_whileCounter_next inner chainLiteral hcons he he', ?_, ?_⟩
      · rw [Nat.succ_mul]
        omega
      · simpa [Realizes, literalsStep, literalStep, hi₀, hp, r₀] using hspec'
      · intro htrue
        obtain ⟨hbo, hio, hfo, hoo⟩ := hout htrue
        refine ⟨hbo, hio, by omega, ?_⟩
        rw [chainFinish_outer] at hoo
        simpa [r₀, outer, inner] using hoo


abbrev UnitLabel := Sum PrependLiteralLabel (Sum (Fin 3) Bool)

def emitUnit (sign : Bool) : Program 7 UnitLabel :=
  seq (prependLiteral fresh output scratch sign)
    (seq (prependHeader output 1) (increment count))

def emitUnitEncoding : Encoding UnitLabel :=
  prependLiteralEncoding.sum ((Encoding.fin 2).sum Encoding.bool)

def unitFinish (r : Registers 7) (sign : Bool) : Registers 7 :=
  set (set r output (encodeClause [⟨(r fresh).length, sign⟩] ++ r output))
    count (true :: r count)

theorem emitUnit_runs (sign : Bool) (r : Registers 7) (hs : r scratch = []) :
    Exec (emitUnit sign) (emitUnit sign).start r (5 * (r fresh).length + 13)
      (true, unitFinish r sign) := by
  let r₀ := set r output (encodeLiteral ⟨(r fresh).length, sign⟩ ++ r output)
  let r₁ := set r₀ output (writeNat 1 ++ r₀ output)
  have h₀ := exec_prependLiteral fresh output scratch (by decide) (by decide) (by decide) sign r hs
  have h₁ := exec_prependHeader output 1 r₀
  have h₂ := exec_push count true r₁
  have he := exec_seq (prependLiteral fresh output scratch sign)
    (seq (prependHeader output 1) (increment count)) h₀
    (exec_seq (prependHeader output 1) (increment count) h₁ h₂)
  have ho : set r₁ count (true :: r₁ count) = unitFinish r sign := by
    simp [unitFinish, r₁, r₀, encodeClause, writeList, writeValues, count, output,
      set_overwrite, List.append_assoc]
  rw [ho] at he
  have ht : 5 * (r fresh).length + 8 + (1 + 2 + 2) =
      5 * (r fresh).length + 13 := by omega
  rw [ht] at he
  exact he

@[simp] theorem unitFinish_output (r : Registers 7) (sign : Bool) :
    unitFinish r sign output = encodeClause [⟨(r fresh).length, sign⟩] ++ r output := by
  simp [unitFinish, output, count]

@[simp] theorem unitFinish_count (r : Registers 7) (sign : Bool) :
    unitFinish r sign count = true :: r count := by simp [unitFinish]

theorem unitFinish_frame (r : Registers 7) (sign : Bool) (j : Reg)
    (ho : j ≠ output) (hc : j ≠ count) : unitFinish r sign j = r j := by
  simp [unitFinish, ho, hc]

@[simp] theorem unitFinish_input (r : Registers 7) (sign : Bool) :
    unitFinish r sign input = r input := unitFinish_frame r sign input (by decide) (by decide)
@[simp] theorem unitFinish_fresh (r : Registers 7) (sign : Bool) :
    unitFinish r sign fresh = r fresh := unitFinish_frame r sign fresh (by decide) (by decide)
@[simp] theorem unitFinish_outer (r : Registers 7) (sign : Bool) :
    unitFinish r sign outer = r outer := unitFinish_frame r sign outer (by decide) (by decide)
@[simp] theorem unitFinish_inner (r : Registers 7) (sign : Bool) :
    unitFinish r sign inner = r inner := unitFinish_frame r sign inner (by decide) (by decide)
@[simp] theorem unitFinish_work (r : Registers 7) (sign : Bool) :
    unitFinish r sign work = r work := unitFinish_frame r sign work (by decide) (by decide)
@[simp] theorem unitFinish_scratch (r : Registers 7) (sign : Bool) :
    unitFinish r sign scratch = r scratch := unitFinish_frame r sign scratch (by decide) (by decide)

theorem Bounded.unit {bound : Nat} {r : Registers 7} (h : Bounded bound r)
    (sign : Bool) : Bounded bound (unitFinish r sign) := by
  constructor
  · simpa using h.input_le
  · simpa using h.work_le
  · simpa using h.scratch_eq

theorem Bounded.unary {bound : Nat} {r : Registers 7} (h : Bounded bound r)
    (n : Nat) (rest : Word) (hp : readNat (r input) = some (n, rest)) :
    Bounded bound (set (set r input rest) inner (List.replicate n true)) := by
  have he := congrArg List.length (Complexity.SAT.readNat_eq_some hp)
  simp only [List.length_append, SATBounds.writeNat_length] at he
  have hin := h.input_le
  constructor
  · simp only [StackMachine.set_other _ (by decide : input ≠ inner), StackMachine.set_same]
    omega
  · simpa [work, input, inner] using h.work_le
  · simpa [scratch, input, inner] using h.scratch_eq

theorem Bounded.increment_fresh {bound : Nat} {r : Registers 7} (h : Bounded bound r) :
    Bounded bound (set r fresh (true :: r fresh)) := by
  constructor
  · simpa [input, fresh] using h.input_le
  · simpa [work, fresh] using h.work_le
  · simpa [scratch, fresh] using h.scratch_eq

end Complexity.StackThreeSAT
