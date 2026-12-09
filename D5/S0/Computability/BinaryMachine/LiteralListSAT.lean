/- GID: D5/S0/Computability/BinaryMachine/LiteralListSAT
   generality: G
   mirror-B: D5/B/S0/Computability/BinaryMachine/LiteralListSAT
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The original unary-indexed SAT word language, its semantics and its list codec. -/
module

/- Licensed content from RBarish-UTokyo/NPCompleteness-Lean4, Complexity/SAT.lean,
revision 3e603e795b44fedcf7d6dd65b7d1e30547ead925. Apache-2.0. The selected
declarations are unchanged. Unary serialization is imported from the existing port.
See docs/reports/licenses/RBarishBinaryMachine.md and RBarishBinaryMachine-LICENSE.txt. -/
public import D5.S0.Computability.BinaryMachine.UnaryWords

@[expose] public section
namespace Complexity.SAT

/-- A truth assignment to the variables `x 0, x 1, x 2, …`. -/
abbrev Assignment := Nat → Bool

/-- The literal `x var` if `positive`, and its negation `¬ x var` otherwise. -/
structure Literal where
  var : Nat
  positive : Bool
deriving DecidableEq, Repr

/-- A clause: the disjunction of its literals. -/
abbrev Clause := List Literal

/-- A CNF formula: the conjunction of its clauses. -/
abbrev CNF := List Clause

/-- The truth value of a literal under `a`. -/
def evalLiteral (a : Assignment) (l : Literal) : Bool :=
  if l.positive then a l.var else !(a l.var)

/-- The truth value of a clause (the empty clause is false). -/
def evalClause (a : Assignment) (c : Clause) : Bool :=
  c.any (evalLiteral a)

/-- The truth value of a formula (the empty formula is true). -/
def evalCNF (a : Assignment) (f : CNF) : Bool :=
  f.all (evalClause a)

/-- Some assignment makes `f` true. -/
def Satisfiable (f : CNF) : Prop :=
  ∃ a, evalCNF a f = true

/-- Concatenate the codes of the elements of a list. -/
def writeValues {α : Type} (enc : α → Word) : List α → Word
  | [] => []
  | x :: xs => enc x ++ writeValues enc xs

/-- Parse exactly `n` values one after the other. -/
def readMany {α : Type} (parse : Parser α) : Nat → Parser (List α)
  | 0, rest => some ([], rest)
  | n + 1, input => do
      let (x, rest) ← parse input
      let (xs, tail) ← readMany parse n rest
      pure (x :: xs, tail)

theorem readMany_writeValues {α : Type} (parse : Parser α) (enc : α → Word)
    (h : ∀ x rest, parse (enc x ++ rest) = some (x, rest))
    (xs : List α) (rest : Word) :
    readMany parse xs.length (writeValues enc xs ++ rest) = some (xs, rest) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp [writeValues, readMany, List.append_assoc, h, ih]

/-- The code of a list: its length in unary, then the codes of its elements. -/
def writeList {α : Type} (enc : α → Word) (xs : List α) : Word :=
  writeNat xs.length ++ writeValues enc xs

/-- Parse a list, as written by `writeList`. -/
def readList {α : Type} (parse : Parser α) : Parser (List α) := fun input => do
  let (n, rest) ← readNat input
  readMany parse n rest

theorem readList_writeList {α : Type} (parse : Parser α) (enc : α → Word)
    (h : ∀ x rest, parse (enc x ++ rest) = some (x, rest))
    (xs : List α) (rest : Word) :
    readList parse (writeList enc xs ++ rest) = some (xs, rest) := by
  simp [readList, writeList, List.append_assoc, readMany_writeValues parse enc h]

/-- The code of a literal: its sign bit (`true` if positive), then its index in unary. -/
def encodeLiteral (l : Literal) : Word :=
  l.positive :: writeNat l.var

/-- Parse a literal, as written by `encodeLiteral`. -/
def readLiteral : Parser Literal
  | [] => none
  | sign :: rest => do
      let (v, tail) ← readNat rest
      pure (⟨v, sign⟩, tail)

@[simp] theorem readLiteral_encodeLiteral (l : Literal) (rest : Word) :
    readLiteral (encodeLiteral l ++ rest) = some (l, rest) := by
  cases l
  simp [encodeLiteral, readLiteral]

/-- The code of a clause: the list of its literals. -/
def encodeClause : Clause → Word := writeList encodeLiteral

/-- Parse a clause, as written by `encodeClause`. -/
def readClause : Parser Clause := readList readLiteral

@[simp] theorem readClause_encodeClause (c : Clause) (rest : Word) :
    readClause (encodeClause c ++ rest) = some (c, rest) :=
  readList_writeList readLiteral encodeLiteral readLiteral_encodeLiteral c rest

/-- The code of a CNF formula: the list of its clauses. -/
def encode : CNF → Word := writeList encodeClause

/-- Parse a formula, as written by `encode`. -/
def readCNF : Parser CNF := readList readClause

@[simp] theorem readCNF_encode (f : CNF) (rest : Word) :
    readCNF (encode f ++ rest) = some (f, rest) :=
  readList_writeList readClause encodeClause readClause_encodeClause f rest

/-- Decode a whole word as a formula: `none` unless the word is exactly the code
`encode f` of a formula `f`, in which case the result is `some f`. -/
def decode (input : Word) : Option CNF :=
  match readCNF input with
  | some (f, []) => some f
  | _ => none

@[simp] theorem decode_encode (f : CNF) : decode (encode f) = some f := by
  have h := readCNF_encode f []
  simp only [List.append_nil] at h
  simp [decode, h]

/-- SAT: the words `encode f` with `f` satisfiable (no other word is in SAT). -/
def SAT (input : Word) : Prop :=
  ∃ f, encode f = input ∧ Satisfiable f

end Complexity.SAT
