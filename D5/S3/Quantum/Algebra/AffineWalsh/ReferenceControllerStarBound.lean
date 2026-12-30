/- GID: D5/S3/Quantum/Algebra/AffineWalsh/ReferenceControllerStarBound
   generality: I
   mirror-B: D5/B/S3/Quantum/Algebra/AffineWalsh/ReferenceControllerStarBound
   mirror-E: none(waiver:shared-whole-word-controller)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Quantum/Algebra/AffineWalsh/ReferenceControllerStarBound.claim; result=D5/S3/Quantum/Algebra/AffineWalsh/ReferenceControllerStarBound.result; claim=D5/S3/Quantum/Algebra/AffineWalsh/ReferenceControllerStarBound.claim
   digest: The two complete six-state instruction words need two distinct composition nodes. -/

import D5.S3.Quantum.Algebra.AffineWalsh.AxisRecoding

/-! A structural lower bound for a shared controller with whole-word exits. -/

namespace D5.S3.Quantum.Algebra.AffineWalsh.ReferenceControllerStarBound

open FiniteAffine AxisTermLocality
open D5.S0.Computability.WordNetwork (Word)

set_option autoImplicit false

private def zeroWord : Affine := constant (0, 0, 0)

private def selectAxis (p : Equiv.Perm (Fin 3)) (word : Affine) : Affine :=
  let pairs := fun i => axisPair (p i) word
  ⟨((pairs 0).1, (pairs 1).1, (pairs 2).1), ((pairs 0).2, (pairs 1).2, (pairs 2).2)⟩

private theorem axis_select (p : Equiv.Perm (Fin 3)) (word : Affine) (i : Fin 3) :
    axisPair i (selectAxis p word) = axisPair (p i) word := by
  fin_cases i <;> rfl

private theorem select_zero (p : Equiv.Perm (Fin 3)) :
    selectAxis p zeroWord = zeroWord := by
  have z (i : Fin 3) : axisPair i zeroWord = (0, 0) := by fin_cases i <;> rfl
  simp only [selectAxis, z]
  rfl

private theorem select_zero_iff (p : Equiv.Perm (Fin 3)) (word : Affine) :
    selectAxis p word = zeroWord ↔ word = zeroWord := by
  constructor
  · intro h
    have onAxis (i : Fin 3) : axisPair i word = axisPair i zeroWord := by
      have e := congrArg (axisPair (p.symm i)) h
      rw [← select_zero p, axis_select, axis_select, Equiv.apply_symm_apply] at e
      exact e
    rcases word with ⟨⟨a, b, c⟩, ⟨d, e, f⟩⟩
    have h0 := onAxis 0
    have h1 := onAxis 1
    have h2 := onAxis 2
    change (a, d) = (0, 0) at h0
    change (b, e) = (0, 0) at h1
    change (c, f) = (0, 0) at h2
    rcases Prod.mk.inj h0 with ⟨rfl, rfl⟩
    rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
    rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
    rfl
  · rintro rfl
    exact select_zero p

/-- These are the only postprocessing gates. Both return a whole word. -/
inductive Unary where
  | swap
  | permute (axes : Equiv.Perm (Fin 3))

def Unary.eval : Unary → Affine → Affine
  | .swap => HalfwordControl.swap
  | .permute axes => selectAxis axes

private theorem Unary.eval_zero_iff (gate : Unary) (word : Affine) :
    gate.eval word = zeroWord ↔ word = zeroWord := by
  cases gate with
  | swap =>
    constructor
    · intro e
      exact congrArg HalfwordControl.swap e
    · rintro rfl
      rfl
  | permute axes => exact select_zero_iff axes word

/-- A node may reuse any preceding node number, including one used
elsewhere. A literal is fixed at wiring time. -/
inductive Gate (earlier : Nat) where
  | state
  | symbol
  | literal (word : Affine)
  | unary (op : Unary) (input : Fin earlier)
  | star (left right : Fin earlier)

def Gate.eval {n : Nat} (q s : Affine) (earlier : Fin n → Affine) : Gate n → Affine
  | .state => q
  | .symbol => s
  | .literal word => word
  | .unary op input => op.eval (earlier input)
  | .star left right => comp (earlier left) (earlier right)

def Gate.starCount {n : Nat} : Gate n → Nat
  | .star _ _ => 1
  | _ => 0

/-- A DAG in topological order. Two output indices may share arbitrarily
many predecessors. A counted composition is an actual node index. -/
inductive Circuit : Nat → Type where
  | empty : Circuit 0
  | snoc {n : Nat} (earlier : Circuit n) (gate : Gate n) : Circuit (n + 1)

def Circuit.eval {n : Nat} (q s : Affine) : Circuit n → Fin n → Affine
  | .empty => Fin.elim0
  | .snoc earlier gate =>
    let values := earlier.eval q s
    Fin.snoc values (gate.eval q s values)

def Circuit.starCount {n : Nat} : Circuit n → Nat
  | .empty => 0
  | .snoc earlier gate => earlier.starCount + gate.starCount

private def DependsOn {α : Type} (input readout : α → Affine) : Prop :=
  ∀ x y, input x = input y → readout x = readout y

private def SameZeros {α : Type} (source readout : α → Affine) : Prop :=
  ∀ x, readout x = zeroWord ↔ source x = zeroWord

private def HasOrigin {α : Type} (q s source readout : α → Affine) (count : Nat) : Prop :=
  DependsOn q readout ∨ DependsOn s readout ∨ (0 < count ∧ SameZeros source readout)

private theorem HasOrigin.unary {α : Type} {q s source readout : α → Affine} {count : Nat}
    (h : HasOrigin q s source readout count) (op : Unary) :
    HasOrigin q s source (fun x => op.eval (readout x)) count := by
  rcases h with qOnly | sOnly | ⟨hcount, zeros⟩
  · exact Or.inl fun x y agree => congrArg op.eval (qOnly x y agree)
  · exact Or.inr (Or.inl fun x y agree => congrArg op.eval (sOnly x y agree))
  · exact Or.inr (Or.inr ⟨hcount, fun x => (op.eval_zero_iff (readout x)).trans (zeros x)⟩)

private theorem Circuit.origins {α : Type} {n : Nat} (c : Circuit n)
    (q s : α → Affine) (budget : c.starCount ≤ 1) :
    ∃ source : α → Affine, ∀ i,
      HasOrigin q s source (fun x => c.eval (q x) (s x) i) c.starCount := by
  induction c with
  | empty =>
    exact ⟨q, fun i => i.elim0⟩
  | @snoc n earlier gate ih =>
    have oldBudget : earlier.starCount ≤ 1 :=
      le_trans (Nat.le_add_right _ _) budget
    obtain ⟨source, origin⟩ := ih oldBudget
    cases gate with
    | state =>
      refine ⟨source, fun i => Fin.lastCases ?_ (fun j => ?_) i⟩
      · exact Or.inl (fun _ _ same => by simpa [Circuit.eval, Gate.eval] using same)
      · simpa [Circuit.eval, Circuit.starCount, Gate.starCount] using origin j
    | symbol =>
      refine ⟨source, fun i => Fin.lastCases ?_ (fun j => ?_) i⟩
      · exact Or.inr (Or.inl fun _ _ same => by simpa [Circuit.eval, Gate.eval] using same)
      · simpa [Circuit.eval, Circuit.starCount, Gate.starCount] using origin j
    | literal word =>
      refine ⟨source, fun i => Fin.lastCases ?_ (fun j => ?_) i⟩
      · exact Or.inl (fun _ _ _ => by simp [Circuit.eval, Gate.eval])
      · simpa [Circuit.eval, Circuit.starCount, Gate.starCount] using origin j
    | unary op input =>
      refine ⟨source, fun i => Fin.lastCases ?_ (fun j => ?_) i⟩
      · simpa [Circuit.eval, Circuit.starCount, Gate.eval, Gate.starCount] using
          (origin input).unary op
      · simpa [Circuit.eval, Circuit.starCount, Gate.starCount] using origin j
    | star left right =>
      have noOldStars : earlier.starCount = 0 := by
        change earlier.starCount + 1 ≤ 1 at budget
        omega
      let common : α → Affine := fun x =>
        comp (earlier.eval (q x) (s x) left) (earlier.eval (q x) (s x) right)
      refine ⟨common, fun i => Fin.lastCases ?_ (fun j => ?_) i⟩
      · exact Or.inr (Or.inr ⟨by simp [Circuit.starCount, Gate.starCount],
          fun x => by simp [Circuit.eval, Gate.eval, common]⟩)
      · rcases origin j with qOnly | sOnly | ⟨impossible, _⟩
        · exact Or.inl (by simpa [Circuit.eval] using qOnly)
        · exact Or.inr (Or.inl (by simpa [Circuit.eval] using sOnly))
        · omega

inductive Encoding where
  | raw
  | recoded

private abbrev Input := Fin 6 × Fin 4

private def stateWord (encoding : Encoding) (row : Input) : Affine :=
  let q : Fin 16 := Fin.castLE (by decide) row.1
  affineCode.symm (match encoding with
    | .raw => AxisRecoding.raw q
    | .recoded => AxisRecoding.encode q)

private def symbolWord (row : Input) : Affine :=
  affineCode.symm (Fin.castLE (by decide) row.2)

private def expected (encoding : Encoding) (row : Input) : Word × Word :=
  match encoding with
  | .raw => AxisRecoding.referenceWords row.1 row.2
  | .recoded => AxisRecoding.lookup row.1 row.2

private def nextWord (encoding : Encoding) (row : Input) : Affine :=
  affineCode.symm (expected encoding row).1

private def opcodeWord (encoding : Encoding) (row : Input) : Affine :=
  affineCode.symm (expected encoding row).2

private theorem witnesses (encoding : Encoding) :
    nextWord encoding (0, 0) = zeroWord ∧ opcodeWord encoding (0, 0) ≠ zeroWord ∧
    nextWord encoding (0, 0) ≠ nextWord encoding (0, 3) ∧
    opcodeWord encoding (0, 0) ≠ opcodeWord encoding (0, 3) ∧
    nextWord encoding (0, 0) ≠ nextWord encoding (4, 0) ∧
    opcodeWord encoding (0, 0) ≠ opcodeWord encoding (4, 0) := by
  cases encoding <;> decide +kernel

/-- A single composition node, or no composition, implements both
complete reference instruction words in one of the two named encodings. -/
def claim : Prop :=
  ∃ (encoding : Encoding) (n : Nat) (c : Circuit n) (next opcode : Fin n),
    c.starCount ≤ 1 ∧ ∀ row : Input,
      c.eval (stateWord encoding row) (symbolWord row) next = nextWord encoding row ∧
      c.eval (stateWord encoding row) (symbolWord row) opcode = opcodeWord encoding row

/-- Every implementation in this shared whole-word gate model uses at
least two different composition nodes. -/
theorem result : ¬ claim := by
  rintro ⟨encoding, _, c, next, opcode, budget, exactRow⟩
  obtain ⟨zeroNext, nonzeroOp, nextS, opS, nextQ, opQ⟩ := witnesses encoding
  obtain ⟨source, origin⟩ := c.origins (stateWord encoding) symbolWord budget
  have forcesSource (out : Fin _) (want : Input → Affine)
      (same : ∀ row, c.eval (stateWord encoding row) (symbolWord row) out = want row)
      (varS : want (0, 0) ≠ want (0, 3)) (varQ : want (0, 0) ≠ want (4, 0)) :
      SameZeros source want := by
    have exactRead : (fun row => c.eval (stateWord encoding row) (symbolWord row) out) = want :=
      funext same
    have h := origin out
    rw [exactRead] at h
    rcases h with qOnly | sOnly | ⟨_, zeros⟩
    · exact (varS (qOnly (0, 0) (0, 3) rfl)).elim
    · exact (varQ (sOnly (0, 0) (4, 0) rfl)).elim
    · exact zeros
  have nextZeros := forcesSource next (nextWord encoding) (fun row => (exactRow row).1)
    nextS nextQ
  have opZeros := forcesSource opcode (opcodeWord encoding) (fun row => (exactRow row).2)
    opS opQ
  exact nonzeroOp ((opZeros (0, 0)).mpr ((nextZeros (0, 0)).mp zeroNext))

end D5.S3.Quantum.Algebra.AffineWalsh.ReferenceControllerStarBound
