/- GID: D5/S3/Quantum/Algebra/AffineWalsh/AxisTapeFeedback
   generality: I
   mirror-B: D5/B/S3/Quantum/Algebra/AffineWalsh/AxisTapeFeedback
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Drive the private tape directly from recoded next-state and action words. -/

import D5.S3.Quantum.Algebra.AffineWalsh.AxisTapeModel

namespace D5.S3.Quantum.Algebra.AffineWalsh.AxisTapeFeedback

open D5.S0.Computability.WordNetwork
open FiniteAffine AxisTermLocality AxisTapeModel

set_option autoImplicit false

private abbrev Digits := Fin 4 × Fin 4

private def axisWord (x : Digits) : Affine := ⟨(x.1, 0, 0), (x.2, 0, 0)⟩

private abbrev referenceFits : biTagReference.states + 1 ≤ 4096 := by decide

def reference : Program 6 := compile biTagReference referenceFits

private def stateWire (q : Fin 6) : Affine :=
  affineCode.symm (AxisRecoding.encode (Fin.castLE (by decide) q))

private def symbolWire (s : Fin 4) : Affine := affineCode.symm (Fin.castLE (by decide) s)

private def register (q : Fin 6) : Digits := axisPair 0 (stateWire q)

/-- The reference state begins on axis zero with its latch clear. -/
def initialLane (q : Fin 6) (t : Tape) : Lane := ⟨register q, t, none⟩

private def place (lane : Lane) : State := fun i =>
  if i = 0 then lane else ⟨(0, 0), ⟨[], []⟩, none⟩

/-- Inputs to the action stage. The first is a branch of the register wire,
and the other two are the outputs of the fixed recoded core. -/
inductive Wire where
  | current | next | opcode

private structure Gates (α : Type) where
  literal : Affine → α
  comp : α → α → α
  swap : α → α

private def digit (a : Fin 4) : Affine := axisWord (0, a)

private def translation (a : Fin 4) : Affine := axisWord (1, a)

private def lower {α : Type} (g : Gates α) (x : α) : α := g.comp x (g.literal (digit 0))

private def upper {α : Type} (g : Gates α) (x : α) : α := lower g (g.swap x)

private def indicator {α : Type} (g : Gates α) (x : α) (k : Fin 4) : α :=
  let difference := g.comp (g.literal (translation k)) x
  let multiplier := g.swap difference
  let square := g.comp multiplier difference
  let cube := g.comp multiplier square
  g.comp (g.literal (translation 1)) cube

private def addDigit {α : Type} (g : Gates α) (x y : α) : α :=
  g.comp (g.swap (g.comp (g.literal (translation 1)) (g.swap x))) y

private def andDigit {α : Type} (g : Gates α) (x y : α) : α := g.comp (g.swap x) y

private def notDigit {α : Type} (g : Gates α) (x : α) : α :=
  g.comp (g.literal (translation 1)) x

private def stateTests {α : Type} (g : Gates α) (x : α) : α × α × α × α :=
  let lo := lower g x
  let hi := upper g x
  (indicator g lo 0, indicator g lo 1, indicator g hi 0, indicator g hi 1)

private def stateValid {α : Type} (g : Gates α) (tests : α × α × α × α) : α :=
  let (lo0, lo1, hi0, hi1) := tests
  addDigit g hi0 (andDigit g hi1 (addDigit g lo0 lo1))

private structure ActionSignals (α : Type) where
  write : α
  left : α
  right : α
  stop : α
  decision : α
  valid : α

private def actionWith {α : Type} (g : Gates α) (next op : α) : ActionSignals α :=
  let write := lower g op
  let hi := upper g op
  let left := indicator g hi 1
  let right := indicator g hi 2
  let haltTag := indicator g hi 3
  let decision := indicator g write 1
  let haltDecision := addDigit g (indicator g write 0) decision
  let nt := stateTests g next
  let nextValid := stateValid g nt
  let nextZero := andDigit g nt.2.2.1 nt.1
  let stop := andDigit g (andDigit g haltTag haltDecision) nextZero
  let continued := andDigit g (notDigit g haltTag) nextValid
  ⟨write, left, right, stop, decision, addDigit g continued stop⟩

private def faultWith {α : Type} (g : Gates α) (validCurrent validAction : α) : α :=
  let badAction := andDigit g validCurrent (notDigit g validAction)
  let symbolFault := g.comp (g.swap badAction) (g.literal (digit 2))
  addDigit g (notDigit g validCurrent) symbolFault

/-- The same straight-line circuit can produce signals or their word terms.
All selections in this definition are fixed port names. -/
private def driveWith {α : Type} (g : Gates α) (input : Wire → α) : Port → α :=
  let next := input .next
  let action := actionWith g next (input .opcode)
  let current := input .current
  let validCurrent := stateValid g (stateTests g current)
  fun
  | .next => next
  | .write => action.write
  | .left => action.left
  | .right => action.right
  | .stop => action.stop
  | .decision => action.decision
  | .fault => faultWith g validCurrent action.valid

private def affineGates : Gates Affine := ⟨id, FiniteAffine.comp, HalfwordControl.swap⟩

private def directDrive (input : Wire → Affine) : Port → Affine :=
  driveWith affineGates input

private def termDrive : Port → WordTerm Wire :=
  driveWith ⟨WordTerm.constant, WordTerm.comp, WordTerm.swap⟩ WordTerm.variable

/-- Every direct action output is a legal word term, with the same semantics
as the fixed action gate stage. -/
def driveTerm (port : Port) :
    { term : WordTerm Wire // XorFromComposition.withoutXor term ∧
      ∀ input, term.eval input = directDrive input port } := by
  refine ⟨termDrive port, ?_, ?_⟩
  · cases port <;> simp [termDrive, driveWith, actionWith, faultWith, stateValid,
      stateTests, addDigit, andDigit, notDigit, lower, upper, indicator,
      XorFromComposition.withoutXor]
  · intro input
    cases port <;> rfl

private structure Pins where
  next : Digits
  write : Fin 4
  left : Fin 4
  right : Fin 4
  stop : Fin 4
  decision : Fin 4
  fault : Fin 4
  deriving DecidableEq

private def collect (signals : Port → Affine) : Pins :=
  let d := fun p => (axisPair 0 (signals p)).2
  ⟨axisPair 0 (signals .next), d .write, d .left, d .right, d .stop, d .decision, d .fault⟩

private def pinWords (p : Pins) : Port → Affine
  | .next => axisWord p.next
  | .write => digit p.write
  | .left => digit p.left
  | .right => digit p.right
  | .stop => digit p.stop
  | .decision => digit p.decision
  | .fault => digit p.fault

/-- Feed already computed signals to the O1 latch and tape update. The
constant terms supply the received values to the semantic commit, not
run-time literals in either gate stage. -/
private def commit (lane : Lane) (p : Pins) : Lane :=
  AxisTapeModel.step (fun port => .constant (pinWords p port)) (place lane) 0

private def actionPins (current next opcode : Affine) : Pins :=
  collect (directDrive fun
    | .current => current
    | .next => next
    | .opcode => opcode)

/-- A natural same-axis register is a six-state register exactly on these
two digit bands. -/
def validState (code : Digits) : Prop :=
  code.1 = 0 ∨ code.1 = 1 ∧ code.2.val < 2

/-- The twelve move tags need a valid next state. A halt has a canonical
next-state word and one of the two decision digits. -/
def validAction (next opcode : Digits) : Prop :=
  (opcode.1 ≠ 3 ∧ validState next) ∨
    (opcode.1 = 3 ∧ opcode.2.val < 2 ∧ next = (0, 0))

private instance (code : Digits) : Decidable (validState code) := by
  unfold validState
  infer_instance

private instance (next opcode : Digits) : Decidable (validAction next opcode) := by
  unfold validAction
  infer_instance

private theorem stateSignal :
    ∀ (hi lo : Fin 4),
      stateValid affineGates (stateTests affineGates (axisWord (hi, lo))) =
        digit (if validState (hi, lo) then 1 else 0) := by
  decide +kernel

private theorem actionSignal :
    ∀ (nh nl oh ol : Fin 4),
      (actionWith affineGates (axisWord (nh, nl)) (axisWord (oh, ol))).valid =
        digit (if validAction (nh, nl) (oh, ol) then 1 else 0) := by
  decide +kernel

def faultDigit (current next opcode : Digits) : Fin 4 :=
  (actionPins (axisWord current) (axisWord next) (axisWord opcode)).fault

/-- A bad current state takes priority, a malformed emitted instruction
gets the action fault digit, and a legal input and action leave it clear. -/
theorem action_fault_priority (current next opcode : Digits) :
    faultDigit current next opcode =
      if ¬ validState current then 1 else if ¬ validAction next opcode then 2 else 0 := by
  change (axisPair 0 (faultWith affineGates
    (stateValid affineGates (stateTests affineGates (axisWord current)))
    (actionWith affineGates (axisWord next) (axisWord opcode)).valid)).2 = _
  rw [show stateValid affineGates (stateTests affineGates (axisWord current)) =
    digit (if validState current then 1 else 0) from stateSignal current.1 current.2]
  rw [show (actionWith affineGates (axisWord next) (axisWord opcode)).valid =
    digit (if validAction next opcode then 1 else 0) from
      actionSignal next.1 next.2 opcode.1 opcode.2]
  by_cases hc : validState current <;> by_cases ha : validAction next opcode <;>
    simp only [hc, ha, not_true_eq_false, not_false_eq_true, ite_true, ite_false] <;> rfl

private def livePins (current symbol : Affine) : Pins :=
  let words := AxisRecoding.selectWords current symbol
  actionPins current words.1 words.2

/-- One edge samples the private head and feeds the recoded result back to
the same register. O1 owns the terminal and write-before-move priorities. -/
def step (lane : Lane) : Lane :=
  let current := axisWord lane.control
  let observed : Fin 4 := ⟨lane.tape.scan.val % 4, Nat.mod_lt _ (by decide)⟩
  commit lane (livePins current (axisWord (0, observed)))

private def bDigit (b : Bool) : Fin 4 := if b then 1 else 0

private def referencePins : Instruction 6 → Pins
  | .halt b => ⟨(0, 0), bDigit b, 0, 0, 1, bDigit b, 0⟩
  | .move w .stay next => ⟨register next, w, 0, 0, 0, bDigit (decide (w = 1)), 0⟩
  | .move w .left next => ⟨register next, w, 1, 0, 0, bDigit (decide (w = 1)), 0⟩
  | .move w .right next => ⟨register next, w, 0, 1, 0, bDigit (decide (w = 1)), 0⟩

private def row (q : Fin 6) (s : Fin 4) : Instruction 6 := (reference.rom.get q).get s

private theorem readRom_nat (q : Fin 6) (s : Fin 4) :
    reference.rom[q.val][s.val] = row q s := rfl

private def codedRowPins (q : Fin 6) (s : Fin 4) : Option Pins :=
  (AxisRecoding.recodeWords (AxisRecoding.referenceWords q s)).map fun p =>
    actionPins (stateWire q) (affineCode.symm p.1) (affineCode.symm p.2)

private theorem codedRowPins_eq (q : Fin 6) (s : Fin 4) :
    codedRowPins q s = some (referencePins (row q s)) := by
  fin_cases q <;> fin_cases s <;> decide +kernel

private theorem livePins_eq (q : Fin 6) (s : Fin 4) :
    livePins (stateWire q) (symbolWire s) = referencePins (row q s) := by
  have streams := AxisRecoding.lookup_correct q s
  change some (affineCode (AxisRecoding.selectWords (stateWire q) (symbolWire s)).1,
    affineCode (AxisRecoding.selectWords (stateWire q) (symbolWire s)).2) =
      AxisRecoding.recodeWords (AxisRecoding.referenceWords q s) at streams
  have h := codedRowPins_eq q s
  unfold codedRowPins at h
  rw [← streams] at h
  simpa only [Option.map_some, Equiv.symm_apply_apply, Option.some.injEq, livePins] using h

private theorem register_wire (q : Fin 6) : axisWord (register q) = stateWire q := by
  fin_cases q <;> rfl

private theorem symbol_wire (s : Fin 4) : axisWord (0, s) = symbolWire s := by
  fin_cases s <;> rfl

/-- Agreement on a continuing tick includes the same concrete split tape
and the recoded next state. At a halt or fault the original lane is latched. -/
def Matches (initial : Lane) (outcome : Outcome) (actual : Lane) : Prop :=
  match outcome with
  | .next next =>
    ∃ q : Fin 6, next.state = Fin.castLE referenceFits q ∧ actual = initialLane q next.tape
  | .halt b tape => actual = { initial with tape := tape, terminal := some (.inr b) }
  | .invalid fault => actual = { initial with terminal := some (.inl fault) }

private def sourceOutcome (t : Tape) : Instruction 6 → Outcome
  | .halt b => .halt b t
  | .move w dir next => .next ⟨Fin.castLE referenceFits next, t.update w dir⟩

private theorem sourceOutcome_eq (c : Config) (hstate : c.state.val < 6)
    (hsym : c.tape.scan.val < 4) :
    tick reference c =
      sourceOutcome c.tape (row ⟨c.state.val, hstate⟩ ⟨c.tape.scan.val, hsym⟩) := by
  rw [← readRom_nat ⟨c.state.val, hstate⟩ ⟨c.tape.scan.val, hsym⟩]
  simp only [tick, dite_eq_left hstate, dite_eq_left hsym]
  cases reference.rom[c.state.val][c.tape.scan.val] <;> rfl

private theorem commit_matches (q : Fin 6) (t : Tape) (i : Instruction 6) :
    Matches (initialLane q t) (sourceOutcome t i)
      (commit (initialLane q t) (referencePins i)) := by
  cases i with
  | halt b => cases b <;> rfl
  | move w dir next =>
    refine ⟨next, rfl, ?_⟩
    cases dir <;> rfl

/-- Every actual table row drives exactly its private tape action and
feedback. A malformed away-from-head cell is allowed at this one step. -/
theorem step_matches_tick (q : Fin 6) (t : Tape) (scanValid : t.scan.val < 4) :
    Matches (initialLane q t) (tick reference ⟨Fin.castLE referenceFits q, t⟩)
      (step (initialLane q t)) := by
  let s : Fin 4 := ⟨t.scan.val, scanValid⟩
  have projected : (⟨t.scan.val % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = s :=
    Fin.ext (Nat.mod_eq_of_lt scanValid)
  have driven : step (initialLane q t) = commit (initialLane q t) (referencePins (row q s)) := by
    change commit (initialLane q t)
      (livePins (axisWord (register q)) (axisWord (0, ⟨t.scan.val % 4, _⟩))) = _
    rw [projected, register_wire, symbol_wire, livePins_eq]
  have original : tick reference ⟨Fin.castLE referenceFits q, t⟩ = sourceOutcome t (row q s) :=
    sourceOutcome_eq ⟨Fin.castLE referenceFits q, t⟩ q.isLt scanValid
  rw [driven, original]
  exact commit_matches q t (row q s)

/-- Expose just the symbol-fault output of the original tick. -/
def reportsSymbolFault : Outcome → Bool
  | .invalid .symbol => true
  | _ => false

/-- The O1 input wires with state zero on axis zero and quiet other lanes. -/
def bareInputs (t : Tape) : Bool → Affine := assignment (place (initialLane 0 t))

/-- The sampled O1 input contains no signal that could distinguish a scanned
word four from a scanned word zero on an otherwise fixed state. -/
theorem bare_scan_no_fault_readout :
    ¬ ∃ observe : (Bool → Affine) → Bool, ∀ t : Tape,
      observe (bareInputs t) = reportsSymbolFault (tick reference ⟨0, t⟩) := by
  intro h
  obtain ⟨observe, actual⟩ := h
  let good : Tape := ⟨[], [0]⟩
  let bad : Tape := ⟨[], [4]⟩
  have same : bareInputs good = bareInputs bad := by
    funext wire
    cases wire <;> decide +kernel
  have goodValue : observe (bareInputs good) = false := actual good
  have badValue : observe (bareInputs bad) = true := actual bad
  exact Bool.noConfusion (goodValue.symm.trans ((congrArg observe same).trans badValue))

end D5.S3.Quantum.Algebra.AffineWalsh.AxisTapeFeedback
