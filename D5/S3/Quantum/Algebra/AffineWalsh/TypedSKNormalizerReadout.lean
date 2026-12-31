/- GID: D5/S3/Quantum/Algebra/AffineWalsh/TypedSKNormalizerReadout
   generality: I
   mirror-B: D5/B/S3/Quantum/Algebra/AffineWalsh/TypedSKNormalizerReadout
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Data.Nat.Find]
   utility: none
   digest: The fixed six-state program reads the complete bounded SK normalization result. -/

import D5.S0.Rewriting.TypedSKExecutableAcceptance
import D5.S0.Rewriting.TypedSKRunCode
import D5.S3.Quantum.Algebra.AffineWalsh.BiTagSixStateUniversal
import Mathlib.Data.Nat.Find

set_option autoImplicit false

namespace D5.S3.Quantum.Algebra.AffineWalsh.TypedSKNormalizerReadout

open D5.S0.Computability.WordNetwork
open D5.S0.Rewriting.TypedSKCodec (Bits encodeInput decodeInput)
open D5.S0.Rewriting.TypedSKProofAcceptance (readRun)
open D5.S0.Rewriting.TypedSKExecutableAcceptance (normalizingTarget read_halt)
open D5.S0.Rewriting.TypedSKValueCodec (RunResult packInput packRun unpackRun unpackRun_exact)
open D5.S0.Rewriting.TypedSK (Ty Term HasType)
open D5.S0.Rewriting.TypedSK.Normalization (advance step?)
open D5.S0.Rewriting.TypedSKSharedLoop (budget load)
open BiTagSixStateUniversal (initialConfig word_halt_value readValue)
open BiTagUniversalSource (PartrecCode)

private def code : PartrecCode := D5.S0.Rewriting.TypedSKRunCode.compile normalizingTarget

/-- Load the fixed normalizer with its original input bits and source budget. -/
def initial (w : Bits) (b : Nat) : Config := initialConfig code (packInput (w, b))

/-- Decode the complete terminal tape in the M1 frame. -/
def result (t : Tape) : Option RunResult := (readValue t).bind unpackRun

private abbrev table : Program 6 := compile biTagReference (by decide)

private theorem total_value (w : Bits) (b : Nat) :
    packRun (readRun normalizingTarget b w) ∈ code.eval (packInput (w, b)) := by
  rw [code, D5.S0.Rewriting.TypedSKRunCode.compile_eval]
  exact Part.mem_some _

private theorem some_outer (w : Bits) (b : Nat) :
    ∃ outer, (run table outer (initial w b)).isSome = true := by
  have existsHalt := (word_halt_value code (packInput (w, b))).2.1
  obtain ⟨outer, tape, halted, read⟩ := (existsHalt _).mp (total_value w b)
  refine ⟨outer, ?_⟩
  change (run (compile biTagReference (by decide)) outer (initialConfig code (packInput (w, b)))).isSome = true
  rw [halted]
  rfl

/-- Search for the first observed outer result, including when the source
fuel was too small and the numerical answer is the encoded fuel error. -/
def firstBudget (w : Bits) (b : Nat) : Nat := Nat.find (some_outer w b)

private theorem no_fault (n : Nat) (c : Config) (valid : c.Valid 6) (fault : Fault) :
    run table n c ≠ some (.inl fault) := by
  induction n generalizing c with
  | zero => intro h; cases h
  | succ n ih =>
    have step := tick_valid table c valid
    cases ran : tick table c with
    | invalid f => rw [ran] at step; exact step.elim
    | halt d t => simp [run, ran]
    | next d =>
      rw [ran] at step
      simpa [run, ran] using ih d step.1

private theorem actual_halt (w : Bits) (b outer : Nat) (d : Bool) (t : Tape)
    (h : run table outer (initial w b) = some (.inr (d, t)) ∨
      CircuitTick.circuitRun outer (initial w b) = some (.inr (d, t))) :
    d = true ∧ result t = some (readRun normalizingTarget b w) := by
  obtain ⟨yes, n, read, value, _⟩ := (word_halt_value code (packInput (w, b))).1 outer d t h
  have same := Part.mem_unique value (total_value w b)
  rw [same] at read
  refine ⟨yes, ?_⟩
  simp only [result, read, Option.bind_some]
  exact (unpackRun_exact _ _).mpr rfl

/-- Both controllers use the same physical configuration. Before the first
outer result the run is exhausted. Every actual halt yields the full value
of the bounded source run, including the fuel error. -/
theorem bounded_readout (w : Bits) (b : Nat) :
    (∀ outer, CircuitTick.circuitRun outer (initial w b) = run table outer (initial w b)) ∧
    (∀ outer < firstBudget w b, run table outer (initial w b) = none) ∧
    (∀ outer d tape, run table outer (initial w b) = some (.inr (d, tape)) ∨
      CircuitTick.circuitRun outer (initial w b) = some (.inr (d, tape)) →
      d = true ∧ result tape = some (readRun normalizingTarget b w)) ∧
    ∃ tape, result tape = some (readRun normalizingTarget b w) ∧
      run table (firstBudget w b) (initial w b) = some (.inr (true, tape)) ∧
      CircuitTick.circuitRun (firstBudget w b) (initial w b) = some (.inr (true, tape)) := by
  refine ⟨fun outer => CircuitTick.circuitRun_eq_run outer _, ?_, actual_halt w b, ?_⟩
  · intro outer early
    have empty := Nat.find_min (some_outer w b) early
    cases h : run table outer (initial w b) with
    | none => rfl
    | some _ => exact (empty (by simp [h])).elim
  · have nonempty := Nat.find_spec (some_outer w b)
    change (run table (firstBudget w b) (initial w b)).isSome = true at nonempty
    cases ran : run table (firstBudget w b) (initial w b) with
    | none => simp [ran] at nonempty
    | some raw =>
      cases raw with
      | inl fault => exact (no_fault _ _ (encode_config_valid biTagReference (by decide) _) fault ran).elim
      | inr observation =>
        obtain ⟨decision, tape⟩ := observation
        obtain ⟨yes, read⟩ := actual_halt w b (firstBudget w b) decision tape (.inl ran)
        subst decision
        exact ⟨tape, read, rfl, (CircuitTick.circuitRun_eq_run _ _).trans ran⟩

/-- Test the source threshold by consuming one unit from budget and time together. -/
private def ready : Nat → Nat → Bool
  | 0, _ => true
  | _ + 1, 0 => false
  | time + 1, fuel + 1 => ready time fuel

private theorem ready_eq_decide (time fuel : Nat) :
    ready time fuel = decide (time ≤ fuel) := by
  induction time generalizing fuel with
  | zero => simp [ready]
  | succ time ih =>
    cases fuel with
    | zero => simp [ready]
    | succ fuel => simpa only [ready, Nat.succ_le_succ_iff] using ih fuel

private def SourceNormal (Γ : List Ty) (t : Term) (a : Ty) (u : Term) (time : Nat) : Prop :=
  ∃ (steps stackTime : Nat) (sourceTape : Complexity.Tape),
    advance steps t = some u ∧ step? u = none ∧ HasType Γ u a ∧
    (∀ m v, advance m t = some v → step? v = none → v = u) ∧
    0 < stackTime ∧ 0 < time ∧ time ≤ budget (encodeInput Γ t) stackTime ∧
    sourceTape.output = encodeInput Γ u ∧ decodeInput sourceTape.output = some (Γ, u) ∧
    ∀ b, run normalizingTarget.program b (normalizingTarget.initial (encodeInput Γ t)) =
      cond (ready time b) (some (.inr (true, encodeTape sourceTape))) none

private def normalValue (Γ : List Ty) (u : Term) (time b : Nat) : Option RunResult :=
  some (cond (ready time b) (.ok (true, encodeInput Γ u)) (.error .fuel))

private def commonHalt (Γ : List Ty) (t : Term) (b : Nat) (tape : Tape) : Prop :=
  let word := encodeInput Γ t
  run table (firstBudget word b) (initial word b) = some (.inr (true, tape)) ∧
  CircuitTick.circuitRun (firstBudget word b) (initial word b) = some (.inr (true, tape))

/-- A typed term has a fixed normal form and a positive source threshold.
At any supplied source budget the first common outer halt distinguishes
exhaustion from the complete normalized input, preserving its context. -/
theorem terminal_readout (Γ : List Ty) (t : Term) (a : Ty) (typed : HasType Γ t a) :
    ∃ (u : Term) (time : Nat), SourceNormal Γ t a u time ∧
      ∀ b,
        ∃ tape, result tape = normalValue Γ u time b ∧
          commonHalt Γ t b tape := by
  have terminal := D5.S0.Rewriting.TypedSKTerminal.terminal_run Γ t
  have home : normalizingTarget.initial (encodeInput Γ t) = load (encodeInput Γ t) :=
    terminal.1.symm
  obtain ⟨steps,u,stackTime,time,sourceTape,path,normal,keeps,unique,pos,hit,bound,output,
    parsed,source⟩ := terminal.2 a typed
  have runAt (b : Nat) : run normalizingTarget.program b (normalizingTarget.initial (encodeInput Γ t)) =
      if time ≤ b then some (.inr (true, encodeTape sourceTape)) else none := by
    rw [home]
    exact source b
  refine ⟨u,time,⟨steps,stackTime,sourceTape,path,normal,keeps,unique,pos,hit,bound,
      output,parsed,?_⟩,?_⟩
  · intro b
    rw [ready_eq_decide, Bool.cond_decide]
    exact runAt b
  intro b
  obtain ⟨tape,observed,stopped,circuit⟩ := (bounded_readout (encodeInput Γ t) b).2.2.2
  refine ⟨tape,observed.trans ?_,stopped,circuit⟩
  rw [normalValue, ready_eq_decide, Bool.cond_decide]
  split_ifs with enough
  · rw [read_halt normalizingTarget (encodeInput Γ t) b true sourceTape
      ((runAt b).trans (ite_eq_left enough)), output]
  · unfold readRun
    rw [runAt b, ite_eq_right enough]
    rfl

end D5.S3.Quantum.Algebra.AffineWalsh.TypedSKNormalizerReadout
