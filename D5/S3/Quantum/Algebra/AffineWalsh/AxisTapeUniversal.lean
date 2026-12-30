/- GID: D5/S3/Quantum/Algebra/AffineWalsh/AxisTapeUniversal
   generality: I
   mirror-B: D5/B/S3/Quantum/Algebra/AffineWalsh/AxisTapeUniversal
   mirror-E: none(waiver:fixed-machine-source-simulation)
   anchors: []
   utility: none
   digest: Private tape execution matches the fixed six-state machine at every common budget. -/

import D5.S0.Computability.WordNetwork.Tape
import D5.S0.Computability.WordNetwork.Simulation
import D5.S3.Quantum.Algebra.AffineWalsh.AxisTapeFeedback
import D5.S3.Quantum.Algebra.AffineWalsh.BiTagSixStateUniversal

/-! Run the fixed six-state program with the private tape and latch. -/

namespace D5.S3.Quantum.Algebra.AffineWalsh.AxisTapeUniversal

open D5.S0.Computability.WordNetwork
open BiTagUniversalSource (PartrecCode)
open AxisTapeModel (Lane)

set_option autoImplicit false

private abbrev fits : 6 ≤ 4096 := by decide

/-- The complete split tape is preserved at a synchronization point.
Its reference state has the natural recoded representation and no latch. -/
def Aligned (c : Config) (lane : Lane) : Prop :=
  ∃ q : Fin 6, c.state = Fin.castLE fits q ∧
    lane = AxisTapeFeedback.initialLane q c.tape

private theorem scan_valid (t : Tape) (valid : t.Valid) : t.scan.val < 4 := by
  rcases t with ⟨left, right⟩
  cases right with
  | nil => change 0 < 4; decide
  | cons w ws => exact valid.2 w (by simp)

private theorem aligned_step (c : Config) (lane : Lane)
    (valid : c.Valid 6) (aligned : Aligned c lane) :
    AxisTapeFeedback.Matches lane (tick AxisTapeFeedback.reference c)
      (AxisTapeFeedback.step lane) := by
  rcases c with ⟨state, tape⟩
  obtain ⟨q, rfl, rfl⟩ := aligned
  exact AxisTapeFeedback.step_matches_tick q tape (scan_valid tape valid.2)

/-- Read only the latch of the stepped lane. One positive fuel unit
calls the actual private-head edge once. A successful halt returns the
two raw finite tape lists, including any explicit outer blanks. -/
def runLane : Nat → Lane → Option (Fault ⊕ (Bool × Tape))
  | 0, _ => none
  | n + 1, lane =>
    let after := AxisTapeFeedback.step lane
    match after.terminal with
    | none => runLane n after
    | some (.inl fault) => some (.inl fault)
    | some (.inr b) => some (.inr (b, after.tape))

/-- A physical continuing path counts exactly one evaluated O2 edge
per constructor. Termination, including a fault, precludes continuation. -/
inductive LaneAdvances : Nat → Lane → Lane → Prop where
  | zero (lane : Lane) : LaneAdvances 0 lane lane
  | more {n : Nat} {lane last : Lane} :
      (AxisTapeFeedback.step lane).terminal = none →
      LaneAdvances n (AxisTapeFeedback.step lane) last →
      LaneAdvances (n + 1) lane last

/-- Each source continuing path identifies the synchronized physical
endpoint, preserves legal cells, and carries the same explicit-cell bound. -/
theorem advance_lane_aligned (n : Nat) (c last : Config) (lane : Lane)
    (valid : c.Valid 6) (aligned : Aligned c lane)
    (path : Advances AxisTapeFeedback.reference n c last) :
    ∃ after : Lane, LaneAdvances n lane after ∧ Aligned last after ∧ last.Valid 6 ∧
      after.tape.size ≤ lane.tape.size + n + (if lane.tape.size = 0 ∧ n ≠ 0 then 1 else 0) := by
  have alignment_tape {ref : Config} {physical : Lane} (h : Aligned ref physical) :
      ref.tape = physical.tape := by
    obtain ⟨q, _, hq⟩ := h
    rw [hq]
    rfl
  have transferred :
      ∃ after : Lane, LaneAdvances n lane after ∧ Aligned last after := by
    induction path generalizing lane with
    | zero c => exact ⟨lane, .zero lane, aligned⟩
    | @more n c next last hnext rest ih =>
      have moved := aligned_step c lane valid aligned
      rw [hnext] at moved
      have alignedNext : Aligned next (AxisTapeFeedback.step lane) := moved
      have keeps := tick_valid AxisTapeFeedback.reference c valid
      rw [hnext] at keeps
      have clear : (AxisTapeFeedback.step lane).terminal = none := by
        obtain ⟨q, _, hq⟩ := alignedNext
        rw [hq]
        rfl
      obtain ⟨after, physical, ha⟩ := ih (AxisTapeFeedback.step lane) keeps.1 alignedNext
      exact ⟨after, .more clear physical, ha⟩
  obtain ⟨after, physical, ha⟩ := transferred
  obtain ⟨stillValid, size⟩ := advances_valid path valid
  rw [alignment_tape aligned, alignment_tape ha] at size
  exact ⟨after, physical, ha, stillValid, size⟩

/-- The budget counts the same number of edges on both paths. The complete
finite outcomes agree on the synchronized, legal domain. -/
theorem run_lane_eq_run (fuel : Nat) (c : Config) (lane : Lane)
    (valid : c.Valid 6) (aligned : Aligned c lane) :
    runLane fuel lane = D5.S0.Computability.WordNetwork.run AxisTapeFeedback.reference fuel c := by
  induction fuel generalizing c lane with
  | zero => rfl
  | succ n ih =>
    have action := aligned_step c lane valid aligned
    have lawful := tick_valid AxisTapeFeedback.reference c valid
    unfold runLane D5.S0.Computability.WordNetwork.run
    cases result : tick AxisTapeFeedback.reference c with
    | next next =>
      rw [result] at action lawful
      obtain ⟨q, state, actual⟩ := action
      have nxt : Aligned next (AxisTapeFeedback.step lane) :=
        ⟨q, state, actual⟩
      have clear : (AxisTapeFeedback.step lane).terminal = none := by
        rw [actual]
        rfl
      simp only [clear]
      exact ih next (AxisTapeFeedback.step lane) lawful.1 nxt
    | halt b t =>
      rw [result] at action
      change AxisTapeFeedback.step lane =
        { lane with tape := t, terminal := some (.inr b) } at action
      rw [action]
    | invalid f =>
      rw [result] at lawful
      exact False.elim lawful

/-- The host loader supplies the exact two-sided tape and state zero.
No load, encoding or readout is inserted between edges. -/
def initialLane (p : PartrecCode) (x : Nat) : Lane :=
  AxisTapeFeedback.initialLane 0 (BiTagSixStateUniversal.initialConfig p x).tape

private theorem initial_valid (p : PartrecCode) (x : Nat) :
    (BiTagSixStateUniversal.initialConfig p x).Valid 6 :=
  encode_config_valid biTagReference (by decide) _

private theorem initial_aligned (p : PartrecCode) (x : Nat) :
    Aligned (BiTagSixStateUniversal.initialConfig p x) (initialLane p x) := by
  exact ⟨0, rfl, rfl⟩

private theorem loaded_eq (p : PartrecCode) (x ticks : Nat) :
    runLane ticks (initialLane p x) =
      run (compile biTagReference (by decide)) ticks
        (BiTagSixStateUniversal.initialConfig p x) :=
  run_lane_eq_run ticks _ _ (initial_valid p x) (initial_aligned p x)

/-- The tenable whole-run interface uses the host's input preparation and
its fixed complete-tape readout. Every finite halt is true and has a valid
source value, the values are exactly those of the source, and divergence
on the source domain is equivalent to exhaustion at every budget. -/
theorem loaded_values_and_divergence (p : PartrecCode) (x : Nat) :
    (∀ (ticks : Nat) (b : Bool) (t : Tape),
      runLane ticks (initialLane p x) = some (.inr (b, t)) →
      b = true ∧ ∃ v, BiTagSixStateUniversal.readValue t = some v ∧ v ∈ p.eval x) ∧
    (∀ v, v ∈ p.eval x ↔ ∃ ticks t,
      runLane ticks (initialLane p x) = some (.inr (true, t)) ∧
      BiTagSixStateUniversal.readValue t = some v) ∧
    (¬ (p.eval x).Dom ↔ ∀ ticks, runLane ticks (initialLane p x) = none) := by
  have contract := BiTagSixStateUniversal.word_halt_value p x
  constructor
  · intro ticks b t halt
    rw [loaded_eq] at halt
    obtain ⟨decision, v, reads, value, _⟩ := contract.1 ticks b t (.inl halt)
    exact ⟨decision, v, reads, value⟩
  constructor
  · intro v
    simp only [loaded_eq]
    exact contract.2.1 v
  simp only [loaded_eq]
  have noFault (ticks : Nat) (c : Config) (h : c.Valid 6) :
      ∀ fault, run AxisTapeFeedback.reference ticks c ≠ some (.inl fault) := by
    induction ticks generalizing c with
    | zero => intro fault e; cases e
    | succ n ih =>
      intro fault
      have lawful := tick_valid AxisTapeFeedback.reference c h
      unfold run
      cases result : tick AxisTapeFeedback.reference c with
      | next next => rw [result] at lawful; exact ih next lawful.1 fault
      | halt b t => intro e; cases e
      | invalid f => rw [result] at lawful; exact False.elim lawful
  have noLoadedFault (ticks : Nat) (fault : Fault) :
      run (compile biTagReference (by decide)) ticks
        (BiTagSixStateUniversal.initialConfig p x) ≠ some (.inl fault) :=
    noFault ticks _ (initial_valid p x) fault
  constructor
  · intro diverges ticks
    cases observed : run (compile biTagReference (by decide)) ticks
      (BiTagSixStateUniversal.initialConfig p x) with
    | none => rfl
    | some outcome =>
      cases outcome with
      | inl fault => exact (noLoadedFault ticks fault observed).elim
      | inr halt =>
        rcases halt with ⟨b, t⟩
        exact (diverges (contract.2.2.1.mpr ⟨ticks, b, t, observed⟩)).elim
  · intro exhausted finishes
    obtain ⟨ticks, b, t, halt⟩ := contract.2.2.1.mp finishes
    rw [exhausted ticks] at halt
    cases halt

end D5.S3.Quantum.Algebra.AffineWalsh.AxisTapeUniversal
