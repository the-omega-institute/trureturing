/- GID: D5/S3/Quantum/Algebra/AffineWalsh/TypedSKSixStateEquivalence
   generality: I
   mirror-B: D5/B/S3/Quantum/Algebra/AffineWalsh/TypedSKSixStateEquivalence
   mirror-E: none(waiver:fixed-machine-source-simulation)
   anchors: [mathlib/module/Mathlib.Data.Nat.Find]
   utility: none
   digest: Actual six-state acceptance with an observed terminal tape characterizes annotated SK typing and derivability. -/

import D5.S3.Quantum.Algebra.AffineWalsh.TypedSKSixStateAcceptance
import Mathlib.Data.Nat.Find

set_option autoImplicit false

namespace D5.S3.Quantum.Algebra.AffineWalsh.TypedSKSixStateEquivalence

open D5.S0.Computability.WordNetwork
open D5.S0.Rewriting
open TypedSK (Ty Term HasType Derives)
open TypedSKProofAcceptance (Evidence)
open TypedSKSixStateAcceptance (Request table initial observation run_correct run_witness)
open TypedSKExecutableAcceptance (accept accepted_iff_type derives_iff_acceptance)

private theorem result_persists (c : Config) (n k : Nat) (o : Fault ⊕ (Bool × Tape))
    (seen : run table n c = some o) : run table (n + k) c = some o := by
  induction n generalizing c with
  | zero => cases seen
  | succ n ih =>
    rw [Nat.succ_add]
    cases step : tick table c with
    | next c' =>
      have tail := ih c' (by simpa only [run, step] using seen)
      simpa only [run, step] using tail
    | halt d tape => simpa only [run, step] using seen
    | invalid fault => simpa only [run, step] using seen

private theorem result_unique (c : Config) (m n : Nat) (a b : Fault ⊕ (Bool × Tape))
    (first : run table m c = some a) (second : run table n c = some b) : a = b := by
  rcases Nat.le_total m n with later | earlier
  · have laterResult := result_persists c m (n - m) a first
    rw [Nat.add_sub_of_le later, second] at laterResult
    exact (Option.some.inj laterResult).symm
  · have laterResult := result_persists c n (m - n) b second
    rw [Nat.add_sub_of_le earlier, first] at laterResult
    exact Option.some.inj laterResult

private theorem exists_result (r : Request) :
    ∃ n, (run table n (initial r)).isSome = true := by
  obtain ⟨n, tape, actual, _, _⟩ := run_witness r
  exact ⟨n, by rw [actual]; rfl⟩

/-- Search the finite budgets of the actual table until it returns an outcome. -/
def firstBudget (r : Request) : Nat := Nat.find (exists_result r)

def TableStops (r : Request) (n : Nat) (tape : Tape) : Prop :=
  run table n (initial r) = some (.inr (true, tape))

def requestResult (r : Request) := accept r.context r.subject r.declared r.evidence

/-- Find the first result of the actual table at a configuration known to return. -/
def firstBudgetAt (c : Config) (hasResult : ∃ n, (run table n c).isSome = true) : Nat :=
  Nat.find hasResult

def FirstRunLaw (decode : Tape → Option (Except TypedSKProofAcceptance.Failure Unit)) : Prop :=
  ∀ (c : Config) (verdict : Except TypedSKProofAcceptance.Failure Unit)
    (hasResult : ∃ n, (run table n c).isSome = true),
    (∀ n, CircuitTick.circuitRun n c = run table n c) →
    (∃ n tape, run table n c = some (.inr (true, tape)) ∧ observation tape = some verdict) →
    (∀ n < firstBudgetAt c hasResult, run table n c = none) ∧
    ∃ tape, run table (firstBudgetAt c hasResult) c = some (.inr (true, tape)) ∧
      CircuitTick.circuitRun (firstBudgetAt c hasResult) c = some (.inr (true, tape)) ∧
      decode tape = some verdict

/-- Lift an actual true halt and its verdict to the least physical budget. -/
theorem first_budget_at : FirstRunLaw observation := by
  intro c verdict hasResult agrees witness
  constructor
  · intro n before
    cases seen : run table n c with
    | none => rfl
    | some result =>
      exact (Nat.find_min hasResult before (by rw [seen]; rfl)).elim
  · obtain ⟨n, tape, halt, decoded⟩ := witness
    have first := Nat.find_spec hasResult
    change (run table (firstBudgetAt c hasResult) c).isSome = true at first
    cases seen : run table (firstBudgetAt c hasResult) c with
    | none => simp only [seen, Option.isSome_none, Bool.false_eq_true] at first
    | some result =>
      have same := result_unique c (firstBudgetAt c hasResult) n result (.inr (true, tape)) seen halt
      subst result
      exact ⟨tape, rfl, (agrees _).trans seen, decoded⟩

def AcceptsWith (read : Tape → Option (Except TypedSKProofAcceptance.Failure Unit))
    (r : Request) : Prop :=
  ∃ budget tape, TableStops r budget tape ∧ read tape = some (.ok ())

/-- Every earlier budget is exhausted. At the first budget, the two actual
implementations halt with the same complete tape and the original verdict. -/
theorem first_budget_spec (r : Request) :
    (∀ n < firstBudget r, run table n (initial r) = none) ∧
    ∃ tape, run table (firstBudget r) (initial r) = some (.inr (true, tape)) ∧
      CircuitTick.circuitRun (firstBudget r) (initial r) = some (.inr (true, tape)) ∧
      observation tape = some (accept r.context r.subject r.declared r.evidence) := by
  obtain ⟨n, tape, halt, _, decode⟩ := run_witness r
  obtain ⟨earlier, resultTape, tableHalt, circuitHalt, read⟩ :=
    first_budget_at (initial r) (requestResult r) (exists_result r)
      (run_correct r).1 ⟨n, tape, halt, decode⟩
  exact ⟨earlier, resultTape, tableHalt, circuitHalt, read⟩

def SubmissionLaw (read : Tape → Option (Except TypedSKProofAcceptance.Failure Unit))
    : Prop := ∀ r : Request,
  AcceptsWith read r ↔ requestResult r = .ok ()

/-- Compare a submitted proof with the original acceptance on exactly that
request and the same two inner budgets. -/
theorem accepts_request_iff : SubmissionLaw observation := by
  unfold SubmissionLaw requestResult
  intro r
  constructor
  · rintro ⟨budget, tape, halted, observed⟩
    have exactResult := ((run_correct r).2 budget true tape (.inl halted)).2
    exact Option.some.inj (exactResult.symm.trans observed)
  · intro ok
    obtain ⟨tape, stopped, _, decoded⟩ := (first_budget_spec r).2
    exact ⟨firstBudget r, tape, stopped, by rw [decoded]; exact congrArg some ok⟩

def HasSubmission (read : Tape → Option (Except TypedSKProofAcceptance.Failure Unit))
    (Γ : List Ty) (t : Term) (a : Ty) : Prop :=
  ∃ e : Evidence, AcceptsWith read ⟨Γ, t, a, e⟩

def CanSubmit (read : Tape → Option (Except TypedSKProofAcceptance.Failure Unit))
    (Γ : List Ty) (a : Ty) : Prop :=
  ∃ (t : Term) (e : Evidence) (b : Nat) (tape : Tape),
    TableStops ⟨Γ, t, a, e⟩ b tape ∧ read tape = some (.ok ())

/-- For each fixed annotated term, there exists an accepted submission
exactly when the term has the specified type. -/
theorem accepts_iff_type (Γ : List Ty) (t : Term) (a : Ty) :
    HasSubmission observation Γ t a ↔ HasType Γ t a := by
  unfold HasSubmission
  rw [← accepted_iff_type Γ t a]
  exact exists_congr fun e => accepts_request_iff ⟨Γ, t, a, e⟩

/-- Quantifying the submitted term yields precisely Hilbert derivability. -/
theorem derives_iff_six_state (Γ : List Ty) (a : Ty) :
    Derives Γ a ↔ CanSubmit observation Γ a := by
  unfold CanSubmit
  rw [derives_iff_acceptance Γ a]
  exact exists_congr fun t => exists_congr fun e => (accepts_request_iff ⟨Γ, t, a, e⟩).symm

end D5.S3.Quantum.Algebra.AffineWalsh.TypedSKSixStateEquivalence
