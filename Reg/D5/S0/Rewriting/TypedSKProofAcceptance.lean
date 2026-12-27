import D5.S0.Rewriting.TypedSKExecutableAcceptance
import D5.S0.Rewriting.TypedSKProofAcceptance
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Register the generic replay laws using the two concrete SK targets. -/

set_option autoImplicit false

namespace Reg.D5.S0.Rewriting.TypedSKProofAcceptance

open _root_.D5.S0.Rewriting.TypedSK (Ty Term HasType Derives)
open _root_.D5.S0.Rewriting.TypedSK.Normalization (step?)
open _root_.D5.S0.Rewriting.TypedSKProofAcceptance
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

noncomputable section

open _root_.D5.S0.Rewriting.TypedSKExecutableAcceptance (checkingTarget checker_replay)
open _root_.D5.S0.Rewriting.TypedSKCodec (encodeInput decodeInput decodeInput_encodeInput)
open _root_.D5.S0.Rewriting.TypedSKNormalizerReplay (target complete_replay)

open _root_.D5.S0.Computability
open _root_.D5.S0.Rewriting

private def word : List Bool :=
  [true, true, false, false, false, false, false, true, true, true, false, true, false, false]

private theorem stackHalt :
    (Complexity.StackMachine.runInput TypedSKSharedLoop.machine 186 word).map
      (fun out => (out.1, out.2 0)) = some (true, word) := by decide +kernel

private theorem beforeHalt :
    (Complexity.StackMachine.runInput TypedSKSharedLoop.machine 185 word).isSome = false := by
  decide +kernel

private theorem concreteWitness : ExecutionContract checkingTarget target := by
  constructor
  · intro Γ t a fuel h
    exact (checker_replay Γ t a).mp ⟨fuel, h⟩
  · intro Γ t a h
    exact (checker_replay Γ t a).mpr h
  · intro Γ t a claimed fuel typed accepted
    obtain ⟨steps, normal, time, ran, irreducible, _, _, _, replay⟩ :=
      complete_replay Γ t a typed
    have observed := replay fuel
    change readRun target fuel (encodeInput Γ t) = _ at observed
    by_cases fits : time ≤ fuel
    · rw [ite_eq_left fits, accepted] at observed
      have code := congrArg Prod.snd (Except.ok.inj observed)
      have decoded := congrArg decodeInput code
      rw [decodeInput_encodeInput, decodeInput_encodeInput] at decoded
      have same : claimed = normal := congrArg Prod.snd (Option.some.inj decoded)
      subst claimed
      exact ⟨steps, ran, irreducible⟩
    · rw [ite_eq_right fits, accepted] at observed
      cases observed
  · intro Γ t a claimed steps typed path normal
    obtain ⟨_, _, time, _, _, _, unique, _, replay⟩ :=
      complete_replay Γ t a typed
    have observed := replay time
    rw [ite_eq_left (Nat.le_refl _), ← unique steps claimed path normal] at observed
    exact ⟨time, observed⟩

private def context : List Ty := [.atom 0]

private theorem typedVar : HasType context (.var 0) (.atom 0) := .var rfl

private def emptyEvidence : Evidence := ⟨0, 0, .var 0⟩

private theorem approvedEvidence :
    ∃ e, accept checkingTarget target context (.var 0) (.atom 0) e = .ok () :=
  (_root_.D5.S0.Rewriting.TypedSKExecutableAcceptance.accepted_iff_type
    context (.var 0) (.atom 0)).mpr typedVar

private theorem distinguishEvidence (e : Evidence)
    (approved : accept checkingTarget target context (.var 0) (.atom 0) e = .ok ()) :
    accept checkingTarget target context (.var 0) (.atom 0) emptyEvidence ≠
      accept checkingTarget target context (.var 0) (.atom 0) e := by
  intro same
  have zero : accept checkingTarget target context (.var 0) (.atom 0)
      emptyEvidence = .error (.checkRun .fuel) := rfl
  have impossible := zero.symm.trans (same.trans approved)
  cases impossible

private abbrev Parameters :=
  Σ k : Nat, Σ l : Nat, Σ _ : Target k, Σ _ : Target l, Σ _ : List Ty, Σ _ : Term, Ty

private abbrev readoutSignature : Signature :=
  signature Parameters (fun _ => Evidence) (fun _ => Except Failure Unit)

private def actual : Realization readoutSignature :=
  realize readoutSignature
    (fun _ p evidence =>
      accept p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2 evidence)
    (fun e => nomatch e)

private def approvesAll : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => .ok ()) (fun e => nomatch e)

private def rejectsAll : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => .error .checkRejected) (fun e => nomatch e)

private theorem actualDepends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  obtain ⟨e, approved⟩ := approvedEvidence
  exact ⟨⟨_, _, checkingTarget, target, context, .var 0, .atom 0⟩,
    emptyEvidence, e, distinguishEvidence e approved⟩

namespace Sound

private abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ {k l : Nat} {checker : Target k} {evaluator : Target l}
    (_valid : ExecutionContract checker evaluator) (Γ : List Ty) (t : Term) (a : Ty) (e : Evidence),
    O.readout () ⟨k, l, checker, evaluator, Γ, t, a⟩ e = .ok () →
      HasType Γ t a ∧ HasType Γ e.normal a ∧ step? e.normal = none

private theorem approvesAllFails : ¬ arena.Law approvesAll := by
  intro law
  have impossible := (law concreteWitness [] (.var 0) (.atom 0) emptyEvidence rfl).1
  cases impossible with
  | var outOfScope => cases outOfScope

def family : Registration arena (type_of% @accept_sound) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@accept_sound, approvesAll, approvesAllFails⟩
  sensitivity := sensitivity arena.Law actual approvesAll approvesAllFails
  dependence := actualDepends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@accept_sound) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKProofAcceptance.accept_sound.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKProofAcceptance.Sound.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature
    (fun _ p evidence =>
      accept p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2 evidence)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKProofAcceptance
    definition := none
    coordinates := #[0, 1, 2, 3, 5, 6, 7]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "domain", "fn", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Sound

namespace Completeness

private abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ {k l : Nat} {checker : Target k} {evaluator : Target l}
    (_valid : ExecutionContract checker evaluator) (Γ : List Ty) (t : Term) (a : Ty),
    (∃ e, O.readout () ⟨k, l, checker, evaluator, Γ, t, a⟩ e = .ok ()) ↔ HasType Γ t a

private theorem rejectsAllFails : ¬ arena.Law rejectsAll := by
  intro law
  obtain ⟨e, impossible⟩ := (law concreteWitness context (.var 0) (.atom 0)).mpr typedVar
  cases impossible

def family : Registration arena (type_of% @accepted_iff_type) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@accepted_iff_type, rejectsAll, rejectsAllFails⟩
  sensitivity := sensitivity arena.Law actual rejectsAll rejectsAllFails
  dependence := actualDepends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@accepted_iff_type) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKProofAcceptance.accepted_iff_type.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKProofAcceptance.Completeness.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature
    (fun _ p evidence =>
      accept p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2 evidence)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKProofAcceptance
    definition := none
    coordinates := #[0, 1, 2, 3, 5, 6, 7]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "arg", "body", "fn", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Completeness

namespace Derivability

private abbrev Parameters :=
  Σ k : Nat, Σ l : Nat, Σ _ : Target k, Σ _ : Target l, Σ _ : List Ty, Σ _ : Ty, Term

private abbrev readoutSignature : Signature :=
  signature Parameters (fun _ => Evidence) (fun _ => Except Failure Unit)

private def actual : Realization readoutSignature :=
  realize readoutSignature
    (fun _ p evidence =>
      accept p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.2 p.2.2.2.2.2.1 evidence)
    (fun e => nomatch e)

private def rejectsAll : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => .error .checkRejected) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ {k l : Nat} {checker : Target k} {evaluator : Target l}
    (_valid : ExecutionContract checker evaluator) (Γ : List Ty) (a : Ty),
    Derives Γ a ↔ ∃ t e, O.readout () ⟨k, l, checker, evaluator, Γ, a, t⟩ e = .ok ()

private theorem rejectsAllFails : ¬ arena.Law rejectsAll := by
  intro law
  have derivation : Derives context (.atom 0) := .hyp (by simp [context])
  obtain ⟨t, e, impossible⟩ := (law concreteWitness context (.atom 0)).mp derivation
  cases impossible

private theorem actualDepends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  obtain ⟨e, approved⟩ := approvedEvidence
  exact ⟨⟨_, _, checkingTarget, target, context, .atom 0, .var 0⟩,
    emptyEvidence, e, distinguishEvidence e approved⟩

def family : Registration arena (type_of% @derives_iff_acceptance) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@derives_iff_acceptance, rejectsAll, rejectsAllFails⟩
  sensitivity := sensitivity arena.Law actual rejectsAll rejectsAllFails
  dependence := actualDepends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@derives_iff_acceptance) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKProofAcceptance.derives_iff_acceptance.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKProofAcceptance.Derivability.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature
    (fun _ p evidence =>
      accept p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.2 p.2.2.2.2.2.1 evidence)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKProofAcceptance
    definition := none
    coordinates := #[0, 1, 2, 3, 5, 6, 7]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "arg", "arg", "body", "arg", "body", "fn", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Derivability

namespace Uniqueness

private abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ {k l : Nat} (checker : Target k) (evaluator : Target l)
    (Γ : List Ty) (t : Term) (a a' : Ty) (e e' : Evidence),
    O.readout () ⟨k, l, checker, evaluator, Γ, t, a⟩ e = .ok () →
      accept checker evaluator Γ t a' e' = .ok () → a = a' ∧ e.normal = e'.normal

private theorem approvesAllFails : ¬ arena.Law approvesAll := by
  intro law
  obtain ⟨e, approved⟩ := approvedEvidence
  have impossible : (Ty.atom 1) = .atom 0 :=
    (law checkingTarget target context (.var 0) (.atom 1) (.atom 0)
      emptyEvidence e rfl approved).1
  exact (by decide : Ty.atom 1 ≠ Ty.atom 0) impossible

def family : Registration arena (type_of% @replay_conclusions_unique) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@replay_conclusions_unique, approvesAll, approvesAllFails⟩
  sensitivity := sensitivity arena.Law actual approvesAll approvesAllFails
  dependence := actualDepends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@replay_conclusions_unique) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKProofAcceptance.replay_conclusions_unique.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKProofAcceptance.Uniqueness.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature
    (fun _ p evidence =>
      accept p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2 evidence)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKProofAcceptance
    definition := none
    coordinates := #[0, 1, 2, 3, 4, 5, 6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "domain", "fn", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Uniqueness

end
end Reg.D5.S0.Rewriting.TypedSKProofAcceptance
