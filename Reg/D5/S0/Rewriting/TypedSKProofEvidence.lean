import D5.S0.Rewriting.TypedSKProofEvidence
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Observe either extraction at a fixed context while changing the goal. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S0.Rewriting.TypedSKProofEvidence

open _root_.D5.S0.Rewriting.TypedSK (Ty Term HasType infer infer_iff)
open _root_.D5.S0.Rewriting.TypedSKProofEvidence
open _root_.D5.S0.Rewriting.TypedSKProofSearch (search)
open _root_.D5.S0.Rewriting.TypedSKProofAcceptance (Evidence readRun)
open _root_.D5.S0.Rewriting.TypedSKExecutableAcceptance (accept checkingTarget normalizingTarget)
open _root_.D5.S0.Rewriting.TypedSKCodec (encodeInput)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

noncomputable section

private def atom : Ty := .atom 0
private def identityGoal : Ty := .arr atom atom

private theorem identity_search : search [] identityGoal = true := by decide
private theorem atom_search : search [] atom = false := by decide

private theorem separates {Output : Type} (readout : List Ty → Ty → Option Output)
    (correct : ∀ Γ a, (∃ x, readout Γ a = some x) ↔ search Γ a = true) :
    readout [] atom ≠ readout [] identityGoal := by
  intro same
  obtain ⟨result, yes⟩ := (correct [] identityGoal).mpr identity_search
  have wrong := (correct [] atom).mp ⟨result, same.trans yes⟩
  rw [atom_search] at wrong
  cases wrong

private abbrev termSignature : Signature :=
  signature (List Ty) (fun _ => Ty) (fun _ => Option Term)

private def termActual : Realization termSignature :=
  realize termSignature (fun _ Γ a => extractTerm Γ a) (fun e => nomatch e)

private theorem termDepends : ObservationalDependence termSignature termActual := by
  intro role
  cases role
  exact ⟨[], atom, identityGoal, separates extractTerm extractTerm_iff_search⟩

namespace Typing

private def replacement : Realization termSignature :=
  realize termSignature (fun _ _ _ => some (.var 0)) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := termSignature
  Law O := ∀ (Γ : List Ty) (a : Ty) (t : Term),
    O.readout () Γ a = some t → HasType Γ t a

private theorem replacement_fails : ¬ arena.Law replacement := by
  intro law
  have typed := law [] atom (.var 0) rfl
  have inferred := (infer_iff [] (.var 0) atom).mpr typed
  cases inferred

def family : Registration arena (type_of% @extractTerm_typed) where
  actual := termActual
  bridge := Iff.rfl
  variation := ⟨@extractTerm_typed, replacement, replacement_fails⟩
  sensitivity := sensitivity arena.Law termActual replacement replacement_fails
  dependence := termDepends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@extractTerm_typed) (Realization termSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKProofEvidence.extractTerm_typed.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKProofEvidence.Typing.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize termSignature (fun _ Γ a => extractTerm Γ a) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKProofEvidence
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "domain", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Typing

namespace TermSearch

private def replacement : Realization termSignature :=
  realize termSignature (fun _ _ _ => none) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := termSignature
  Law O := ∀ (Γ : List Ty) (a : Ty),
    (∃ t, O.readout () Γ a = some t) ↔ search Γ a = true

private theorem replacement_fails : ¬ arena.Law replacement := by
  intro law
  obtain ⟨_, found⟩ := (law [] identityGoal).mpr identity_search
  cases found

def family : Registration arena (type_of% @extractTerm_iff_search) where
  actual := termActual
  bridge := Iff.rfl
  variation := ⟨@extractTerm_iff_search, replacement, replacement_fails⟩
  sensitivity := sensitivity arena.Law termActual replacement replacement_fails
  dependence := termDepends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@extractTerm_iff_search) (Realization termSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKProofEvidence.extractTerm_iff_search.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKProofEvidence.TermSearch.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize termSignature (fun _ Γ a => extractTerm Γ a) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKProofEvidence
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "arg", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end TermSearch

private abbrev evidenceSignature : Signature :=
  signature (List Ty) (fun _ => Ty) (fun _ => Option (Term × Evidence))

private def evidenceActual : Realization evidenceSignature :=
  realize evidenceSignature (fun _ Γ a => extract Γ a) (fun e => nomatch e)

private theorem evidenceDepends : ObservationalDependence evidenceSignature evidenceActual := by
  intro role
  cases role
  exact ⟨[], atom, identityGoal, separates extract extract_iff_search⟩

namespace Replay

private def zeroBudget : Evidence := ⟨0, 0, .var 0⟩

private def replacement : Realization evidenceSignature :=
  realize evidenceSignature (fun _ _ _ => some (.var 0, zeroBudget)) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := evidenceSignature
  Law O := ∀ (Γ : List Ty) (a : Ty) (t : Term) (e : Evidence),
    O.readout () Γ a = some (t, e) →
      accept Γ t a e = .ok () ∧
        (∀ fuel < e.checkingFuel,
          readRun checkingTarget fuel (encodeInput Γ t) = .error .fuel) ∧
        (∀ fuel < e.evaluationFuel,
          readRun normalizingTarget fuel (encodeInput Γ t) = .error .fuel)

private theorem replacement_fails : ¬ arena.Law replacement := by
  intro law
  have accepted := (law [] atom (.var 0) zeroBudget rfl).1
  have exhausted : accept [] (.var 0) atom zeroBudget = .error (.checkRun .fuel) := rfl
  rw [exhausted] at accepted
  cases accepted

def family : Registration arena (type_of% @extract_valid) where
  actual := evidenceActual
  bridge := Iff.rfl
  variation := ⟨@extract_valid, replacement, replacement_fails⟩
  sensitivity := sensitivity arena.Law evidenceActual replacement replacement_fails
  dependence := evidenceDepends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@extract_valid) (Realization evidenceSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKProofEvidence.extract_valid.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKProofEvidence.Replay.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize evidenceSignature (fun _ Γ a => extract Γ a) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKProofEvidence
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "domain", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Replay

namespace EvidenceSearch

private def replacement : Realization evidenceSignature :=
  realize evidenceSignature (fun _ _ _ => none) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := evidenceSignature
  Law O := ∀ (Γ : List Ty) (a : Ty),
    (∃ result, O.readout () Γ a = some result) ↔ search Γ a = true

private theorem replacement_fails : ¬ arena.Law replacement := by
  intro law
  obtain ⟨_, found⟩ := (law [] identityGoal).mpr identity_search
  cases found

def family : Registration arena (type_of% @extract_iff_search) where
  actual := evidenceActual
  bridge := Iff.rfl
  variation := ⟨@extract_iff_search, replacement, replacement_fails⟩
  sensitivity := sensitivity arena.Law evidenceActual replacement replacement_fails
  dependence := evidenceDepends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@extract_iff_search) (Realization evidenceSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKProofEvidence.extract_iff_search.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKProofEvidence.EvidenceSearch.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize evidenceSignature (fun _ Γ a => extract Γ a) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKProofEvidence
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "arg", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end EvidenceSearch

end
end Reg.D5.S0.Rewriting.TypedSKProofEvidence
