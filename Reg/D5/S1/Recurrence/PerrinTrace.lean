import LeanInformationAuditInterface.Contract.Registration
import D5.S1.Recurrence.PerrinTrace
import Reg.Support.SingleDependentReadout

/-! Source-bound audits for the signed Perrin recurrence. -/

namespace Reg.D5.S1.Recurrence.PerrinTrace

open _root_.D5.S1.Recurrence.PerrinTrace
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℤ) (fun _ => ℤ)

def actual : Realization signature :=
  realize signature (fun _ _ n => signedPerrin n) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem signed_dependent : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  change signedPerrin 0 ≠ signedPerrin 1
  decide

abbrev agreementSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℤ)

def agreementActual : Realization agreementSignature :=
  realize agreementSignature
    (fun _ _ n => signedPerrin (n : ℤ)) (fun e => nomatch e)

def agreementRejected : Realization agreementSignature :=
  realize agreementSignature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem agreement_dependent :
    ObservationalDependence agreementSignature agreementActual := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  change signedPerrin 0 ≠ signedPerrin 1
  decide

abbrev arena : Arena where
  signature := signature
  Law R := ∀ n : ℤ, R.readout () () n = 0 ↔ n = 1

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact (show (0 : ℤ) ≠ 1 by decide) ((h 0).1 rfl)

def family : Registration arena (type_of% @signedPerrin_eq_zero_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨signedPerrin_eq_zero_iff, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := signed_dependent

def audit : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@signedPerrin_eq_zero_iff) (Realization signature) Type Unit where
  unitName := `Reg.D5.S1.Recurrence.PerrinTrace.auditUnit
  realizationName := `Reg.D5.S1.Recurrence.PerrinTrace.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => signedPerrin n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Recurrence.PerrinTrace
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

abbrev seedsArena : Arena where
  signature := signature
  Law R :=
    R.readout () () 0 = 3 ∧ signedPerrin 1 = 0 ∧ signedPerrin 2 = 2

private theorem seeds_rejected : ¬ seedsArena.Law rejected := by
  intro h
  exact (show (0 : ℤ) ≠ 3 by decide) h.1

def seedsFamily : Registration seedsArena (type_of% @signedPerrin_seeds) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨signedPerrin_seeds, rejected, seeds_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    seedsArena.Law actual rejected seeds_rejected
  dependence := signed_dependent

def seedsAudit : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@signedPerrin_seeds) (Realization signature) Type Unit where
  unitName := `Reg.D5.S1.Recurrence.PerrinTrace.seedsUnit
  realizationName := `Reg.D5.S1.Recurrence.PerrinTrace.seedsFamily
  realizationSource := none
  generated := false
  arena := .source ⟨seedsArena⟩
  objectArena := .source ⟨seedsArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source seedsArena ⟨seedsFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => signedPerrin n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Recurrence.PerrinTrace
    definition := none
    coordinates := #[]
    readouts := #[
      { path := #["fn", "arg", "fn", "arg"], stateBinder := 0,
        functionOperand := false, stateOperand := some #["arg"], booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

abbrev recurrenceArena : Arena where
  signature := signature
  Law R := ∀ n : ℤ,
    R.readout () () (n + 3) = signedPerrin (n + 1) + signedPerrin n

private theorem recurrence_rejected : ¬ recurrenceArena.Law rejected := by
  intro h
  have nonzero : (0 : ℤ) ≠ signedPerrin 1 + signedPerrin 0 := by decide
  exact nonzero (h 0)

def recurrenceFamily : Registration recurrenceArena (type_of% @signedPerrin_recurrence) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨signedPerrin_recurrence, rejected, recurrence_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    recurrenceArena.Law actual rejected recurrence_rejected
  dependence := signed_dependent

def recurrenceAudit : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@signedPerrin_recurrence) (Realization signature) Type Unit where
  unitName := `Reg.D5.S1.Recurrence.PerrinTrace.recurrenceUnit
  realizationName := `Reg.D5.S1.Recurrence.PerrinTrace.recurrenceFamily
  realizationSource := none
  generated := false
  arena := .source ⟨recurrenceArena⟩
  objectArena := .source ⟨recurrenceArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source recurrenceArena ⟨recurrenceFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => signedPerrin n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Recurrence.PerrinTrace
    definition := none
    coordinates := #[]
    readouts := #[
      { path := #["body", "fn", "arg"], stateBinder := 0,
        functionOperand := false, stateOperand := some #["arg"], booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

abbrev agreementArena : Arena where
  signature := agreementSignature
  Law R := ∀ n : ℕ, R.readout () () n = perrin n

private theorem agreement_rejected : ¬ agreementArena.Law agreementRejected := by
  intro h
  exact (show (0 : ℤ) ≠ perrin 0 by decide) (h 0)

def agreementFamily : Registration agreementArena (type_of% @signedPerrin_nat) where
  actual := agreementActual
  bridge := Iff.rfl
  variation := ⟨signedPerrin_nat, agreementRejected, agreement_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    agreementArena.Law agreementActual agreementRejected agreement_rejected
  dependence := agreement_dependent

def agreementAudit : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@signedPerrin_nat) (Realization agreementSignature) Type Unit where
  unitName := `Reg.D5.S1.Recurrence.PerrinTrace.agreementUnit
  realizationName := `Reg.D5.S1.Recurrence.PerrinTrace.agreementFamily
  realizationSource := none
  generated := false
  arena := .source ⟨agreementArena⟩
  objectArena := .source ⟨agreementArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source agreementArena ⟨agreementFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize agreementSignature
    (fun _ _ n => signedPerrin (n : ℤ)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Recurrence.PerrinTrace
    definition := none
    coordinates := #[]
    readouts := #[
      { path := #["body", "fn", "arg"], stateBinder := 0,
        functionOperand := false, stateOperand := none, booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S1.Recurrence.PerrinTrace
