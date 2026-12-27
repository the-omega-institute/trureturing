import D5.S0.Rewriting.TypedSKCodec
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S0.Rewriting.TypedSKCodec

open _root_.D5.S0.Rewriting.TypedSK
open _root_.D5.S0.Rewriting.TypedSKCodec
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

set_option autoImplicit false

noncomputable section

namespace Check

private abbrev readoutSignature : Signature :=
  signature (List Ty) (fun _ => Term) (fun _ => Result)

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ Γ t => check Γ t) (fun e => nomatch e)

private def rejected : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => Result.rejected) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ (Γ : List Ty) (t : Term),
    O.readout () Γ t = (match infer Γ t with
      | none => .rejected
      | some a => .accepted a)

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro law
  have h := law [] (.k (.atom 0) (.atom 0))
  change Result.rejected = Result.accepted _ at h
  cases h

private theorem actual_depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  refine ⟨[], .var 0, .k (.atom 0) (.atom 0), ?_⟩
  change check [] (.var 0) ≠ check [] (.k (.atom 0) (.atom 0))
  rw [check_eq_infer, check_eq_infer]
  intro h
  cases h

def family : Registration arena (type_of% @check_eq_infer) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@check_eq_infer, rejected, rejected_fails⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_fails
  dependence := actual_depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@check_eq_infer) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKCodec.check_eq_infer.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKCodec.Check.family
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
    (fun _ Γ t => check Γ t) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKCodec
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Check

namespace InputRoundtrip

private abbrev readoutSignature : Signature :=
  signature (List Ty) (fun _ => Term) (fun _ => Option (List Ty × Term))

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ Γ t => decodeInput (encodeInput Γ t)) (fun e => nomatch e)

private def erased : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => none) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ (Γ : List Ty) (t : Term), O.readout () Γ t = some (Γ, t)

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have h := law [] (.var 0)
  change none = some ([], Term.var 0) at h
  cases h

private theorem actual_depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  refine ⟨[], .var 0, .var 1, ?_⟩
  change decodeInput (encodeInput [] (.var 0)) ≠ decodeInput (encodeInput [] (.var 1))
  rw [decodeInput_encodeInput, decodeInput_encodeInput]
  intro h
  cases h

def family : Registration arena (type_of% @decodeInput_encodeInput) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@decodeInput_encodeInput, erased, erased_fails⟩
  sensitivity := sensitivity arena.Law actual erased erased_fails
  dependence := actual_depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@decodeInput_encodeInput) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKCodec.decodeInput_encodeInput.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKCodec.InputRoundtrip.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature (fun _ Γ t => decodeInput (encodeInput Γ t)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKCodec
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end InputRoundtrip

namespace ResultRoundtrip

private abbrev readoutSignature : Signature :=
  signature Unit (fun _ => Result) (fun _ => Option Result)

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ _ result => decodeResult (encodeResult result)) (fun e => nomatch e)

private def erased : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => none) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ (result : Result), O.readout () () result = some result

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have h := law .rejected
  change none = some Result.rejected at h
  cases h

private theorem actual_depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  refine ⟨(), .malformed, .rejected, ?_⟩
  change decodeResult (encodeResult .malformed) ≠ decodeResult (encodeResult .rejected)
  rw [decodeResult_encodeResult, decodeResult_encodeResult]
  intro h
  cases h

def family : Registration arena (type_of% @decodeResult_encodeResult) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@decodeResult_encodeResult, erased, erased_fails⟩
  sensitivity := sensitivity arena.Law actual erased erased_fails
  dependence := actual_depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@decodeResult_encodeResult) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKCodec.decodeResult_encodeResult.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKCodec.ResultRoundtrip.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature (fun _ _ result => decodeResult (encodeResult result)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKCodec
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ResultRoundtrip

namespace InputCheck

private abbrev readoutSignature : Signature :=
  signature (List Ty) (fun _ => Term) (fun _ => Result)

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ Γ t => checkInput (encodeInput Γ t)) (fun e => nomatch e)

private def erased : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => Result.malformed) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ (Γ : List Ty) (t : Term),
    O.readout () Γ t = (match infer Γ t with
      | none => .rejected
      | some a => .accepted a)

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have h := law [] (.var 0)
  change Result.malformed = Result.rejected at h
  cases h

private theorem actual_depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  refine ⟨[], .var 0, .k (.atom 0) (.atom 0), ?_⟩
  change checkInput (encodeInput [] (.var 0)) ≠
    checkInput (encodeInput [] (.k (.atom 0) (.atom 0)))
  rw [checkInput_encodeInput, checkInput_encodeInput]
  intro h
  cases h

def family : Registration arena (type_of% @checkInput_encodeInput) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@checkInput_encodeInput, erased, erased_fails⟩
  sensitivity := sensitivity arena.Law actual erased erased_fails
  dependence := actual_depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@checkInput_encodeInput) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKCodec.checkInput_encodeInput.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKCodec.InputCheck.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature (fun _ Γ t => checkInput (encodeInput Γ t)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKCodec
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end InputCheck

namespace CanonicalInput

private abbrev readoutSignature : Signature :=
  signature Unit (fun _ => Bits) (fun _ => Option (List Ty × Term))

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ _ bits => decodeInput bits) (fun e => nomatch e)

private def erased : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => none) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ (input : Bits) (Γ : List Ty) (t : Term), O.readout () () input = some (Γ, t) ↔ input = encodeInput Γ t

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have h := (law (encodeInput [] (.var 0)) [] (.var 0)).mpr rfl
  change none = some ([], Term.var 0) at h
  cases h

private theorem actual_depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  refine ⟨(), encodeInput [] (.var 0), encodeInput [] (.var 1), ?_⟩
  change decodeInput (encodeInput [] (.var 0)) ≠ decodeInput (encodeInput [] (.var 1))
  rw [decodeInput_encodeInput, decodeInput_encodeInput]
  intro h
  cases h

def family : Registration arena (type_of% @decodeInput_exact) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@decodeInput_exact, erased, erased_fails⟩
  sensitivity := sensitivity arena.Law actual erased erased_fails
  dependence := actual_depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@decodeInput_exact) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKCodec.decodeInput_exact.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKCodec.CanonicalInput.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature (fun _ _ bits => decodeInput bits) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKCodec
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end CanonicalInput

namespace CanonicalResult

private abbrev readoutSignature : Signature :=
  signature Unit (fun _ => Bits) (fun _ => Option Result)

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ _ bits => decodeResult bits) (fun e => nomatch e)

private def erased : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => none) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ (output : Bits) (result : Result), O.readout () () output = some result ↔ output = encodeResult result

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have h := (law (encodeResult .rejected) .rejected).mpr rfl
  change none = some Result.rejected at h
  cases h

private theorem actual_depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  refine ⟨(), encodeResult .malformed, encodeResult .rejected, ?_⟩
  change decodeResult (encodeResult .malformed) ≠ decodeResult (encodeResult .rejected)
  rw [decodeResult_encodeResult, decodeResult_encodeResult]
  intro h
  cases h

def family : Registration arena (type_of% @decodeResult_exact) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@decodeResult_exact, erased, erased_fails⟩
  sensitivity := sensitivity arena.Law actual erased erased_fails
  dependence := actual_depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@decodeResult_exact) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKCodec.decodeResult_exact.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKCodec.CanonicalResult.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature (fun _ _ bits => decodeResult bits) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKCodec
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end CanonicalResult

namespace BuildSound

private abbrev readoutSignature : Signature :=
  signature Token (fun _ => List Frame) (fun _ => Option (List Frame))

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ token stack => build token stack) (fun e => nomatch e)

private def emptied : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => some []) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ {t : Token} {stack next : List Frame},
    O.readout () t stack = some next → stackTokens next = stackTokens stack ++ [t]

private theorem emptied_fails : ¬ arena.Law emptied := by
  intro law
  have impossible := law (t := .atom 0) (stack := []) (next := []) rfl
  change ([] : List Token) = [.atom 0] at impossible
  cases impossible

private theorem actual_depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  refine ⟨.atom 0, [], [.term (.var 0)], ?_⟩
  intro same
  change build (.atom 0) [] = build (.atom 0) [.term (.var 0)] at same
  have sizes : (some 1 : Option Nat) = some 2 := congrArg (Option.map List.length) same
  cases sizes

def family : Registration arena (type_of% @build_sound) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@build_sound, emptied, emptied_fails⟩
  sensitivity := sensitivity arena.Law actual emptied emptied_fails
  dependence := actual_depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@build_sound) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKCodec.build_sound.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKCodec.BuildSound.family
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
    (fun _ token stack => build token stack) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKCodec
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "domain", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end BuildSound

end
end Reg.D5.S0.Rewriting.TypedSKCodec
