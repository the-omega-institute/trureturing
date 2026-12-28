import D5.S0.Rewriting.TypedSKValueCodec
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S0.Rewriting.TypedSKValueCodec

open _root_.D5.S0.Rewriting.TypedSKCodec (Bits)
open _root_.D5.S0.Rewriting.TypedSKValueCodec
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

noncomputable section

namespace CanonicalBits

private abbrev readoutSignature : Signature :=
  signature Unit (fun _ => Nat) (fun _ => Option (Bits))

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ _ code => bitDecode code) (fun e => nomatch e)

private def erased : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => none) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ (code : Nat) (value : Bits),
    O.readout () () code = some value ↔ code = bitCode value

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have bad := (law (bitCode []) []).mpr rfl
  change none = some ([] : Bits) at bad
  cases bad

private theorem actual_depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  refine ⟨(), bitCode [], bitCode [false], ?_⟩
  change bitDecode (bitCode []) ≠ bitDecode (bitCode [false])
  rw [(bitDecode_exact _ []).mpr rfl, (bitDecode_exact _ [false]).mpr rfl]
  intro h
  cases h

def family : Registration arena (type_of% @bitDecode_exact) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@bitDecode_exact, erased, erased_fails⟩
  sensitivity := sensitivity arena.Law actual erased erased_fails
  dependence := actual_depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@bitDecode_exact) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKValueCodec.bitDecode_exact.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKValueCodec.CanonicalBits.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature (fun _ _ code => bitDecode code) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKValueCodec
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

end CanonicalBits

namespace CanonicalInput

private abbrev readoutSignature : Signature :=
  signature Unit (fun _ => Nat) (fun _ => Option (Bits × Nat))

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ _ code => unpackInput code) (fun e => nomatch e)

private def erased : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => none) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ (code : Nat) (value : Bits × Nat),
    O.readout () () code = some value ↔ code = packInput value

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have bad := (law (packInput ([], 0)) ([], 0)).mpr rfl
  change none = some (([], 0) : Bits × Nat) at bad
  cases bad

private theorem actual_depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  refine ⟨(), packInput ([], 0), packInput ([], 1), ?_⟩
  change unpackInput (packInput ([], 0)) ≠ unpackInput (packInput ([], 1))
  rw [(unpackInput_exact _ ([], 0)).mpr rfl, (unpackInput_exact _ ([], 1)).mpr rfl]
  intro h
  cases h

def family : Registration arena (type_of% @unpackInput_exact) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@unpackInput_exact, erased, erased_fails⟩
  sensitivity := sensitivity arena.Law actual erased erased_fails
  dependence := actual_depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@unpackInput_exact) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKValueCodec.unpackInput_exact.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKValueCodec.CanonicalInput.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature (fun _ _ code => unpackInput code) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKValueCodec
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

end CanonicalInput

namespace CanonicalRun

private abbrev readoutSignature : Signature :=
  signature Unit (fun _ => Nat) (fun _ => Option (RunResult))

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ _ code => unpackRun code) (fun e => nomatch e)

private def erased : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => none) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ (code : Nat) (value : RunResult),
    O.readout () () code = some value ↔ code = packRun value

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have bad := (law (packRun (.error .fuel)) (.error .fuel)).mpr rfl
  change none = some ((.error .fuel) : RunResult) at bad
  cases bad

private theorem actual_depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  refine ⟨(), packRun (.error .fuel), packRun (.error (.fault .state)), ?_⟩
  change unpackRun (packRun (.error .fuel)) ≠ unpackRun (packRun (.error (.fault .state)))
  rw [(unpackRun_exact _ (.error .fuel)).mpr rfl, (unpackRun_exact _ (.error (.fault .state))).mpr rfl]
  intro h
  cases h

def family : Registration arena (type_of% @unpackRun_exact) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@unpackRun_exact, erased, erased_fails⟩
  sensitivity := sensitivity arena.Law actual erased erased_fails
  dependence := actual_depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@unpackRun_exact) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKValueCodec.unpackRun_exact.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKValueCodec.CanonicalRun.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature (fun _ _ code => unpackRun code) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKValueCodec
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

end CanonicalRun

namespace BitCodeInjection

private abbrev readoutSignature : Signature :=
  signature Unit (fun _ => Bits) (fun _ => Nat)

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ _ bits => bitCode bits) (fun e => nomatch e)

private def erased : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := readoutSignature
  Law O := Function.Injective (O.readout () ())

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have bad : ([] : Bits) = [false] := law rfl
  cases bad

private theorem actual_depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  refine ⟨(), [], [false], ?_⟩
  change bitCode [] ≠ bitCode [false]
  rw [show bitCode [] = 0 by decide, show bitCode [false] = 2 by decide]
  decide

def family : Registration arena (type_of% @bitCode_injective) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@bitCode_injective, erased, erased_fails⟩
  sensitivity := sensitivity arena.Law actual erased erased_fails
  dependence := actual_depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@bitCode_injective) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKValueCodec.bitCode_injective.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKValueCodec.BitCodeInjection.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature (fun _ _ bits => bitCode bits) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKValueCodec
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end BitCodeInjection

namespace RunPackingInjection

private abbrev readoutSignature : Signature :=
  signature Unit (fun _ => RunResult) (fun _ => Nat)

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ _ result => packRun result) (fun e => nomatch e)

private def erased : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := readoutSignature
  Law O := Function.Injective (O.readout () ())

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have bad : (.ok (false, []) : RunResult) = .ok (true, []) := law rfl
  have decision : false = true := congrArg Prod.fst (Except.ok.inj bad)
  cases decision

private theorem actual_depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  refine ⟨(), .ok (false, []), .ok (true, []), ?_⟩
  change packRun (.ok (false, [])) ≠ packRun (.ok (true, []))
  rw [show packRun (.ok (false, [])) = 20 by decide,
    show packRun (.ok (true, [])) = 30 by decide]
  decide

def family : Registration arena (type_of% @packRun_injective) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@packRun_injective, erased, erased_fails⟩
  sensitivity := sensitivity arena.Law actual erased erased_fails
  dependence := actual_depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@packRun_injective) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKValueCodec.packRun_injective.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKValueCodec.RunPackingInjection.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature (fun _ _ result => packRun result) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKValueCodec
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end RunPackingInjection

end
end Reg.D5.S0.Rewriting.TypedSKValueCodec
