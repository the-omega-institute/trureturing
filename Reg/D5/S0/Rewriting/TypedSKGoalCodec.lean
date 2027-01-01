import D5.S0.Rewriting.TypedSKGoalCodec
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S0.Rewriting.TypedSKGoalCodec

open _root_.D5.S0.Rewriting.TypedSK (Ty)
open _root_.D5.S0.Rewriting.TypedSKGoalCodec
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

noncomputable section

private abbrev readoutSignature : Signature :=
  signature Unit (fun _ => Nat) (fun _ => Option (List Ty × Ty))

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ _ code => decode code) (fun e => nomatch e)

private def erased : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => none) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ (code : Nat) (Γ : List Ty) (a : Ty),
    O.readout () () code = some (Γ, a) ↔ code = encode Γ a

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have bad := (law (encode [] (.atom 0)) [] (.atom 0)).mpr rfl
  change none = some (([], .atom 0) : List Ty × Ty) at bad
  cases bad

private theorem actual_depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  refine ⟨(), encode [] (.atom 0), encode [.atom 0] (.atom 0), ?_⟩
  change decode (encode [] (.atom 0)) ≠ decode (encode [.atom 0] (.atom 0))
  rw [(decode_exact _ _ _).mpr rfl, (decode_exact _ _ _).mpr rfl]
  intro h
  cases h

def family : Registration arena (type_of% @decode_exact) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@decode_exact, erased, erased_fails⟩
  sensitivity := sensitivity arena.Law actual erased erased_fails
  dependence := actual_depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@decode_exact) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKGoalCodec.decode_exact.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKGoalCodec.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature (fun _ _ code => decode code) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKGoalCodec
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

end

end Reg.D5.S0.Rewriting.TypedSKGoalCodec
