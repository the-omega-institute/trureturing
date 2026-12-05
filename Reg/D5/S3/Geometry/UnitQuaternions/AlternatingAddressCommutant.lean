import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Geometry.UnitQuaternions.AlternatingAddressCommutant

namespace Reg.D5.S3.Geometry.UnitQuaternions.AlternatingAddressCommutant

noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open _root_.D5.S3.Geometry.UnitQuaternions.ConeAddressCommutants
open _root_.D5.S3.Geometry.UnitQuaternions.AlternatingAddressCommutant
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support
open LeanInformationAudit


private abbrev signature := SingleDependentReadout.signature Unit
  (fun _ => Equiv.Perm Corner) (fun _ => Equiv.Perm Address)

private def actual : Realization signature :=
  realize signature (fun _ _ => transport) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ A : Operator,
    A ∈ fixedAlgebra (fun q : alternatingGroup Corner => (q : Equiv.Perm Corner)) ↔
    ∀ p : Equiv.Perm Corner,
      (R.readout () () p).permMatrix ℚ * A = A * (transport p).permMatrix ℚ

private def translation := normalMove ((1, 0) : Corner)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have eq := (h 1).mp (Subalgebra.one_mem _) translation
  change (1 : Equiv.Perm Address).permMatrix ℚ * 1 = 1 * (transport translation).permMatrix ℚ at eq
  have entry := congrArg (fun A : Operator => A 0 0) eq
  exact (by decide +kernel :
    ¬ (((1 : Equiv.Perm Address).permMatrix ℚ * (1 : Operator)) 0 0 =
      ((1 : Operator) * (transport translation).permMatrix ℚ) 0 0)) entry

def family : Registration arena (type_of% (@alternating_commutes_iff)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨alternating_commutes_iff, rejected, rejected_law⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := by
    rintro ⟨⟩
    refine ⟨(), 1, translation, ?_⟩
    intro eq
    have image := congrArg (fun p : Equiv.Perm Address => p 0) eq
    exact (by decide +kernel : (transport (1 : Equiv.Perm Corner)) 0 ≠ (transport translation) 0) image

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@alternating_commutes_iff) (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.AlternatingAddressCommutant.alternating_commutes_iff.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.AlternatingAddressCommutant.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ => transport) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.AlternatingAddressCommutant
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "body", "fn", "arg", "fn", "arg", "fn", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Geometry.UnitQuaternions.AlternatingAddressCommutant
