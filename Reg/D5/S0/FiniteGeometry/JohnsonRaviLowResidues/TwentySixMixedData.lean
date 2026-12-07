import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixMixedData
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixMixedData

open _root_.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

noncomputable section

namespace checked_geometry

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature (Unit) (fun _ => List Profile) (fun _ => Bool)

def actual : Realization signature :=
  realize signature (fun _ _ ps => ps.all (fun p => !realized p)) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => false) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := R.readout () () (minorityProfiles) = true

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact Bool.noConfusion h

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨(), [], [(0, 0, 0, 0, 0)], ?_⟩
  have fails : (fun xs : List Profile => xs.all (fun p => !realized p)) [(0, 0, 0, 0, 0)] = false := by
    decide +kernel
  change true ≠ (fun xs : List Profile => xs.all (fun p => !realized p)) [(0, 0, 0, 0, 0)]
  rw [fails]
  decide

def family : Registration arena (type_of% (@D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed.checked_geometry)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@checked_geometry, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed.checked_geometry) (Realization signature) Unit Unit where
  unitName := `D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed.checked_geometry.__information_unit
  realizationName := `Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixMixedData.checked_geometry.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ ps => ps.all (fun p => !realized p)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixMixedData
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end checked_geometry

end

end Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixMixedData
