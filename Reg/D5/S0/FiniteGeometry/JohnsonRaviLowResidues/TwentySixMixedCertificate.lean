import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixMixedCertificate
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixMixedCertificate

open _root_.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

noncomputable section

namespace checked_rows

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature (Unit) (fun _ => List Triple) (fun _ => Bool)

def actual : Realization signature :=
  realize signature (fun _ _ sizes => sizes.all checkSize) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => false) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := (List.range 41).all (fun m => R.readout () () (occupancies m)) = true

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have h0 := List.all_eq_true.mp h 0 (List.mem_range.mpr (by decide))
  exact Bool.noConfusion h0

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  exact ⟨(), [], [(0, 0, 0)], by decide +kernel +revert⟩

def family : Registration arena (type_of% (@D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed.checked_rows)) where
  actual := actual
  bridge := by simp only [arena, actual, realize, iff_self]
  variation := ⟨by simpa only [arena, actual, realize] using checked_rows, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed.checked_rows) (Realization signature) Unit Unit where
  unitName := `D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed.checked_rows.__information_unit
  realizationName := `Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixMixedCertificate.checked_rows.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ sizes => sizes.all checkSize) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixMixedCertificate
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg", "arg", "body"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end checked_rows

end

end Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixMixedCertificate
