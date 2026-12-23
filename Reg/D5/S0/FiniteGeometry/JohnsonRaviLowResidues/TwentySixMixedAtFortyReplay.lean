import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixMixedAtFortyReplay
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixMixedAtFortyReplay

open _root_.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

noncomputable section

namespace checkSizes_of_filter

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature (Unit) (fun _ => List Triple) (fun _ => Bool)

def actual : Realization signature :=
  realize signature (fun _ _ sizes => sizes.all checkSize) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => false) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ {sizes : List Triple} (_h : (sizes.filter quick).all checkSize = true),
    R.readout () () sizes = true

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact Bool.noConfusion (@h [] rfl)

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  exact ⟨(), [], [(0, 0, 0)], by decide +kernel +revert⟩

def family : Registration arena (type_of% (@D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed.checkSizes_of_filter)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@checkSizes_of_filter, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed.checkSizes_of_filter) (Realization signature) Unit Unit where
  unitName := `D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed.checkSizes_of_filter.__information_unit
  realizationName := `Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixMixedAtFortyReplay.checkSizes_of_filter.family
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
    owner := `D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixMixedAtFortyReplay
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end checkSizes_of_filter

namespace checkAxes_of_masks

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature (Σ _ : Triple, Triple) (fun _ => List Triple) (fun _ => Bool)

def actual : Realization signature :=
  realize signature (fun _ p ds => checkAxes p.1 p.2 ds) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => false) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ {sizes totals : Triple} {ds : List Triple}
    {directions pairs : Nat}
    (_hdir : directionsCovered ds directions = true)
    (_hpairs : pairsCovered ds pairs = true)
    (_hcheck : checkAxesWithMasks sizes totals ds directions pairs = true),
    R.readout () ⟨sizes, totals⟩ ds = true

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact Bool.noConfusion (@h (0, 0, 0) (0, 0, 0) [] 0 0 rfl rfl rfl)

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  exact ⟨⟨(0, 0, 0), (0, 0, 0)⟩, [], [(0, 0, 0)], by decide +kernel +revert⟩

def family : Registration arena (type_of% (@D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed.checkAxes_of_masks)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@checkAxes_of_masks, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed.checkAxes_of_masks) (Realization signature) Unit Unit where
  unitName := `D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed.checkAxes_of_masks.__information_unit
  realizationName := `Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixMixedAtFortyReplay.checkAxes_of_masks.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p ds => checkAxes p.1 p.2 ds) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixMixedAtFortyReplay
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end checkAxes_of_masks

namespace checkSize_of_records

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature (Unit) (fun _ => Triple) (fun _ => Bool)

def actual : Realization signature :=
  realize signature (fun _ _ sizes => checkSize sizes) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => false) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ {sizes : Triple} {reqs : List (Triple × Triple)} {records : AxisRecords}
    (_hreq : rowRequirements sizes = reqs)
    (_hrecords : axisRecords sizes reqs = records)
    (_haxes : records.all (fun (totals, ds) => checkAxes sizes totals ds) = true),
    R.readout () () sizes = true

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have he : axisRecords (40, 40, 40) (rowRequirements (40, 40, 40)) = [] := by
    rfl
  exact Bool.noConfusion (@h (40, 40, 40) _ [] rfl he rfl)

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨(), (40, 40, 40), (0, 0, 0), ?_⟩
  change checkSize (40, 40, 40) ≠ checkSize (0, 0, 0)
  have ht := @D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed.checkSize_of_records (40, 40, 40) _ [] rfl rfl rfl
  have hf : checkSize (0, 0, 0) = false := by decide +kernel
  rw [ht, hf]
  decide

def family : Registration arena (type_of% (@D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed.checkSize_of_records)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@checkSize_of_records, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed.checkSize_of_records) (Realization signature) Unit Unit where
  unitName := `D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed.checkSize_of_records.__information_unit
  realizationName := `Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixMixedAtFortyReplay.checkSize_of_records.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ sizes => checkSize sizes) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixMixedAtFortyReplay
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end checkSize_of_records

namespace checkSize_of_masked_records

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature (Unit) (fun _ => Triple) (fun _ => Bool)

def actual : Realization signature :=
  realize signature (fun _ _ sizes => checkSize sizes) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => false) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ {sizes : Triple} {reqs : List (Triple × Triple)} {records : List MaskedRecord}
    (_hreq : rowRequirements sizes = reqs)
    (_hrecords : axisRecords sizes reqs = records.map MaskedRecord.axes)
    (_haxes : records.all (MaskedRecord.check sizes) = true),
    R.readout () () sizes = true

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have he : axisRecords (40, 40, 40) (rowRequirements (40, 40, 40)) = [] := by
    rfl
  exact Bool.noConfusion (@h (40, 40, 40) _ [] rfl he rfl)

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨(), (40, 40, 40), (0, 0, 0), ?_⟩
  change checkSize (40, 40, 40) ≠ checkSize (0, 0, 0)
  have ht := @D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed.checkSize_of_masked_records (40, 40, 40) _ [] rfl rfl rfl
  have hf : checkSize (0, 0, 0) = false := by decide +kernel
  rw [ht, hf]
  decide

def family : Registration arena (type_of% (@D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed.checkSize_of_masked_records)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@checkSize_of_masked_records, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed.checkSize_of_masked_records) (Realization signature) Unit Unit where
  unitName := `D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed.checkSize_of_masked_records.__information_unit
  realizationName := `Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixMixedAtFortyReplay.checkSize_of_masked_records.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ sizes => checkSize sizes) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixMixedAtFortyReplay
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end checkSize_of_masked_records

end

end Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixMixedAtFortyReplay
