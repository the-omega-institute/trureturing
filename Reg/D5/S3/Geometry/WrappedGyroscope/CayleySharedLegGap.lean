import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Geometry.WrappedGyroscope.CayleySharedLegGap
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Geometry.WrappedGyroscope.CayleySharedLegGap
open _root_.D5.S3.Geometry.WrappedGyroscope.CayleySharedLegGap
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit

abbrev coordinateSig : Signature := SingleDependentReadout.signature Unit (fun _ => ℚ) (fun _ => ℚ)
def coordinateActual : Realization coordinateSig := realize coordinateSig (fun _ _ x => x) (fun x => nomatch x)
def coordinateErased : Realization coordinateSig := realize coordinateSig (fun _ _ _ => 0) (fun x => nomatch x)
private theorem coordinateDependence : ObservationalDependence coordinateSig coordinateActual := by
  intro _
  refine ⟨(),0,1,?_⟩
  norm_num [coordinateActual,realize]

abbrev sharedArena : Arena where
  signature := coordinateSig
  Law R := ∀ (a b c : ℚ) (same : Bool)
    (_ha : 0<a) (_ha' : a≤1) (_hb : 0<b) (_hc : c≠0),
    outerEndpoint (R.readout () () a) b c-twoEndpoint a b c same =
      -cayleySin c*(cayleyCos a*cayleySin b+(if same then 1 else -1)*cayleySin a) ∧
    middleEndpoint a b c-twoEndpoint a b c same =
      -(cayleyCos b+(if same then 1 else -1))*cayleySin a*cayleySin c ∧
    middleEndpoint a b c ≠ twoEndpoint a b c same ∧
    (outerEndpoint a b c=twoEndpoint a b c same ↔
      same=false ∧ cayleySin a=cayleyCos a*cayleySin b) ∧
    (outerEndpoint a b c=twoEndpoint a b c same → AreaOneTriangle)


private theorem sharedFails : ¬sharedArena.Law coordinateErased := by
  intro h
  have identity := (h (1/3) (1/3) (1/3) false (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  norm_num [coordinateErased,realize,outerEndpoint,twoEndpoint,cayleyCos,cayleySin] at identity


abbrev equalArena : Arena where
  signature := coordinateSig
  Law R := ∀ (p : ℚ),
    outerEndpoint (R.readout () () p)⁻¹ p⁻¹ p⁻¹-twoEndpoint p⁻¹ p⁻¹ p⁻¹ false =
      8*p^2/(p^2+1)^3 ∧
    ∀ q : ℚ, p^2≤q^2 →
      8/(q^2+1) ≤ 8-q^4*(outerEndpoint q⁻¹ q⁻¹ q⁻¹-twoEndpoint q⁻¹ q⁻¹ q⁻¹ false) ∧
      8-q^4*(outerEndpoint q⁻¹ q⁻¹ q⁻¹-twoEndpoint q⁻¹ q⁻¹ q⁻¹ false) ≤ 24/(p^2+1)


private theorem equalFails : ¬equalArena.Law coordinateErased := by
  intro h
  have identity := (h 2).1
  norm_num [coordinateErased,realize,outerEndpoint,twoEndpoint,cayleyCos,cayleySin] at identity


def sharedEvidence : Registration sharedArena (type_of% (@shared_leg_criterion)) where
  actual := coordinateActual
  bridge := Iff.rfl
  variation := ⟨@shared_leg_criterion,coordinateErased,sharedFails⟩
  sensitivity := SingleDependentReadout.sensitivity sharedArena.Law coordinateActual coordinateErased sharedFails
  dependence := coordinateDependence

def sharedRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@shared_leg_criterion) (Realization coordinateSig) Unit Unit where
  unitName := `D5.S3.Geometry.WrappedGyroscope.CayleySharedLegGap.shared_leg_criterion.audit
  realizationName := `Reg.D5.S3.Geometry.WrappedGyroscope.CayleySharedLegGap.sharedEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨sharedArena⟩
  objectArena := .source ⟨sharedArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source sharedArena ⟨sharedEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize coordinateSig (fun _ _ e => e) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The source-bound producer derives escape_from from the source selection for a : ℚ.
  -- CompiledSourceContract.validate requires an empty fromObject and an open continuation.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.WrappedGyroscope.CayleySharedLegGap
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","body","fn","arg","fn","arg","fn","arg","fn","fn","arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


def equalEvidence : Registration equalArena (type_of% (@equal_setting_gap)) where
  actual := coordinateActual
  bridge := Iff.rfl
  variation := ⟨@equal_setting_gap,coordinateErased,equalFails⟩
  sensitivity := SingleDependentReadout.sensitivity equalArena.Law coordinateActual coordinateErased equalFails
  dependence := coordinateDependence

def equalRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@equal_setting_gap) (Realization coordinateSig) Unit Unit where
  unitName := `D5.S3.Geometry.WrappedGyroscope.CayleySharedLegGap.equal_setting_gap.audit
  realizationName := `Reg.D5.S3.Geometry.WrappedGyroscope.CayleySharedLegGap.equalEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨equalArena⟩
  objectArena := .source ⟨equalArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source equalArena ⟨equalEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize coordinateSig (fun _ _ e => e) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The source-bound producer derives escape_from from the source selection for p : ℚ.
  -- CompiledSourceContract.validate requires an empty fromObject and an open continuation.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.WrappedGyroscope.CayleySharedLegGap
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","fn","arg","fn","arg","fn","arg","fn","fn","arg","arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end Reg.D5.S3.Geometry.WrappedGyroscope.CayleySharedLegGap
