import D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalDevelopingCover
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Readouts for the actual spherical development and its fiber laws. -/

namespace Reg.D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalDevelopingCover

open _root_.D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.CellGluing
open _root_.D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalDevelopment
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit


noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => CompletedFrameSpace) (fun _ => UnitSphere)

private def actual : Realization signature :=
  realize signature (fun _ _ p => completedDevelopment p) (fun impossible => nomatch impossible)

private def blank : Realization signature :=
  realize signature (fun _ _ _ => signedUnit 0 false) (fun impossible => nomatch impossible)

private def referenceRegular : UnitSphere :=
  ⟨fun i => (![3/5,4/5,0] : Fin 3 → ℝ) i,by
    change (∑ i : Fin 3, ((![3/5,4/5,0] : Fin 3 → ℝ) i)^2) = 1
    norm_num [Fin.sum_univ_three]⟩

private theorem reference_regular : referenceRegular ∈ regularSphere := by
  intro axis sign eq
  fin_cases axis
  · have atOne := congrArg (fun p : UnitSphere => p.val 1) eq
    change (4/5 : ℝ) = (if (1 : Corner) = 0 then signValue sign else 0) at atOne
    norm_num at atOne
  · have atZero := congrArg (fun p : UnitSphere => p.val 0) eq
    change (3/5 : ℝ) = (if (0 : Corner) = 1 then signValue sign else 0) at atZero
    norm_num at atZero
  · have atZero := congrArg (fun p : UnitSphere => p.val 0) eq
    change (3/5 : ℝ) = (if (0 : Corner) = 2 then signValue sign else 0) at atZero
    norm_num at atZero

private theorem signed_zero_one_different : signedUnit 0 false ≠ signedUnit 1 false := by
  intro eq
  have atZero := congrArg (fun p : UnitSphere => p.val 0) eq
  change (if (0 : Corner) = 0 then signValue false else 0) =
    (if (0 : Corner) = 1 then signValue false else 0) at atZero
  norm_num [signValue] at atZero

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro role
  cases role
  obtain ⟨e⟩ := (spherical_development_axis_branch_fibers.2 0 false).1
  obtain ⟨f⟩ := (spherical_development_axis_branch_fibers.2 1 false).1
  let p := e.symm 0
  let q := f.symm 0
  refine ⟨(),p.val,q.val,?_⟩
  intro same
  change completedDevelopment p.val = completedDevelopment q.val at same
  exact signed_zero_one_different (p.property.symm.trans (same.trans q.property))

abbrev regularArena : Arena where
  signature := signature
  Law R :=
    let f := R.readout () ()
    IsCoveringMapOn f regularSphere ∧
      ∀ p ∈ regularSphere, Nonempty ({x : CompletedFrameSpace // f x = p} ≃ Fin 24)

private theorem blank_regular_rejected : ¬ regularArena.Law blank := by
  intro holds
  obtain ⟨equiv⟩ := holds.2 referenceRegular reference_regular
  have atReference : signedUnit 0 false = referenceRegular := (equiv.symm 0).property
  exact reference_regular 0 false atReference.symm

def regularFamily : Registration regularArena (type_of% @spherical_development_cover_on_regular_values) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@spherical_development_cover_on_regular_values, blank, blank_regular_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    regularArena.Law actual blank blank_regular_rejected
  dependence := actual_dependence

abbrev axisArena : Arena where
  signature := signature
  Law R :=
    let f := R.readout () ()
    Nonempty (AxisValues ≃ Fin 6) ∧
      ∀ (axis : Corner) (sign : Bool),
        Nonempty ({p : CompletedFrameSpace // f p = signedUnit axis sign} ≃ Fin 8) ∧
        ∀ (p : CompletedFrameSpace), f p = signedUnit axis sign →
          IsOpen (capComponent axis sign p) ∧ IsOpen (sphereAxisCap axis sign) ∧
            ∃ (source : capComponent axis sign p ≃ₜ SignedHalfDiamond)
              (target : sphereAxisCap axis sign ≃ₜ SignedHalfDiamond),
              ∀ x, ∃ inTarget : f x.val ∈ sphereAxisCap axis sign,
                target ⟨f x.val,inTarget⟩ = radialConeThree (source x)

private theorem blank_axis_rejected : ¬ axisArena.Law blank := by
  intro holds
  obtain ⟨equiv⟩ := (holds.2 1 false).1
  exact signed_zero_one_different (equiv.symm 0).property

def axisFamily : Registration axisArena (type_of% @spherical_development_axis_branch_fibers) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@spherical_development_axis_branch_fibers, blank, blank_axis_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    axisArena.Law actual blank blank_axis_rejected
  dependence := actual_dependence

def regularAudit : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@spherical_development_cover_on_regular_values) (Realization signature) Type Unit where
  unitName := `Reg.D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalDevelopingCover.regularUnit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalDevelopingCover.regularFamily
  realizationSource := none
  generated := false
  arena := .source ⟨regularArena⟩
  objectArena := .source ⟨regularArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source regularArena ⟨regularFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ p => completedDevelopment p)
    (fun impossible => nomatch impossible))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalDevelopingCover
    definition := none
    coordinates := #[]
    readouts := #[
      { path := #["fn", "arg", "fn", "arg"], stateBinder := 0, functionOperand := true, stateOperand := none, booleanPredicate := false },
      { path := #["arg", "body", "body", "arg", "fn", "arg", "arg", "body", "fn", "arg", "fn"], stateBinder := 0, functionOperand := true, stateOperand := none, booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def axisAudit : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@spherical_development_axis_branch_fibers) (Realization signature) Type Unit where
  unitName := `Reg.D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalDevelopingCover.axisUnit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalDevelopingCover.axisFamily
  realizationSource := none
  generated := false
  arena := .source ⟨axisArena⟩
  objectArena := .source ⟨axisArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source axisArena ⟨axisFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ p => completedDevelopment p)
    (fun impossible => nomatch impossible))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalDevelopingCover
    definition := none
    coordinates := #[]
    readouts := #[
      { path := #["arg", "body", "body", "fn", "arg", "arg", "fn", "arg", "arg", "body", "fn", "arg", "fn"], stateBinder := 0, functionOperand := true, stateOperand := none, booleanPredicate := false },
      { path := #["arg", "body", "body", "arg", "body", "domain", "fn", "arg", "fn"], stateBinder := 0, functionOperand := true, stateOperand := none, booleanPredicate := false },
      { path := #["arg", "body", "body", "arg", "body", "body", "arg", "arg", "arg", "body", "arg", "body", "body", "fn", "arg", "arg", "fn"], stateBinder := 0, functionOperand := true, stateOperand := none, booleanPredicate := false },
      { path := #["arg", "body", "body", "arg", "body", "body", "arg", "arg", "arg", "body", "arg", "body", "body", "arg", "domain", "arg", "fn"], stateBinder := 0, functionOperand := true, stateOperand := none, booleanPredicate := false },
      { path := #["arg", "body", "body", "arg", "body", "body", "arg", "arg", "arg", "body", "arg", "body", "body", "arg", "body", "fn", "arg", "arg", "fn", "arg", "fn"], stateBinder := 0, functionOperand := true, stateOperand := none, booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalDevelopingCover
