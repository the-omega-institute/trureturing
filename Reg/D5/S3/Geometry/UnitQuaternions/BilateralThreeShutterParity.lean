import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Geometry.UnitQuaternions.BilateralThreeShutterParity
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

noncomputable section
open scoped Quaternion
set_option autoImplicit false
namespace Reg.D5.S3.Geometry.UnitQuaternions.BilateralThreeShutterParity
open _root_.D5.S3.Geometry.UnitQuaternions.BilateralThreeShutterParity
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit

abbrev shutterSignature := SingleDependentReadout.signature (Word→ℝ) (fun _ => Bool) (fun _ => Record)

def measured : Realization shutterSignature :=
  realize shutterSignature (fun _ w p => pageRead w p) (fun e => nomatch e)

def erased : Realization shutterSignature :=
  realize shutterSignature (fun _ _ _ => (fun _ _ => 1,fun _ => 1)) (fun e => nomatch e)

private theorem depends : ObservationalDependence shutterSignature measured := by
  intro _
  let atZero : Word→ℝ := fun x => if x=(false,false,false) then 1 else 0
  refine ⟨atZero,false,true,?_⟩
  intro eq
  have whole := congrArg Prod.snd eq
  change (read false atZero).2=(read true atZero).2 at whole
  let z := fullCode false (false,false,false)
  have one : (read false atZero).2 z=1 := by
    classical
    simp only [D5.S3.Geometry.UnitQuaternions.BilateralThreeShutterParity.read,massAt]
    rw [Finset.sum_eq_single (false,false,false)]
    · simp [atZero,z]
    · intro y _ ne
      simp [atZero,ne]
    · simp
  have zero : (read true atZero).2 z=0 := by
    classical
    have diff : fullCode true (false,false,false)≠z := by
      intro h
      have eqs := congrArg (fun u : FullLetter => u.1.1) h
      change -standard false=standard false at eqs
      have re := congrArg (fun q : ℍ[ℝ] => q.re) eqs
      norm_num [standard,gate,gate2,D5.S3.Geometry.UnitQuaternions.HurwitzEndpointMoment.run,
        D5.S3.Geometry.UnitQuaternions.HurwitzEndpointMoment.unit,
        D5.S3.Geometry.UnitQuaternions.HurwitzEndpointMoment.sign,Quaternion.re_mul,
        Quaternion.re_star,Quaternion.imI_star,Quaternion.imJ_star,Quaternion.imK_star] at re
    simp only [D5.S3.Geometry.UnitQuaternions.BilateralThreeShutterParity.read,massAt]
    apply Finset.sum_eq_zero
    intro x _
    by_cases hx : x=(false,false,false)
    · subst x; simp [diff]
    · simp [atZero,hx]
  have eqz := congrFun whole z
  linarith

abbrev shutterArena : Arena where
  signature := shutterSignature
  Law observer := ∀ w, shutterLaw w (observer.readout () w)

private theorem erased_fails : ¬shutterArena.Law erased := by
  intro law
  have disjoint := ((law evenWeight).2.1 rfl).2.2.2.2.1 (fullCode false (false,false,false))
  change (1:ℝ)*1=0 at disjoint
  norm_num at disjoint

def registrationEvidence : Registration shutterArena (type_of% (@bilateral_three_shutter_parity)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@bilateral_three_shutter_parity, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity shutterArena.Law measured erased erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@bilateral_three_shutter_parity) (Realization shutterSignature) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.BilateralThreeShutterParity.bilateral_three_shutter_parity.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.BilateralThreeShutterParity.registrationEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨shutterArena⟩
  objectArena := .source ⟨shutterArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source shutterArena ⟨registrationEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize shutterSignature (fun _ w p => pageRead w p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The state selects the spin page of the same weighted three-exposure design.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.BilateralThreeShutterParity
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body","arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Geometry.UnitQuaternions.BilateralThreeShutterParity
