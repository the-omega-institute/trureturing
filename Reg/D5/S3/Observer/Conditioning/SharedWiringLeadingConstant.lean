import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Observer.Conditioning.SharedWiringLeadingConstant
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Observer.Conditioning.SharedWiringLeadingConstant
open _root_.D5.S3.Observer.Conditioning.SharedWiringLeadingConstant
open _root_.D5.S3.Observer.Conditioning.SharedWiringStability
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit

abbrev wiringSignature := SingleDependentReadout.signature Design Inputs (fun _ => ℝ)

def measured : Realization wiringSignature :=
  realize wiringSignature (fun _ W p => observed W p) (fun e => nomatch e)

def erased : Realization wiringSignature :=
  realize wiringSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev two : Design := ⟨2, Equiv.refl _, fun _ => rfl⟩
private def leftMass : State two := ![1,0]
private def rightMass : State two := ![0,1]

private theorem prob_left : IsProbabilityVector leftMass := by
  constructor
  · intro i
    change Fin 2 at i
    fin_cases i <;> norm_num [leftMass]
  · change (∑ i : Fin 2, leftMass i) = 1
    norm_num [leftMass,Fin.sum_univ_two]

private theorem prob_right : IsProbabilityVector rightMass := by
  constructor
  · intro i
    change Fin 2 at i
    fin_cases i <;> norm_num [rightMass]
  · change (∑ i : Fin 2, rightMass i) = 1
    norm_num [rightMass,Fin.sum_univ_two]

private theorem depends : ObservationalDependence wiringSignature measured := by
  intro _
  refine ⟨two,(leftMass,leftMass),(leftMass,rightMass),?_⟩
  change (∑ i : Fin 2, ∑ j : Fin 2, |sharedJoint (Equiv.refl _) leftMass i j -
    sharedJoint (Equiv.refl _) leftMass i j|)/2 ≠
    (∑ i : Fin 2, ∑ j : Fin 2, |sharedJoint (Equiv.refl _) leftMass i j -
    sharedJoint (Equiv.refl _) rightMass i j|)/2
  norm_num [sharedJoint,leftMass,rightMass,Fin.sum_univ_two]

abbrev wiringArena : Arena where
  signature := wiringSignature
  Law observer := ∀ W, sharpLaw W (observer.readout () W)

private theorem erased_fails : ¬wiringArena.Law erased := by
  intro law
  have h := (law two).1 (leftMass,rightMass) prob_left prob_right 1
    (by norm_num) (by exact le_rfl) (by change (0:ℝ) ≤ 1^2; norm_num)
  have dist : dTV leftMass rightMass = 1 := by
    change (∑ i : Fin 2, |leftMass i - rightMass i|)/2 = 1
    norm_num [leftMass,rightMass,Fin.sum_univ_two]
  change min (dTV leftMass rightMass) (dTV leftMass rightMass) ≤ (1+1)*Real.sqrt 0 at h
  norm_num [dist] at h

def registrationEvidence : Registration wiringArena (type_of% (@shared_wiring_leading_constant)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@shared_wiring_leading_constant, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity wiringArena.Law measured erased erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@shared_wiring_leading_constant) (Realization wiringSignature) Unit Unit where
  unitName := `D5.S3.Observer.Conditioning.SharedWiringLeadingConstant.shared_wiring_leading_constant.audit
  realizationName := `Reg.D5.S3.Observer.Conditioning.SharedWiringLeadingConstant.registrationEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨wiringArena⟩
  objectArena := .source ⟨wiringArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source wiringArena ⟨registrationEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize wiringSignature (fun _ W p => observed W p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The source readout is the joint probability distance for two inputs on a calibrated design.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Conditioning.SharedWiringLeadingConstant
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

end Reg.D5.S3.Observer.Conditioning.SharedWiringLeadingConstant
