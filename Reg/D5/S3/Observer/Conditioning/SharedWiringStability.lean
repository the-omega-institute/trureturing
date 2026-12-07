import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Observer.Conditioning.SharedWiringStability
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Observer.Conditioning.SharedWiringStability
open _root_.D5.S3.Observer.Conditioning.SharedWiringStability
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit

abbrev wiringSignature := SingleDependentReadout.signature Design State (fun W => Fin W.size → Fin W.size → ℝ)

def measured : Realization wiringSignature :=
  realize wiringSignature (fun _ W μ => read W μ) (fun e => nomatch e)

def erased : Realization wiringSignature :=
  realize wiringSignature (fun _ _ _ _ _ => 0) (fun e => nomatch e)

private abbrev two : Design := ⟨2, Equiv.refl _, fun _ => rfl⟩
private def leftMass : State two := ![1,0]
private def rightMass : State two := ![0,1]

private theorem depends : ObservationalDependence wiringSignature measured := by
  intro _
  refine ⟨two,leftMass,rightMass,?_⟩
  intro same
  have h := congrFun (congrFun same (0 : Fin 2)) (0 : Fin 2)
  change sharedJoint (Equiv.refl (Fin 2)) leftMass 0 0 =
    sharedJoint (Equiv.refl (Fin 2)) rightMass 0 0 at h
  norm_num [sharedJoint,leftMass,rightMass] at h

abbrev wiringArena : Arena where
  signature := wiringSignature
  Law observer := ∀ W, stabilityLaw W (observer.readout () W)

private theorem erased_fails : ¬wiringArena.Law erased := by
  intro law
  have leftProb : IsProbabilityVector leftMass := by
    constructor
    · intro i
      change Fin 2 at i
      fin_cases i <;> norm_num [leftMass]
    · change (∑ i : Fin 2, leftMass i) = 1
      norm_num [leftMass,Fin.sum_univ_two]
  have rightProb : IsProbabilityVector rightMass := by
    constructor
    · intro i
      change Fin 2 at i
      fin_cases i <;> norm_num [rightMass]
    · change (∑ i : Fin 2, rightMass i) = 1
      norm_num [rightMass,Fin.sum_univ_two]
  have fails := (law two).1 leftMass rightMass leftProb rightProb
  change min (dTV leftMass rightMass) (dTV leftMass (rightMass ∘ Equiv.refl (Fin 2))) ≤
    jointFull (fun _ _ : Fin 2 => (0 : ℝ) - 0)/2 +
    Real.sqrt (jointFull (fun _ _ : Fin 2 => (0 : ℝ) - 0)/2) at fails
  have dist : dTV leftMass rightMass = 1 := by
    change (∑ i : Fin 2, |leftMass i - rightMass i|) / 2 = 1
    norm_num [leftMass,rightMass,Fin.sum_univ_two]
  change min (dTV leftMass rightMass) (dTV leftMass rightMass) ≤ _ at fails
  norm_num [dist, jointFull] at fails

def registrationEvidence : Registration wiringArena (type_of% (@shared_wiring_stability)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@shared_wiring_stability, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity wiringArena.Law measured erased erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@shared_wiring_stability) (Realization wiringSignature) Unit Unit where
  unitName := `D5.S3.Observer.Conditioning.SharedWiringStability.shared_wiring_stability.audit
  realizationName := `Reg.D5.S3.Observer.Conditioning.SharedWiringStability.registrationEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨wiringArena⟩
  objectArena := .source ⟨wiringArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source wiringArena ⟨registrationEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize wiringSignature (fun _ W μ => read W μ) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The selected function reports the pair distribution as the input on one calibrated design varies.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Conditioning.SharedWiringStability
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

end Reg.D5.S3.Observer.Conditioning.SharedWiringStability
