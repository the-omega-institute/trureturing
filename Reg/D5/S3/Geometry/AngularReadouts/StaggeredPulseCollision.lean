import D5.S3.Geometry.AngularReadouts.StaggeredPulseCollision
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Geometry.AngularReadouts.StaggeredPulseCollision
noncomputable section
open _root_.D5.S3.Geometry.AngularReadouts.StaggeredPulseCollision
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

abbrev signature := Reg.Support.SingleDependentReadout.signature ℝ
  (fun _ => ℝ) (fun _ => ℝ × ℝ)

def actual : Realization signature :=
  realize signature (fun _ n p => firstHistory n p) (fun e => nomatch e)

/-- The comparison meter returns two zero readings for every experiment. -/
def blind : Realization signature :=
  realize signature (fun _ _ _ => (0,0)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ n p, CollisionLaw n p (R.readout () n p)

private theorem blind_fails : ¬arena.Law blind := by
  intro law
  have trial := (law 0 0).1.mpr
  have z : Coincide (0,0) (secondHistory 0 0) :=
    trial (by norm_num [center,swapFactor])
  norm_num [Coincide,secondHistory,scores] at z

private theorem varies : ObservationalDependence signature actual := by
  intro _
  refine ⟨Real.pi/2,0,1,?_⟩
  change firstHistory (Real.pi/2) 0 ≠ firstHistory (Real.pi/2) 1
  norm_num [firstHistory,scores,Real.sin_three_mul,Real.cos_three_mul]

def evidence : Registration arena (type_of% @pulse_collision) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨pulse_collision,blind,blind_fails⟩
  sensitivity :=
    Reg.Support.SingleDependentReadout.sensitivity arena.Law actual blind blind_fails
  dependence := varies

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@pulse_collision) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.AngularReadouts.StaggeredPulseCollision.unit
  realizationName := `Reg.D5.S3.Geometry.AngularReadouts.StaggeredPulseCollision.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ n p => firstHistory n p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The direct source assessor requires an open origin here. It certifies
  -- the selected theorem and its compiled object/type identities as escape_from.
  -- See CompiledSourceContract.validate in the pinned inspector.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.AngularReadouts.StaggeredPulseCollision
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body","body","arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Geometry.AngularReadouts.StaggeredPulseCollision
