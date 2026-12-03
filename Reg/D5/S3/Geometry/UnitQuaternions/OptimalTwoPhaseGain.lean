import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Geometry.UnitQuaternions.OptimalTwoPhaseGain
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Geometry.UnitQuaternions.OptimalTwoPhaseGain
open _root_.D5.S3.Geometry.UnitQuaternions.OptimalTwoPhaseGain
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit
open Finset

abbrev comparisonSignature := SingleDependentReadout.signature Unit (fun _ => Observation)
  (fun _ => ℝ)
def measured : Realization comparisonSignature :=
  realize comparisonSignature (fun _ _ p => reading p) (fun e => nomatch e)
def erased : Realization comparisonSignature :=
  realize comparisonSignature (fun _ _ _ => 0) (fun e => nomatch e)

private def east : Node := ⟨1,0,by norm_num⟩
private def north : Node := ⟨0,1,by norm_num⟩
private def west : Node := ⟨-1,0,by norm_num⟩
private def locations : Fin 3 → Node := ![east,north,west]
private def weights : Fin 3 → ℝ := fun _ => 1/3

private theorem depends : ObservationalDependence comparisonSignature measured := by
  intro _
  let z : Fin 3 → Node := fun _ => east
  refine ⟨(),⟨weights,z,0,east⟩,⟨weights,z,0,north⟩,?_⟩
  change distanceSq (matrixAt weights z 0 east) (matrixAt weights z 0 east) ≠
    distanceSq (matrixAt weights z 0 north) (matrixAt weights z 0 east)
  norm_num [reading,distanceSq,matrixAt,moment,Fin.sum_univ_three,rotate,z,weights,east,north]

abbrev comparisonArena : Arena where
  signature := comparisonSignature
  Law observer := ∀ (k : ℝ) (g : Node), optimalLaw k g (observer.readout () ())

private theorem erased_fails : ¬comparisonArena.Law erased := by
  intro law
  have lower := ((law 1 north).1 (1/4)).mpr (by norm_num [gain,north])
  have distinct : Function.Injective locations := by
    intro i j eq
    have hx := congrArg Node.x eq
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num [locations,east,north,west] at hx
  have obs := lower weights locations (by intro i; norm_num [weights])
    (by norm_num [weights,Fin.sum_univ_three]) distinct
  change (1/4)*defect weights locations ≤ 0 at obs
  norm_num [defect,moment,Fin.sum_univ_three,hx,hy,weights,locations,east,north,west] at obs

def registrationEvidence : Registration comparisonArena (type_of% (@optimal_two_phase_gain)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@optimal_two_phase_gain, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity comparisonArena.Law measured erased erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@optimal_two_phase_gain) (Realization comparisonSignature) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.OptimalTwoPhaseGain.optimal_two_phase_gain.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.OptimalTwoPhaseGain.registrationEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨comparisonArena⟩
  objectArena := .source ⟨comparisonArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source comparisonArena ⟨registrationEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize comparisonSignature (fun _ _ p => reading p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The source-bound producer derives escape_from from the source selection for the squared Frobenius distance between the two observed mean projectors.
  -- CompiledSourceContract.validate requires an empty fromObject and an open continuation.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.OptimalTwoPhaseGain
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Geometry.UnitQuaternions.OptimalTwoPhaseGain
