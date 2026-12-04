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

abbrev signedArena : Arena where
  signature := comparisonSignature
  Law observer := ∀ (k : ℝ) (g : Node), signedGainLaw k g (observer.readout () ())

private noncomputable def clipped : Realization comparisonSignature := by
  classical
  exact realize comparisonSignature (fun _ _ p => if ∀ i,0≤p.weights i then reading p else 0)
    (fun e => nomatch e)

private theorem clipped_fails : ¬signedArena.Law clipped := by
  classical
  intro law
  let w : Fin 3 → ℝ := ![-2,0,3]
  let z : Fin 3 → Node := fun _ => east
  have lower := ((law 1 north).1 (1/4)).mpr (by norm_num [gain,north])
  have obs := lower w z (by norm_num [w,Fin.sum_univ_three])
  have bad : ¬∀ i,0≤w i := fun h => by
    have h0 := h 0
    norm_num [w] at h0
  change (1/4)*defect w z ≤ (if ∀ i,0≤w i then reading ⟨w,z,1,north⟩ else 0) at obs
  simp [bad] at obs
  norm_num [defect,moment,Fin.sum_univ_three,hx,hy,w,z,east] at obs

def signedEvidence : Registration signedArena (type_of% (@signed_optimal_two_phase_gain)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@signed_optimal_two_phase_gain, clipped, clipped_fails⟩
  sensitivity := SingleDependentReadout.sensitivity signedArena.Law measured clipped clipped_fails
  dependence := depends

def signedAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@signed_optimal_two_phase_gain) (Realization comparisonSignature) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.OptimalTwoPhaseGain.signed_optimal_two_phase_gain.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.OptimalTwoPhaseGain.signedEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨signedArena⟩
  objectArena := .source ⟨signedArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source signedArena ⟨signedEvidence⟩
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

namespace Coordinates
abbrev Parameter := Σ _ : (Fin 3 → ℝ), Σ _ : (Fin 3 → Node), ℝ
abbrev signature := SingleDependentReadout.signature Parameter (fun _ => Node)
  (fun _ => Fin 6 → ℝ)
def actual : Realization signature :=
  realize signature (fun _ c g => matrixAt c.1 c.2.1 c.2.2 g) (fun e => nomatch e)
def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)
abbrev arena : Arena where
  signature := signature
  Law r := ∀ (w : Fin 3 → ℝ) (z : Fin 3 → Node), (∑ i,w i)=1 → ∀ (k : ℝ) (g : Node),
    r.readout () ⟨w,z,k⟩ g = ![k^2/(1+k^2),
      k*(g.x*moment w z Node.x-g.y*moment w z Node.y)/(1+k^2),
      k*(g.y*moment w z Node.x+g.x*moment w z Node.y)/(1+k^2),
      (1+hx g*moment w z hx-hy g*moment w z hy)/(2*(1+k^2)),
      (hy g*moment w z hx+hx g*moment w z hy)/(2*(1+k^2)),
      (1-hx g*moment w z hx+hy g*moment w z hy)/(2*(1+k^2))]

private theorem depends : ObservationalDependence signature actual := by
  intro _
  let w : Fin 3 → ℝ := fun _ => 1/3
  let z : Fin 3 → Node := fun _ => east
  refine ⟨⟨w,z,0⟩,east,north,?_⟩
  intro e
  have h := congrFun e 3
  change matrixAt w z 0 east 3=matrixAt w z 0 north 3 at h
  norm_num [matrixAt,moment,rotate,w,z,east,north,Fin.sum_univ_three] at h

private theorem erased_fails : ¬arena.Law erased := by
  intro h
  let w : Fin 3 → ℝ := fun _ => 1/3
  let z : Fin 3 → Node := fun _ => east
  have e := congrFun (h w z (by norm_num [w,Fin.sum_univ_three]) 1 east) 0
  change (0:ℝ)=1^2/(1+1^2) at e
  norm_num at e

def source : Registration arena (type_of% (@coords)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@coords, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@coords) (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.OptimalTwoPhaseGain.coords.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.OptimalTwoPhaseGain.Coordinates.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ c g => matrixAt c.1 c.2.1 c.2.2 g) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The source-bound producer derives escape_from from the source selection for the six symmetric coordinates of the observed mean projector.
  -- CompiledSourceContract.validate requires an empty fromObject and an open continuation.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.OptimalTwoPhaseGain
    definition := none
    coordinates := #[0,1,3]
    readouts := #[{
      path := #["body","body","body","body","body","fn","arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Coordinates

end Reg.D5.S3.Geometry.UnitQuaternions.OptimalTwoPhaseGain
