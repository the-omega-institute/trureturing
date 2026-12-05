import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Geometry.UnitQuaternions.ScalarLatitudeThreshold
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Geometry.UnitQuaternions.ScalarLatitudeThreshold
open _root_.D5.S3.Geometry.UnitQuaternions.ScalarLatitudeThreshold
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit
open Finset

open _root_.D5.S3.Geometry.UnitQuaternions
open _root_.D5.S3.Geometry.UnitQuaternions.OptimalTwoPhaseGain (Node)
open _root_.D5.S3.Geometry.UnitQuaternions.ScalarLatitudeThreshold (Probe Quadratic reading)

abbrev scalarSignature := SingleDependentReadout.signature Unit (fun _ => Probe) (fun _ => ℝ)
def measured : Realization scalarSignature :=
  realize scalarSignature (fun _ _ p => reading p) (fun e => nomatch e)
def erased : Realization scalarSignature :=
  realize scalarSignature (fun _ _ _ => 0) (fun e => nomatch e)

private def north : Node := ⟨0,1,by norm_num⟩
private def west : Node := ⟨-1,0,by norm_num⟩
private def locations : Fin 3 → Node := ![east,north,west]
private def weights : Fin 3 → ℝ := fun _ => 1/3
private def xx : Quadratic := ⟨0,0,0,1,0,0⟩

private theorem depends : ObservationalDependence scalarSignature measured := by
  intro _
  let z : Fin 3 → Node := fun _ => east
  refine ⟨(),⟨weights,z,0,east,xx⟩,⟨weights,z,0,north,xx⟩,?_⟩
  change reading ⟨weights,z,0,east,xx⟩ ≠ reading ⟨weights,z,0,north,xx⟩
  norm_num [reading,contrast,evaluate,xx,OptimalTwoPhaseGain.matrixAt,OptimalTwoPhaseGain.moment,
    Fin.sum_univ_three,OptimalTwoPhaseGain.rotate,z,weights,east,north]

abbrev scalarArena : Arena where
  signature := scalarSignature
  Law observer := ∀ m k g, thresholdLaw m k g (observer.readout () ())

private theorem erased_fails : ¬scalarArena.Law erased := by
  intro law
  obtain ⟨qs,h⟩ := (law 4 1 north).mpr (by norm_num [north])
  have distinct : Function.Injective locations := by
    intro i j eq
    have hx := congrArg Node.x eq
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num [locations,east,north,west] at hx
  have bad := (h weights locations (by intro i; norm_num [weights])
    (by norm_num [weights,Fin.sum_univ_three]) distinct (fun i => rfl)).2 0 1 (by decide)
  norm_num [OptimalTwoPhaseGain.similarity,locations,east,north] at bad

def registrationEvidence : Registration scalarArena (type_of% (@scalar_latitude_threshold)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@scalar_latitude_threshold, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity scalarArena.Law measured erased erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@scalar_latitude_threshold) (Realization scalarSignature) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.ScalarLatitudeThreshold.scalar_latitude_threshold.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.ScalarLatitudeThreshold.registrationEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨scalarArena⟩
  objectArena := .source ⟨scalarArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source scalarArena ⟨registrationEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize scalarSignature (fun _ _ p => reading p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The source-bound producer derives escape_from from the source selection for the change of a measured quadratic on a particular design.
  -- CompiledSourceContract.validate requires an empty fromObject and an open continuation.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.ScalarLatitudeThreshold
    definition := none
    coordinates := #[]
    readouts := #[{
      path :=  #["body","body","body","arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

abbrev quadratureSignature :=
  SingleDependentReadout.signature Unit (fun _ => QuadratureProbe) (fun _ => ℝ)
def quadratureMeasured : Realization quadratureSignature :=
  realize quadratureSignature (fun _ _ p => quadratureReading p) (fun e => nomatch e)
def quadratureErased : Realization quadratureSignature :=
  realize quadratureSignature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem quadrature_depends : ObservationalDependence quadratureSignature quadratureMeasured := by
  intro _
  let w : Fin 3 → ℝ := ![1/3,1/3,1/3]
  let z : Fin 3 → Node := ![east,⟨0,1,by norm_num⟩,⟨-1,0,by norm_num⟩]
  refine ⟨(),⟨w,z,0⟩,⟨w,z,1⟩,?_⟩
  change quadratureReading ⟨w,z,0⟩ ≠ quadratureReading ⟨w,z,1⟩
  norm_num [quadratureReading,moments,OptimalTwoPhaseGain.moment,w,z,east,Fin.sum_univ_three]

abbrev quadratureArena : Arena where
  signature := quadratureSignature
  Law observer := quadratureLaw (observer.readout () ())

private theorem erased_quadrature_fails : ¬quadratureArena.Law quadratureErased := by
  intro law
  obtain ⟨w,z,_,_,_,_,bad,_⟩ := (law (1/8) 0 (1/8) 0).1.mpr (by norm_num)
  change (0:ℝ)=1-2*(1/8+1/8) at bad
  norm_num at bad

def quadratureEvidence : Registration quadratureArena (type_of% (@anchored_circle_quadrature)) where
  actual := quadratureMeasured
  bridge := Iff.rfl
  variation := ⟨@anchored_circle_quadrature, quadratureErased, erased_quadrature_fails⟩
  sensitivity := SingleDependentReadout.sensitivity quadratureArena.Law quadratureMeasured quadratureErased erased_quadrature_fails
  dependence := quadrature_depends

def quadratureAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@anchored_circle_quadrature) (Realization quadratureSignature) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.ScalarLatitudeThreshold.anchored_circle_quadrature.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.ScalarLatitudeThreshold.quadratureEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨quadratureArena⟩
  objectArena := .source ⟨quadratureArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source quadratureArena ⟨quadratureEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize quadratureSignature (fun _ _ p => quadratureReading p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The source-bound producer derives escape_from from the source selection for one of the four real coordinates of the first two circular harmonics measured on an anchored design.
  -- CompiledSourceContract.validate requires an empty fromObject and an open continuation.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.ScalarLatitudeThreshold
    definition := none
    coordinates := #[]
    readouts := #[{
      path :=  #["arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


abbrev chartSignature := SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => Node)

private def chartRead : Realization chartSignature :=
  realize chartSignature (fun _ _ t => stereo t) (fun e => nomatch e)

private def eastOnly : Realization chartSignature :=
  realize chartSignature (fun _ _ _ => east) (fun e => nomatch e)

abbrev chartArena : Arena where
  signature := chartSignature
  Law observer := ∀ z : Node, z ≠ east → ∃ t : ℝ, z = observer.readout () () t

private theorem chartDepends : ObservationalDependence chartSignature chartRead := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  change stereo 0 ≠ stereo 1
  intro same
  have eq := congrArg Node.x same
  norm_num [stereo] at eq

private theorem eastOnlyMissesWest : ¬ chartArena.Law eastOnly := by
  intro covers
  have off : west ≠ east := by
    intro same
    have eq := congrArg Node.x same
    norm_num [west,east] at eq
  obtain ⟨t, eq⟩ := covers west off
  exact off eq

def chartEvidence : Registration chartArena (type_of% (@stereo_of_ne_east)) where
  actual := chartRead
  bridge := Iff.rfl
  variation := ⟨@stereo_of_ne_east, eastOnly, eastOnlyMissesWest⟩
  sensitivity := SingleDependentReadout.sensitivity chartArena.Law chartRead eastOnly eastOnlyMissesWest
  dependence := chartDepends

def chartAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@stereo_of_ne_east) (Realization chartSignature) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.ScalarLatitudeThreshold.stereo_of_ne_east.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.ScalarLatitudeThreshold.chartEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨chartArena⟩
  objectArena := .source ⟨chartArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source chartArena ⟨chartEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize chartSignature (fun _ _ t => stereo t) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The source-bound producer derives escape_from from the source selection for the circle node reached by a real chart coordinate.
  -- CompiledSourceContract.validate requires an empty fromObject and an open continuation.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.ScalarLatitudeThreshold
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","arg","body","arg","fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Geometry.UnitQuaternions.ScalarLatitudeThreshold
