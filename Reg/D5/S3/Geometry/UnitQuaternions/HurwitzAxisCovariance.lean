import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Geometry.UnitQuaternions.HurwitzAxisCovariance

noncomputable section
open scoped Quaternion
open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Geometry.UnitQuaternions.HurwitzAxisCovariance

namespace Reg.D5.S3.Geometry.UnitQuaternions.HurwitzAxisCovariance

namespace Coordinates

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature (Σ _ : Axis, Fin 3) (fun _ => Fin 3) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ p j => iterate 1 (fun x => x p.2*x j) p.1) (fun e => nomatch e)

def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (v : Axis) (i j : Fin 3),
    R.readout () ⟨v,i⟩ j = (if i=j then transfer (fun k => v k^2) i else 0) ∧
    iterate 2 (fun x => x i*x j) v =
      (if i=j then ((∑ k, v k^2)+v i^2)/4 else 0)

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have bad := (h ![1,0,0] 1 1).1
  change (0:ℝ) = (if (1:Fin 3)=1 then transfer (fun k => (![1,0,0] : Axis) k ^ 2) 1 else 0) at bad
  norm_num [transfer, Fin.sum_univ_three] at bad

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨⟨(![1,0,0] : Axis),1⟩,1,0,?_⟩
  change iterate 1 (fun x => x 1*x 1) (![1,0,0] : Axis) ≠ iterate 1 (fun x => x 1*x 0) (![1,0,0] : Axis)
  rw [(coordinate_moments _ _ _).1, (coordinate_moments _ _ _).1]
  norm_num [transfer, Fin.sum_univ_three]

def source : Registration arena (type_of% (@coordinate_moments)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@coordinate_moments, erased, erased_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@coordinate_moments) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.UnitQuaternions.HurwitzAxisCovariance.Coordinates.unit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.HurwitzAxisCovariance.Coordinates.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p j => iterate 1 (fun x => x p.2*x j) p.1) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.HurwitzAxisCovariance
    definition := none
    coordinates := #[0,1]
    readouts := #[{
      path := #["body","body","body","fn","arg","fn","arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Coordinates

namespace Bilateral

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature (Σ _ : (Fin 3 → Fin 3 → ℝ), Axis) (fun _ => Axis) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ p w => observed p.1 p.2 w) (fun e => nomatch e)

def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (D : Fin 3 → Fin 3 → ℝ) (v w : Axis),
    R.readout () ⟨D,v⟩ w = ∑ j, ∑ i, (weight v i*weight w j)*(D i j)^2 ∧
    ((∑ k, v k^2)*(∑ k, w k^2)/16)*(∑ j, ∑ i, (D i j)^2) ≤ observed D v w ∧
    (∃ (B : Fin 3 → Fin 3 → ℝ) (x y : Axis), (∑ k, x k^2)=1 ∧ (∑ k, y k^2)=1 ∧
      (∑ j, ∑ i, (B i j)^2)=1 ∧ observed B x y=1/16)

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  let B : Fin 3 → Fin 3 → ℝ := fun i j => if i=1 ∧ j=1 then 1 else 0
  have bad := (h B ![1,0,0] ![1,0,0]).1
  change (0:ℝ) = ∑ j, ∑ i, (weight (![1,0,0] : Axis) i * weight (![1,0,0] : Axis) j) * (B i j)^2 at bad
  norm_num [B,weight,Fin.sum_univ_three] at bad

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  let B : Fin 3 → Fin 3 → ℝ := fun i j => if i=1 ∧ j=1 then 1 else 0
  refine ⟨⟨B,(![1,0,0] : Axis)⟩,(0 : Axis),(![1,0,0] : Axis),?_⟩
  change observed B ![1,0,0] 0 ≠ observed B ![1,0,0] ![1,0,0]
  rw [(two_step_readout _ _ _).1,(two_step_readout _ _ _).1]
  norm_num [B,weight,Fin.sum_univ_three]

def source : Registration arena (type_of% (@two_step_readout)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@two_step_readout, erased, erased_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@two_step_readout) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.UnitQuaternions.HurwitzAxisCovariance.Bilateral.unit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.HurwitzAxisCovariance.Bilateral.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p w => observed p.1 p.2 w) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.HurwitzAxisCovariance
    definition := none
    coordinates := #[0,1]
    readouts := #[{
      path := #["body","body","body","fn","arg","fn","arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Bilateral

end Reg.D5.S3.Geometry.UnitQuaternions.HurwitzAxisCovariance
