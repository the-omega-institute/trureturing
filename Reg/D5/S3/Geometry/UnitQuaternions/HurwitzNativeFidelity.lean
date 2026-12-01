import D5.S3.Geometry.UnitQuaternions.HurwitzNativeFidelity
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Geometry.UnitQuaternions.HurwitzNativeFidelity
noncomputable section
open _root_.D5.S3.Geometry.UnitQuaternions.HurwitzNativeFidelity
open _root_.D5.S3.Geometry.UnitQuaternions.HurwitzEndpointMoment (Gate unit sign)
open _root_.D5.S3.LinearAlgebra.Matrix.TransportTableSigns (Rotation Table)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit Matrix
open scoped Quaternion Matrix

private def axial : Gate := ((false,false,false),(true,false,true))
private def selfGate : Gate := ((false,false,false),(false,false,false))

abbrev formSig := signature Form (fun _ => Gate) (fun _ => ℝ)
def formActual : Realization formSig := realize formSig (fun _ h g => reading h g) (fun e => nomatch e)
def sameAddress : Realization formSig := realize formSig (fun _ h _ => reading h selfGate) (fun e => nomatch e)
abbrev formArena : Arena where
  signature := formSig
  Law R := ∀ (K : ℝ), (∀ (h : Form) (m : ℝ), (∀ g : Gate, |R.readout () h g|≤m) →
    energy h≤K*m^2) ↔ 10≤K

private theorem self_read : reading extremizer selfGate=0 := by
  change ((0:ℤ)*(1:ℝ)+(0:ℤ)*(-1:ℝ)+(0:ℤ)*(0:ℝ)+(0:ℤ)*(2:ℝ)+(0:ℤ)*(0:ℝ)+(0:ℤ)*(0:ℝ))/16=0
  norm_num

private theorem axis_read : reading extremizer axial=1 := by
  change ((16:ℤ)*(1:ℝ)+(0:ℤ)*(-1:ℝ)+(0:ℤ)*(0:ℝ)+(0:ℤ)*(2:ℝ)+(0:ℤ)*(0:ℝ)+(0:ℤ)*(0:ℝ))/16=1
  norm_num

private theorem lostForm : ¬ formArena.Law sameAddress := by
  intro h
  have test := ((h 10).mpr le_rfl) extremizer 0 (fun _ => by
    change |reading extremizer selfGate|≤0
    rw [self_read,abs_zero])
  norm_num [energy,extremizer] at test

private theorem formVaries : ObservationalDependence formSig formActual := by
  intro _
  refine ⟨extremizer,selfGate,axial,?_⟩
  change reading extremizer selfGate≠reading extremizer axial
  rw [self_read,axis_read]
  norm_num


abbrev mountSig := signature (Σ _ : Axis, Axis) (fun _ => Rotation) (fun _ => Gate → ℝ)
def mountActual : Realization mountSig := realize mountSig
  (fun _ p Q => mountedDifference p.1 p.2 Q) (fun e => nomatch e)
def samePointer : Realization mountSig := realize mountSig
  (fun _ p Q => mountedDifference p.1 p.1 Q) (fun e => nomatch e)
abbrev mountArena : Arena where
  signature := mountSig
  Law R := ∀ u v : Axis, u ⬝ᵥ u=1 → v ⬝ᵥ v=1 →
    IsLeast {m : ℝ | ∃ Q : Rotation, ∀ g : Gate, |R.readout () ⟨u,v⟩ Q g|≤m}
      (Real.sqrt (1-(u ⬝ᵥ v)^2)/Real.sqrt 5)

private def e₀ : Axis := ![1,0,0]
private def e₁ : Axis := ![0,1,0]

private theorem lostMount : ¬ mountArena.Law samePointer := by
  intro h
  have least := h e₀ e₁ (by norm_num [e₀,dotProduct,Fin.sum_univ_three])
    (by norm_num [e₁,dotProduct,Fin.sum_univ_three])
  have zero : Real.sqrt (1-(e₀ ⬝ᵥ e₁)^2)/Real.sqrt 5≤0 := least.2 ⟨1,fun g => by simp [samePointer,realize,mountedDifference]⟩
  norm_num [e₀,e₁,dotProduct,Fin.sum_univ_three] at zero
  exact (not_le_of_gt (by positivity : 0 < Real.sqrt 5)) zero

private def quarter : Rotation := by
  let q : Table := !![0,-1,0;1,0,0;0,0,1]
  refine ⟨q,mem_specialOrthogonalGroup_iff.mpr ⟨(mem_orthogonalGroup_iff _ _).mpr ?_,?_⟩⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [q,Matrix.mul_apply,Fin.sum_univ_three,Matrix.transpose_apply,Matrix.one_apply]
  · norm_num [q,Matrix.det_fin_three]

private theorem mountVaries : ObservationalDependence mountSig mountActual := by
  intro _
  refine ⟨⟨e₀,e₁⟩,1,quarter,?_⟩
  intro eq
  have h := congrFun eq axial
  change mountedDifference e₀ e₁ 1 axial=mountedDifference e₀ e₁ quarter axial at h
  norm_num [mountedDifference,show ((1:Rotation):Table)=1 from rfl,quarter,
    Matrix.mulVec,dotProduct,Fin.sum_univ_three,fidelity,e₀,e₁,axial,unit,sign] at h

def formEvidence : Registration formArena (type_of% @sharp_frobenius_constant) where
  actual := formActual
  bridge := Iff.rfl
  variation := ⟨sharp_frobenius_constant,sameAddress,lostForm⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity formArena.Law formActual sameAddress lostForm
  dependence := formVaries

def formAudit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@sharp_frobenius_constant) (Realization formSig) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.UnitQuaternions.HurwitzNativeFidelity.formUnit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.HurwitzNativeFidelity.formEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨formArena⟩
  objectArena := .source ⟨formArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source formArena ⟨formEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize formSig
    (fun _ h g => reading h g) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.HurwitzNativeFidelity
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body","fn","arg","body","body","domain","body","fn","arg","arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


def mountEvidence : Registration mountArena (type_of% @sharp_common_mount) where
  actual := mountActual
  bridge := Iff.rfl
  variation := ⟨sharp_common_mount,samePointer,lostMount⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity mountArena.Law mountActual samePointer lostMount
  dependence := mountVaries

def mountAudit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@sharp_common_mount) (Realization mountSig) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.UnitQuaternions.HurwitzNativeFidelity.mountUnit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.HurwitzNativeFidelity.mountEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨mountArena⟩
  objectArena := .source ⟨mountArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source mountArena ⟨mountEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize mountSig
    (fun _ p Q => mountedDifference p.1 p.2 Q) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.HurwitzNativeFidelity
    definition := none
    coordinates := #[0,1]
    readouts := #[{
      path := #["body","body","body","body","fn","arg","arg","body","arg","body","body","fn","arg","arg","fn"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


end
end Reg.D5.S3.Geometry.UnitQuaternions.HurwitzNativeFidelity
