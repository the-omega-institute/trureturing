import D5.S3.Geometry.ProjectionRange.EqualShareContinuation
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Geometry.ProjectionRange.EqualShareContinuation
noncomputable section
open _root_.D5.S3.Geometry.ProjectionRange.EqualShareContinuation
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

abbrev signature := Reg.Support.SingleDependentReadout.signature Tilt
  (fun _ => EqualPair) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ n p => gap n p) (fun e => nomatch e)

/-- The comparison meter reports zero separation for every matched pair. -/
def blind : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ n p, Separation n p (R.readout () n p)

private def crossTilt : Tilt := ⟨0,1,by norm_num,by norm_num,by norm_num⟩
private def e₁ : Pointer := ⟨WithLp.toLp 2 ![0,1,0],by
  rw [EuclideanSpace.norm_eq]
  norm_num [Fin.sum_univ_three]⟩
private def e₂ : Pointer := ⟨WithLp.toLp 2 ![0,0,1],by
  rw [EuclideanSpace.norm_eq]
  norm_num [Fin.sum_univ_three]⟩

private def same : EqualPair := ⟨e₁,e₁,rfl⟩
private def separated : EqualPair := ⟨e₁,e₂,rfl⟩

private theorem observations : gap crossTilt same=0 ∧ gap crossTilt separated=1 := by
  norm_num [gap,finalShare,crossTilt,same,separated,e₁,e₂]

private theorem blind_fails : ¬arena.Law blind := by
  intro h
  have eq := (h crossTilt separated).1
  change (0:ℝ)=gap crossTilt separated at eq
  rw [observations.2] at eq
  norm_num at eq

private theorem varies : ObservationalDependence signature actual := by
  intro _
  refine ⟨crossTilt,same,separated,?_⟩
  change gap crossTilt same ≠ gap crossTilt separated
  rw [observations.1,observations.2]
  norm_num

def evidence : Registration arena (type_of% @equal_share_gap) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨equal_share_gap,blind,blind_fails⟩
  sensitivity :=
    Reg.Support.SingleDependentReadout.sensitivity arena.Law actual blind blind_fails
  dependence := varies

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@equal_share_gap) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.ProjectionRange.EqualShareContinuation.unit
  realizationName := `Reg.D5.S3.Geometry.ProjectionRange.EqualShareContinuation.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ n p => gap n p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProjectionRange.EqualShareContinuation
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
end Reg.D5.S3.Geometry.ProjectionRange.EqualShareContinuation
