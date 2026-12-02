import D5.S3.Geometry.AngularReadouts.PairedRouteReference
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Geometry.AngularReadouts.PairedRouteReference
noncomputable section
open _root_.D5.S3.Geometry.AngularReadouts.PairedRouteReference
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

abbrev signature := Reg.Support.SingleDependentReadout.signature Design
  (fun d => Pilot d.dim) (fun d => Fin d.size → ℝ × ℝ)

def actual : Realization signature :=
  realize signature (fun _ n p => readings n p) (fun e => nomatch e)

/-- The comparison meter returns zero overlaps at every address. -/
def blind : Realization signature :=
  realize signature (fun _ _ _ => fun _ => (0,0)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ n, DesignLaw n ∧ ∀ p, ReferenceLaw n p (R.readout () n p)

private def firstPilot : Pilot 4 :=
  ⟨WithLp.toLp 2 ![1,0,0,0], by
    have h := EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 ![(1:ℝ),0,0,0])
    rw [Fin.sum_univ_four] at h
    norm_num at h
    rcases h with h | h
    · exact h
    · exact False.elim (by linarith [norm_nonneg (WithLp.toLp 2 ![(1:ℝ),0,0,0])])⟩

private def testDesign : Design := ⟨4,1,fun _ => firstPilot.val,fun _ => 0⟩

private theorem seen : (readings testDesign firstPilot (0 : Fin 1)).1 = 1 := by
  change inner ℝ firstPilot.val firstPilot.val=1
  rw [real_inner_self_eq_norm_sq,firstPilot.property]
  norm_num

private def antipode : Pilot 4 := ⟨-firstPilot.val,by simp [firstPilot.property]⟩

private theorem reversed : (readings testDesign antipode (0 : Fin 1)).1 = -1 := by
  change inner ℝ firstPilot.val (-firstPilot.val) = -1
  rw [inner_neg_right,real_inner_self_eq_norm_sq,firstPilot.property]
  norm_num

private theorem blind_fails : ¬arena.Law blind := by
  intro h
  have eq := congrArg (fun f : Fin 1 → ℝ × ℝ => (f 0).1) ((h testDesign).2 firstPilot).1
  change (0:ℝ) = (readings testDesign firstPilot (0 : Fin 1)).1 at eq
  rw [seen] at eq
  norm_num at eq

private theorem varies : ObservationalDependence signature actual := by
  intro _
  refine ⟨testDesign,firstPilot,antipode,?_⟩
  intro eq
  have v := congrArg (fun f : Fin 1 → ℝ × ℝ => (f 0).1) eq
  change (readings testDesign firstPilot (0 : Fin 1)).1=(readings testDesign antipode (0 : Fin 1)).1 at v
  rw [seen,reversed] at v
  norm_num at v

def evidence : Registration arena (type_of% @blind_reference_law) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨blind_reference_law,blind,blind_fails⟩
  sensitivity :=
    Reg.Support.SingleDependentReadout.sensitivity arena.Law actual blind blind_fails
  dependence := varies

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@blind_reference_law) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.AngularReadouts.PairedRouteReference.unit
  realizationName := `Reg.D5.S3.Geometry.AngularReadouts.PairedRouteReference.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ n p => readings n p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.AngularReadouts.PairedRouteReference
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body","arg","body","arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Geometry.AngularReadouts.PairedRouteReference
