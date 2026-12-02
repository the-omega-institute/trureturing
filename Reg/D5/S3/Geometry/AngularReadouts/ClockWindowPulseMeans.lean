import D5.S3.Geometry.AngularReadouts.ClockWindowPulseMeans
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Geometry.AngularReadouts.ClockWindowPulseMeans
noncomputable section
open _root_.D5.S3.Geometry.AngularReadouts.ClockWindowPulseMeans
open _root_.D5.S3.Geometry.AngularReadouts
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

abbrev signature := Reg.Support.SingleDependentReadout.signature Window
  (fun _ => Phase) (fun _ => ℝ × ℝ)

def actual : Realization signature :=
  realize signature (fun _ n p => readings n p) (fun e => nomatch e)

/-- The comparison meter returns two zero readings for every experiment. -/
def blind : Realization signature :=
  realize signature (fun _ _ _ => (0,0)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ n p, ProfileLaw n p (R.readout () n p)

private def oneTap : Window where
  size := 1
  weight := fun _ => 1
  offset := fun _ => 0
  normalized := by simp

private theorem single (f : Phase → ℝ) (p : Phase) : output oneTap f p = f p := by
  change (∑ _ : Fin 1, 1*f (p+0)) = f p
  simp

private theorem blind_fails : ¬arena.Law blind := by
  intro law
  have h := congrArg Prod.fst ((law oneTap 0).1.trans (window_separation oneTap 0).1.symm)
  change (0:ℝ) = output oneTap first 0 at h
  rw [single] at h
  norm_num [first] at h

private theorem varies : ObservationalDependence signature actual := by
  intro _
  refine ⟨oneTap,0,(Real.pi/2,Real.pi/2),?_⟩
  change readings oneTap 0 ≠ readings oneTap (Real.pi/2,Real.pi/2)
  intro h
  have h' := congrArg Prod.fst h
  change output oneTap first 0 = output oneTap first (Real.pi/2,Real.pi/2) at h'
  rw [single,single] at h'
  norm_num [first] at h'

def evidence : Registration arena (type_of% @window_separation) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨window_separation,blind,blind_fails⟩
  sensitivity :=
    Reg.Support.SingleDependentReadout.sensitivity arena.Law actual blind blind_fails
  dependence := varies

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@window_separation) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.AngularReadouts.ClockWindowPulseMeans.unit
  realizationName := `Reg.D5.S3.Geometry.AngularReadouts.ClockWindowPulseMeans.evidence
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
    owner := `D5.S3.Geometry.AngularReadouts.ClockWindowPulseMeans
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
end Reg.D5.S3.Geometry.AngularReadouts.ClockWindowPulseMeans
