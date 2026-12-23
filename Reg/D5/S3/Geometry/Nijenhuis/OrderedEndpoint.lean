import D5.S3.Geometry.Nijenhuis.OrderedEndpoint
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

noncomputable section
open Polynomial
open _root_.D5.S3.Geometry.Nijenhuis.SimpleWallRegularization
open _root_.D5.S3.Geometry.Nijenhuis.OrderedEndpoint
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

namespace Reg.D5.S3.Geometry.Nijenhuis.OrderedEndpoint
open LeanInformationAudit

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature ℝ[X] (fun _ => Phase) (fun _ => ℝ × ℝ)

private def actual : Realization signature :=
  realize signature (fun _ c s => (hamiltonianField (originalHamiltonian c) s).1)
    (fun e => nomatch e)

private def blind : Realization signature :=
  realize signature (fun _ _ _ => (0,0)) (fun e => nomatch e)

private def law (R : Realization signature) : Prop :=
  ∀ (c : ℝ[X]) (s : Phase), s.1.2 ≠ 0 →
    R.readout () c s = (s.2.2, s.2.1 + s.1.1*s.2.2)

private abbrev arena : Arena := ⟨signature, law⟩

private theorem blind_fails : ¬ law blind := by
  intro h
  have hbad := h 0 ((0,1),(0,1)) (by norm_num)
  have contradiction : (0 : ℝ) = 1 := congrArg Prod.fst hbad
  exact zero_ne_one contradiction

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨0, ((0,1),(0,0)), ((0,1),(0,1)), ?_⟩
  change (hamiltonianField (originalHamiltonian 0) ((0,1),(0,0))).1 ≠
    (hamiltonianField (originalHamiltonian 0) ((0,1),(0,1))).1
  rw [configurationField 0 _ (by norm_num), configurationField 0 _ (by norm_num)]
  norm_num

def source : Registration arena (type_of% @configurationField) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨configurationField, blind, blind_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity law actual blind blind_fails
  dependence := dependence

def projectedVelocityRegistration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@configurationField) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.Nijenhuis.OrderedEndpoint.projectedVelocityUnit
  realizationName := `Reg.D5.S3.Geometry.Nijenhuis.OrderedEndpoint.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ c s => (hamiltonianField (originalHamiltonian c) s).1)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Nijenhuis.OrderedEndpoint
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body","body","body","fn","arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Geometry.Nijenhuis.OrderedEndpoint

