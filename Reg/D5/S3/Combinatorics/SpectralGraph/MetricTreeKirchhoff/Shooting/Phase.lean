import D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Shooting.Phase
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Source-bound audit of the rotation used in the shooting phase. -/

set_option autoImplicit false
noncomputable section

namespace Reg.D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Shooting.Phase

open Pineda42339
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature (Σ _ : ℝ, ℝ) (fun _ => ℝ) (fun _ => State)

def actual : Realization signature :=
  realize signature (fun _ p h => rotate h (polar p.1 p.2)) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => (0,0)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (h r θ : ℝ), R.readout () ⟨r,θ⟩ h = polar r (θ + h)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have he := congrArg Prod.fst (h 0 1 0)
  norm_num [rejected, realize, polar] at he

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨⟨1,0⟩,0,Real.pi,?_⟩
  intro h
  have he := congrArg Prod.fst h
  norm_num [actual, realize, rotate, polar] at he

def family : _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily.Registration arena
    (type_of% @rotate_polar) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨rotate_polar,rejected,rejected_law⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law
    actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@rotate_polar) (Realization signature) Unit Unit where
  unitName := `Pineda42339.rotate_polar.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Shooting.Phase.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p h => rotate h (polar p.1 p.2)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Shooting.Phase
    definition := none
    coordinates := #[1,2]
    readouts := #[{
      path := #["body","body","body","fn","arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn","arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms registration

end Reg.D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Shooting.Phase
