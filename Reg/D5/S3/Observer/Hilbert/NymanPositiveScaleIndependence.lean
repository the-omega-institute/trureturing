import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Observer.Hilbert.NymanPositiveScaleIndependence

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Observer.Hilbert.NymanPositiveScaleIndependence
open _root_.D5.S3.Observer.Hilbert.NymanBeurlingFiniteGramDistance
open LeanInformationAudit

namespace Reg.D5.S3.Observer.Hilbert.NymanPositiveScaleIndependence

abbrev signature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => Set.Ioi (0 : ℝ)) (fun _ => Carrier)

def actual : Realization signature :=
  realize signature (fun _ _ a => source a a.property) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := LinearIndependent ℂ (fun a => R.readout () () a)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact h.ne_zero (⟨1, by norm_num⟩ : Set.Ioi (0 : ℝ)) rfl

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, ?_⟩
  intro h
  have he := positive_scale_linearIndependent.injective h
  have he' := congrArg (fun a : Set.Ioi (0 : ℝ) => (a : ℝ)) he
  norm_num at he'

def family : Registration arena (type_of% @positive_scale_linearIndependent) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨positive_scale_linearIndependent, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@positive_scale_linearIndependent) (Realization signature) Unit Unit where
  unitName := `D5.S3.Observer.Hilbert.NymanPositiveScaleIndependence.positive_scale_linearIndependent.audit
  realizationName := `Reg.D5.S3.Observer.Hilbert.NymanPositiveScaleIndependence.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ a => source a a.property) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Hilbert.NymanPositiveScaleIndependence
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "body"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms family
end Reg.D5.S3.Observer.Hilbert.NymanPositiveScaleIndependence
