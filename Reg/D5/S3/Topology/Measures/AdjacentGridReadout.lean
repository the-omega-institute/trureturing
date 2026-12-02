import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Topology.Measures.AdjacentGridReadout

/-! The local curvature is the norm of a complex second difference. Erasing this readout
admits a quadratic observable at zero budget, contrary to its actual neighbor test. -/

noncomputable section
open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Topology.Measures.AdjacentGridReadout

namespace Reg.D5.S3.Topology.Measures.AdjacentGridReadout

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℂ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ y => ‖y‖) (fun e => nomatch e)

def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (f : ℤ → ℂ) (C : ℝ), AdjacentBound f C ↔
    ∀ j, R.readout () () ((f (j+1)-f j)-(f j-f (j-1))) ≤ 2*C

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  let f (j : ℤ) : ℂ := (j : ℂ)^2
  have all : AdjacentBound f 0 := (law f 0).2 (by intro j; change (0:ℝ) ≤ 2*0; norm_num)
  have impossible := ((adjacentBound_iff_second_difference f 0).1 all) 0
  norm_num [f] at impossible

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨(), 0, 1, ?_⟩
  change ‖(0 : ℂ)‖ ≠ ‖(1 : ℂ)‖
  norm_num

def source : Registration arena (type_of% (@adjacentBound_iff_second_difference)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@adjacentBound_iff_second_difference, erased, erased_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@adjacentBound_iff_second_difference) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Topology.Measures.AdjacentGridReadout.unit
  realizationName := `Reg.D5.S3.Topology.Measures.AdjacentGridReadout.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ y => ‖y‖) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.Measures.AdjacentGridReadout
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Topology.Measures.AdjacentGridReadout
