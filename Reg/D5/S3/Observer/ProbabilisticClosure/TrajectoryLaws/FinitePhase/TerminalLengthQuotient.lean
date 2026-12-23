import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Observer.ProbabilisticClosure.TrajectoryLaws.FinitePhase.TerminalLengthQuotient
import Reg.Support.DependentFamily

namespace Reg.D5.S3.Observer.ProbabilisticClosure.TrajectoryLaws.FinitePhase.TerminalLengthQuotient
open _root_.D5.S3.Observer.ProbabilisticClosure.TrajectoryLaws.FinitePhase.TerminalLengthQuotient
open _root_.D5.S3.Observer.ProbabilisticClosure.TrajectoryLaws.FinitePhase.TwoPhaseLengthWindow
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

namespace OntoWindow

abbrev signature : Signature where
  Params := Σ n : ℕ, Weights n
  State p := ResponseMass p.1
  Output _ p := ActiveMass p.1 × ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ p w => collapsedWindow p.2 w) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {n : ℕ} (r : Weights n)
    (hi : Function.Injective r)
    (hlo : ∀ i, 1 / 3 ≤ r i) (hup : ∀ i, r i ≤ 2 / 5),
    Function.Surjective (R.readout () ⟨n,r⟩)

private def witnessRate : Weights 1 := fun _ => 1 / 3
private def witnessMass : ResponseMass 1 := (0,0,0,1)
private theorem witnessRate_inj : Function.Injective witnessRate :=
  fun i j _ => Subsingleton.elim i j
private theorem witness_lower : ∀ i, 1 / 3 ≤ witnessRate i := fun _ => le_rfl
private theorem witness_upper : ∀ i, witnessRate i ≤ 2 / 5 := by
  intro i
  norm_num [witnessRate]

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨w, hw⟩ := h witnessRate witnessRate_inj witness_lower witness_upper (0,1)
  have hh := congrArg Prod.snd hw
  change (0:ℝ) = 1 at hh
  norm_num at hh

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨⟨1,witnessRate⟩, witnessMass, 0, ?_⟩
  intro h
  have hh := congrArg Prod.snd h
  change (0:ℝ)+0+1=0+0+0 at hh
  norm_num at hh

def family : Registration arena (type_of% @collapsedWindow_surjective) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@collapsedWindow_surjective, rejected, rejected_law⟩
  sensitivity := ⟨fun i => by
    cases i
    exact ⟨rejected, fun j hj => (hj (Subsingleton.elim j ())).elim, rfl, rejected_law⟩,
    fun e => e.elim⟩
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@collapsedWindow_surjective) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Observer.ProbabilisticClosure.TrajectoryLaws.FinitePhase.TerminalLengthQuotient.OntoWindow.unit
  realizationName := `Reg.D5.S3.Observer.ProbabilisticClosure.TrajectoryLaws.FinitePhase.TerminalLengthQuotient.OntoWindow.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p w => collapsedWindow p.2 w) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.ProbabilisticClosure.TrajectoryLaws.FinitePhase.TerminalLengthQuotient
    definition := none
    coordinates := #[0,1]
    readouts := #[{
      path := #["body","body","body","body","body","arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms family
#print axioms registration

end OntoWindow

namespace TerminalTranscriptBinding
open _root_.D5.S3.Observer.ProbabilisticClosure.TrajectoryLaws
open FourthSegmentStoppedLaw NativeConditionalControl.Control

abbrev signature : Signature where
  Params := Unit
  State _ := Option Letter
  Output _ _ := Transcript
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ tag => terminalTranscript tag) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => terminalTranscript none) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := Function.Injective (R.readout () ())

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have he : (some (0 : Letter) : Option Letter) = none := h rfl
  contradiction

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨(), some 0, none, ?_⟩
  intro h
  have he : (some (0 : Letter) : Option Letter) = none := terminal_transcript_injective h
  contradiction

def family : Registration arena (type_of% @terminal_transcript_injective) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨terminal_transcript_injective, rejected, rejected_law⟩
  sensitivity := ⟨fun i => by
    cases i
    exact ⟨rejected, fun j hj => (hj (Subsingleton.elim j ())).elim, rfl, rejected_law⟩,
    fun e => e.elim⟩
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@terminal_transcript_injective) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Observer.ProbabilisticClosure.TrajectoryLaws.FinitePhase.TerminalLengthQuotient.TerminalTranscriptBinding.unit
  realizationName := `Reg.D5.S3.Observer.ProbabilisticClosure.TrajectoryLaws.FinitePhase.TerminalLengthQuotient.TerminalTranscriptBinding.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ tag => terminalTranscript tag) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.ProbabilisticClosure.TrajectoryLaws.FinitePhase.TerminalLengthQuotient
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms family
#print axioms registration
end TerminalTranscriptBinding

end
end Reg.D5.S3.Observer.ProbabilisticClosure.TrajectoryLaws.FinitePhase.TerminalLengthQuotient
