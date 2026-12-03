import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Observer.Conditioning.TwoSignPhaseArc
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

open Filter Topology
noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Observer.Conditioning.TwoSignPhaseArc
open _root_.D5.S3.Observer.Conditioning.TwoSignPhaseArc
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit

abbrev signedReference := SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

def measured : Realization signedReference := realize signedReference (fun _ _ n => n) (fun e => nomatch e)

def erased : Realization signedReference := realize signedReference (fun _ _ _ => 0) (fun e => nomatch e)

private theorem depends : ObservationalDependence signedReference measured := by
  intro _
  exact ⟨(), 0, 1, by change (0 : ℝ) ≠ 1; norm_num⟩

abbrev phaseArena : Arena where
  signature := signedReference
  Law observer := ∀ (c s a b x y U V M : ℝ) (_hU : 0≤U) (_hV : 0≤V),
    addressTV (observer.readout () () a) b=magnitude a b/2 ∧
    paired c s a b x y=max (|c| * |a|+|s| * |x|) (|c| * |b|+|s| * |y|) ∧
    ((∃ i j k l, magnitude i j=U ∧ magnitude k l=V ∧ paired c s i j k l=M) ↔
      max (|c| * U) (|s| * V) ≤ M ∧ M ≤ |c| * U+|s| * V)

private theorem erased_fails : ¬ phaseArena.Law erased := by
  intro h
  have bad := (h 0 0 1 0 0 0 0 0 0 le_rfl le_rfl).1
  change addressTV 0 0=magnitude 1 0/2 at bad
  norm_num [addressTV,magnitude] at bad

def registrationEvidence : Registration phaseArena (type_of% (@minimax_arc)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@minimax_arc,erased,erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity phaseArena.Law measured erased erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@minimax_arc) (Realization signedReference) Unit Unit where
  unitName := `D5.S3.Observer.Conditioning.TwoSignPhaseArc.minimax_arc.audit
  realizationName := `Reg.D5.S3.Observer.Conditioning.TwoSignPhaseArc.registrationEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨phaseArena⟩
  objectArena := .source ⟨phaseArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source phaseArena ⟨registrationEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signedReference (fun _ _ e => e) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The source-bound producer derives escape_from from the source selection for the first signed reference discrepancy.
  -- CompiledSourceContract.validate requires an empty fromObject and an open continuation.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Conditioning.TwoSignPhaseArc
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","body","body","body","body","fn","arg","fn","arg","fn","arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Observer.Conditioning.TwoSignPhaseArc
