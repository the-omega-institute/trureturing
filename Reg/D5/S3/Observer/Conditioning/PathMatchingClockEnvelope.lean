import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Observer.Conditioning.PathMatchingClockEnvelope
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Observer.Conditioning.PathMatchingClockEnvelope
open _root_.D5.S3.Observer.Conditioning.PathMatchingClockEnvelope
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit

abbrev pathSignature := SingleDependentReadout.signature Unit (fun _ => List ℝ × ℝ) (fun _ => ℝ)
def measured : Realization pathSignature :=
  realize pathSignature (fun _ _ b => value b) (fun e => nomatch e)
def erased : Realization pathSignature :=
  realize pathSignature (fun _ _ _ => 0) (fun e => nomatch e)

private def oneEdge : List ℝ × ℝ := ([1], 1)

private theorem depends : ObservationalDependence pathSignature measured := by
  intro _
  refine ⟨(), ([], 1), oneEdge, ?_⟩
  change value ([], 1) ≠ value oneEdge
  norm_num [value, oneEdge, coefficients]

abbrev pathArena : Arena where
  signature := pathSignature
  Law observer := ∀ p : List ℝ × ℝ, 0 ≤ p.2 → p.2 ≤ 1 →
    Optimal p.1 p.2 (observer.readout () () p)

private theorem erased_fails : ¬ pathArena.Law erased := by
  intro law
  have opt := law oneEdge (by norm_num [oneEdge]) (by norm_num [oneEdge])
  have witness : Score (fun _ _ => True) [1] 1 1 :=
    ⟨1, 0, by norm_num, le_rfl, trivial, rfl, by norm_num⟩
  have impossible := opt.1 1 witness
  change (1 : ℝ) ≤ 0 at impossible
  norm_num at impossible

def registrationEvidence : Registration pathArena (type_of% (@sharp_path_envelope)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@sharp_path_envelope, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity pathArena.Law measured erased erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@sharp_path_envelope) (Realization pathSignature) Unit Unit where
  unitName := `D5.S3.Observer.Conditioning.PathMatchingClockEnvelope.sharp_path_envelope.audit
  realizationName := `Reg.D5.S3.Observer.Conditioning.PathMatchingClockEnvelope.registrationEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨pathArena⟩
  objectArena := .source ⟨pathArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source pathArena ⟨registrationEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize pathSignature (fun _ _ b => value b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The source-bound producer derives escape_from from the source selection for the support value at the path and its first capacity.
  -- CompiledSourceContract.validate requires an empty fromObject and an open continuation.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Conditioning.PathMatchingClockEnvelope
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","body","arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Observer.Conditioning.PathMatchingClockEnvelope
