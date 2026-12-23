import D5.S3.Quantum.Analysis.NullConeGravity.RadiationTraceRoot
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Tactic.NormNum
import Reg.Support.UniverseSingleReadout

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Analysis.NullConeGravity.RadiationTraceRoot
open Filter LeanInformationAudit
open scoped Topology

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Quantum.Analysis.NullConeGravity.RadiationTraceRoot

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℝ)
    (fun _ => ℝ → ℝ → ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ a => secondQuotient a) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R :=
    let readout : ℝ → ℝ → ℝ → ℝ := R.readout () ()
    ∀ a b : ℝ, Tendsto (readout a b) (𝓝[≠] 0) (𝓝 ((3 * a ^ 2 - b) / 8))

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have hz := law 1 0
  change Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[≠] 0) (𝓝 ((3 * (1 : ℝ) ^ 2 - 0) / 8)) at hz
  have he := tendsto_nhds_unique tendsto_const_nhds hz
  norm_num at he

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  intro hsame
  have he : secondQuotient 0 0 = secondQuotient 1 0 :=
    congrArg (fun g : ℝ → ℝ → ℝ => g 0) hsame
  have h0 := radiation_trace_root 0 0
  have h1 := radiation_trace_root 1 0
  change Tendsto (secondQuotient 0 0) (𝓝[≠] 0) (𝓝 ((3 * (0 : ℝ) ^ 2 - 0) / 8)) at h0
  change Tendsto (secondQuotient 1 0) (𝓝[≠] 0) (𝓝 ((3 * (1 : ℝ) ^ 2 - 0) / 8)) at h1
  rw [he] at h0
  have h := tendsto_nhds_unique h0 h1
  norm_num at h

def source : Registration arena (type_of% @radiation_trace_root) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@radiation_trace_root, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@radiation_trace_root) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Quantum.Analysis.NullConeGravity.RadiationTraceRoot.radiation_trace_root.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Analysis.NullConeGravity.RadiationTraceRoot.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ a => secondQuotient a) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Analysis.NullConeGravity.RadiationTraceRoot
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.Analysis.NullConeGravity.RadiationTraceRoot
