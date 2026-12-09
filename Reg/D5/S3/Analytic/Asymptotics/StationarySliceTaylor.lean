import D5.S3.Analytic.Asymptotics.StationarySliceTaylor
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The quadratic estimate depends on the value at the moved endpoint. -/

set_option autoImplicit false

noncomputable section

namespace Reg.D5.S3.Analytic.Asymptotics.StationarySliceTaylor

open _root_.D5.S3.Analytic.Asymptotics.StationarySliceTaylor (stationary_slice_remainder)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Asymptotics Filter LeanInformationAudit Set
open scoped _root_.Asymptotics ContDiff Topology

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ × ℝ → ℝ)
    (fun _ => ℝ × ℝ → ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ F => F) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => 1) (fun e => nomatch e)

private def arena : Arena where
  signature := signature
  Law R := ∀ {F : ℝ × ℝ → ℝ} {a b : ℝ → ℝ} {U : ℝ},
    ContDiffAt ℝ 2 F (0, 0) →
    (fun q => F (0, q) - F (0, 0) - U * q ^ 2) =o[𝓝[>] (0 : ℝ)] (fun q => q ^ 2) →
    Tendsto a (𝓝[>] (0 : ℝ)) (𝓝 0) → Tendsto b (𝓝[>] (0 : ℝ)) (𝓝 0) →
    (∀ᶠ δ in 𝓝[>] (0 : ℝ), a δ ≤ b δ) →
    (∀ᶠ δ in 𝓝[>] (0 : ℝ), HasDerivAt (fun y => F (δ, y)) 0 (a δ)) →
    (fun δ => R.readout () () F (δ, b δ) - F (δ, a δ) - U * (b δ - a δ) ^ 2)
      =o[𝓝[>] (0 : ℝ)] (fun δ => (b δ - a δ) ^ 2)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hF : ContDiffAt ℝ 2 (fun _ : ℝ × ℝ => (0 : ℝ)) (0, 0) := contDiffAt_const
  have hbase : (fun q : ℝ => (0 : ℝ) - 0 - 0 * q ^ 2) =o[𝓝[>] (0 : ℝ)]
      (fun q => q ^ 2) := by simpa only [sub_zero, zero_mul] using isLittleO_zero _ _
  have hs : ∀ᶠ δ in 𝓝[>] (0 : ℝ), HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 (0 : ℝ) :=
    Eventually.of_forall fun _ => hasDerivAt_const _ _
  have hbad := h (F := fun _ => 0) (a := fun _ => 0) (b := fun _ => 0) (U := 0) hF hbase
    tendsto_const_nhds tendsto_const_nhds (Eventually.of_forall fun _ => le_rfl) hs
  change (fun _ : ℝ => (1 : ℝ) - 0 - 0 * (0 - 0) ^ 2)
    =o[𝓝[>] (0 : ℝ)] (fun _ => ((0 : ℝ) - 0) ^ 2) at hbad
  obtain ⟨δ, hδ⟩ := (hbad.bound zero_lt_one).exists
  norm_num at hδ

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), (fun _ => 0), (fun _ => 1), ?_⟩
  intro h
  have hvalue := congrFun h (0, 0)
  norm_num [actual, realize] at hvalue

def family : Registration arena (type_of% @stationary_slice_remainder) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@stationary_slice_remainder, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

set_option linter.style.longLine false in
def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@stationary_slice_remainder) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.Asymptotics.StationarySliceTaylor.stationary_slice_remainder.audit
  realizationName := `Reg.D5.S3.Analytic.Asymptotics.StationarySliceTaylor.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Asymptotics.StationarySliceTaylor
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "body", "fn", "arg", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.Asymptotics.StationarySliceTaylor
