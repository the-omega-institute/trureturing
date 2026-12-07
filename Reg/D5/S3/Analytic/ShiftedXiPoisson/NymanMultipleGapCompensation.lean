import D5.S3.Analytic.ShiftedXiPoisson.NymanMultipleGapCompensation
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The compensated integrand depends on the resolvent order. -/

set_option autoImplicit false

open Filter LeanInformationAudit Set
open scoped Topology

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanMultipleGapCompensation

open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanMultipleGapCompensation
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℕ (fun _ => ℕ)
    (fun r => (Fin (r + 1) → ℝ) → ℝ → ℝ)

private def actual : Realization signature :=
  realize signature (fun _ r k => compensatedIntegrand k r) (fun e => nomatch e)

private def zeroIntegrand : Realization signature :=
  realize signature (fun _ _ _ _ _ => 0) (fun e => nomatch e)

private def coefficient (k r : ℕ) : ℝ :=
  2 * ∑ j ∈ Finset.range (k + 3),
    ((k + 3 + r - 1 - j).choose r : ℝ) * ((Nat.centralBinom j : ℝ) / 4^j)

private def arena : Arena where
  signature := signature
  Law R := ∀ (k r : ℕ),
    let A := R.readout () r k
    ∀ (p : ℝ → Fin (r + 1) → ℝ),
      (∀ i, Tendsto (fun e => p e i) (𝓝[>] 0) (𝓝 0)) →
      Tendsto (fun e => (4 / Real.pi) * ∫ u : ℝ in Ioi 0, A (p e) u)
        (𝓝[>] 0) (𝓝 (coefficient k r))

private theorem zero_rejected : ¬ arena.Law zeroIntegrand := by
  intro h
  have hh := h 0 0 (fun _ _ => 0) (fun _ => tendsto_const_nhds)
  have hz : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[>] 0) (𝓝 (coefficient 0 0)) := by
    simpa [zeroIntegrand, realize] using hh
  have he := tendsto_nhds_unique hz (tendsto_const_nhds (x := (0 : ℝ)))
  norm_num [coefficient, Finset.sum_range_succ, Nat.centralBinom, Nat.choose] at he

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨0, 0, 1, fun he => ?_⟩
  have h (k : ℕ) : Tendsto
      (fun _ : ℝ => (4 / Real.pi) * ∫ u : ℝ in Ioi 0, compensatedIntegrand k 0 (fun _ => 0) u)
      (𝓝[>] 0) (𝓝 (coefficient k 0)) :=
    zero_depth_multiple_gap_compensation k 0 (fun _ _ => 0) (fun _ => tendsto_const_nhds)
  change compensatedIntegrand 0 0 = compensatedIntegrand 1 0 at he
  have h0 := h 0
  rw [he] at h0
  have hbad := tendsto_nhds_unique h0 (h 1)
  norm_num [coefficient, Finset.sum_range_succ, Nat.centralBinom, Nat.choose] at hbad

def family : Registration arena (type_of% @zero_depth_multiple_gap_compensation) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@zero_depth_multiple_gap_compensation, zeroIntegrand, zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual
    zeroIntegrand zero_rejected
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@zero_depth_multiple_gap_compensation) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.NymanMultipleGapCompensation.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanMultipleGapCompensation.family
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
    owner := `D5.S3.Analytic.ShiftedXiPoisson.NymanMultipleGapCompensation
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "value"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanMultipleGapCompensation
