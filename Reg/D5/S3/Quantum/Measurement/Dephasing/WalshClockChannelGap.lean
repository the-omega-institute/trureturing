import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.Measurement.Dephasing.WalshClockChannelGap
import Reg.Support.SingleDependentReadout

/-! Bind the success-weighted error and the exact channel attainer. -/

open _root_.D5.S3.Quantum.Measurement.Dephasing.WalshClockChannelGap
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Foundation.FiniteTraceDistance (traceNorm traceNorm_of_posSemidef)
open LeanInformationAudit Matrix
open scoped ComplexOrder

noncomputable section

namespace Reg.D5.S3.Quantum.Measurement.Dephasing.WalshClockChannelGap

private abbrev Label := Fin 2 × Fin 4
private abbrev Op := Matrix Label Label ℂ
private abbrev Map := Op →ₗ[ℂ] Op

namespace Lower

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℝ (fun _ => Map) (fun _ => ℝ)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (η : ℝ), η ≤ 1 → ∀ Φ : Map,
    (∀ A : Op, A.PosSemidef → (Φ A).PosSemidef) →
    gap η * (trace (Φ 1)).re ≤ R.readout () η Φ

private def actual : Realization signature :=
  realize signature (fun _ η Φ => weightedError η Φ) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem control (R : Realization signature) (h : arena.Law R) :
    (1 / 2 : ℝ) ≤ R.readout () (1 / 2) LinearMap.id := by
  have hb := h (1 / 2) (by norm_num) LinearMap.id (fun _ hp => hp)
  norm_num [gap, wrongWeight, trace_one, Fintype.card_prod] at hb ⊢
  exact hb

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  have h := control rejected law
  change (1 / 2 : ℝ) ≤ 0 at h
  norm_num at h

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨1 / 2, LinearMap.id, 0, ?_⟩
  have hf : (1 / 2 : ℝ) ≤ weightedError (1 / 2) LinearMap.id :=
    control actual walsh_clock_channel_lower
  have hn : traceNorm (0 : Op) = 0 := by
    simpa using traceNorm_of_posSemidef (PosSemidef.zero (n := Label) (R := ℂ))
  change weightedError (1 / 2) LinearMap.id ≠ weightedError (1 / 2) 0
  have hz : weightedError (1 / 2) 0 = 0 := by simp [weightedError, hn]
  rw [hz]
  exact ne_of_gt (lt_of_lt_of_le (by norm_num) hf)

def family : Registration arena (type_of% @walsh_clock_channel_lower) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨walsh_clock_channel_lower, rejected, rejected_law⟩
  sensitivity :=
    _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@walsh_clock_channel_lower) (Realization signature) Unit Unit where
  unitName := .str
    (.str `D5.S3.Quantum.Measurement.Dephasing.WalshClockChannelGap "walsh_clock_channel_lower") "audit"
  realizationName :=
    `Reg.D5.S3.Quantum.Measurement.Dephasing.WalshClockChannelGap.Lower.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ η Φ => weightedError η Φ) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Measurement.Dephasing.WalshClockChannelGap
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Lower

namespace Attainment

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Label (fun _ => ℝ) (fun _ => ℝ)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (a : Label) (η : ℝ), 0 ≤ η → η ≤ 1 →
    R.readout () a η = gap η

private def actual : Realization signature :=
  realize signature (fun _ a η => attainingError a η) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  have h := law (0, 0) (1 / 2) (by norm_num) (by norm_num)
  change (0 : ℝ) = gap (1 / 2) at h
  norm_num [gap, wrongWeight] at h

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(0, 0), 1 / 2, 1, ?_⟩
  change attainingError (0, 0) (1 / 2) ≠ attainingError (0, 0) 1
  rw [walsh_clock_channel_attained _ _ (by norm_num) (by norm_num),
    walsh_clock_channel_attained _ _ (by norm_num) (by norm_num)]
  norm_num [gap, wrongWeight]

def family : Registration arena (type_of% @walsh_clock_channel_attained) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨walsh_clock_channel_attained, rejected, rejected_law⟩
  sensitivity :=
    _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@walsh_clock_channel_attained) (Realization signature) Unit Unit where
  unitName := .str
    (.str `D5.S3.Quantum.Measurement.Dephasing.WalshClockChannelGap
      "walsh_clock_channel_attained") "audit"
  realizationName :=
    `Reg.D5.S3.Quantum.Measurement.Dephasing.WalshClockChannelGap.Attainment.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ a η => attainingError a η) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Measurement.Dephasing.WalshClockChannelGap
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Attainment

end Reg.D5.S3.Quantum.Measurement.Dephasing.WalshClockChannelGap
