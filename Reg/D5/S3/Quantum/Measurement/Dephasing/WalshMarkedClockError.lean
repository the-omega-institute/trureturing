import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.Measurement.Dephasing.WalshMarkedClockError
import Reg.Support.SingleDependentReadout

/-! Bind the success-weighted error and the exact channel attainer. -/

open _root_.D5.S3.Quantum.Measurement.Dephasing.WalshMarkedClockError
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Foundation.FiniteTraceDistance (traceNorm traceNorm_of_posSemidef)
open _root_.D5.S3.Quantum.Foundation.FiniteStateChannel (QuantumChannel)
open _root_.D5.S3.Quantum.Measurement.Dephasing.WalshClockChannelGap (pinched)
open LeanInformationAudit Matrix
open scoped ComplexOrder

noncomputable section

namespace Reg.D5.S3.Quantum.Measurement.Dephasing.WalshMarkedClockError

private abbrev Label := Fin 2 × Fin 4
private abbrev Op := Matrix Label Label ℂ
private abbrev Map := Op →ₗ[ℂ] Op

private abbrev MarkedMaps := Fin 2 → Map

namespace Lower

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (ℝ × ℝ) (fun _ => MarkedMaps) (fun _ => ℝ)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (rates : ℝ × ℝ), 0 < rates.1 → rates.1 < 1 → 0 ≤ rates.2 → rates.2 ≤ 1 →
    ∀ Φ : MarkedMaps, (∀ m (A : Op), A.PosSemidef → (Φ m A).PosSemidef) →
    markedGap rates.1 rates.2 * (∑ a, (trace (markedOutput rates.1 rates.2 Φ a)).re) ≤
      R.readout () rates Φ

private def actual : Realization signature :=
  realize signature (fun _ p Φ => weightedMarkedError p.1 p.2 Φ) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private def identityBranches : MarkedMaps := fun _ => LinearMap.id

private theorem control (R : Realization signature) (h : arena.Law R) :
    (1 / 2 : ℝ) ≤ R.readout () (1 / 2, 0) identityBranches := by
  have hb := h (1 / 2, 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    identityBranches (fun _ _ hp => hp)
  have htrace (a : Label) : (trace (markedOutput (1 / 2) 0 identityBranches a)).re = 1 := by
    have he : markedOutput (1 / 2) 0 identityBranches a = pinched (1 / 2) a := by
      unfold markedOutput
      have hw (m : Fin 2) :
          (if a.1 = m then (1 + 0 : ℝ) / 2 else (1 - 0) / 2) = 1 / 2 := by
        split <;> norm_num
      change (∑ m : Fin 2, (↑(if a.1 = m then (1 + 0 : ℝ) / 2 else (1 - 0) / 2) : ℂ) •
        pinched (1 / 2) a) = _
      simp only [hw, Fin.sum_univ_two, ← add_smul]
      norm_num
    rw [he]
    change (trace ((1 - ((1 / 2 : ℝ) : ℂ)) • diagonal
      (fun i : Label => if i = a then 1 else 0) + (((1 / 2 : ℝ) : ℂ) / 8) • (1 : Op))).re = 1
    norm_num [trace_add, trace_smul, trace_diagonal, trace_one, Fintype.card_prod]
  have hsum : (∑ a : Label, (trace (markedOutput (1 / 2) 0 identityBranches a)).re) = 8 := by
    simp only [htrace, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    norm_num [Fintype.card_prod]
  rw [hsum] at hb
  norm_num [markedGap] at hb
  exact hb

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  have h := control rejected law
  change (1 / 2 : ℝ) ≤ 0 at h
  norm_num at h

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(1 / 2, 0), identityBranches, fun _ => 0, ?_⟩
  have ha : arena.Law actual := walsh_marked_clock_lower
  have hf := control actual ha
  have hn : traceNorm (0 : Op) = 0 := by
    simpa using traceNorm_of_posSemidef (PosSemidef.zero (n := Label) (R := ℂ))
  change weightedMarkedError (1 / 2) 0 identityBranches ≠ weightedMarkedError (1 / 2) 0 (fun _ => 0)
  have hz : weightedMarkedError (1 / 2) 0 (fun _ => 0) = 0 := by
    simp [weightedMarkedError, markedOutput, hn]
  rw [hz]
  exact ne_of_gt (lt_of_lt_of_le (by norm_num) hf)

def family : Registration arena (type_of% @walsh_marked_clock_lower) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨walsh_marked_clock_lower, rejected, rejected_law⟩
  sensitivity :=
    _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@walsh_marked_clock_lower) (Realization signature) Unit Unit where
  unitName := .str
    (.str `D5.S3.Quantum.Measurement.Dephasing.WalshMarkedClockError "walsh_marked_clock_lower") "audit"
  realizationName :=
    .str `Reg.D5.S3.Quantum.Measurement.Dephasing.WalshMarkedClockError.Lower "family"
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ p Φ => weightedMarkedError p.1 p.2 Φ) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Measurement.Dephasing.WalshMarkedClockError
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Lower

namespace Attainment

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℝ (fun _ => ℝ) (fun _ => Label → ℝ)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (η k : ℝ), 0 < η → η < 1 → 0 ≤ k →
    (∀ m : Fin 2, ∃ C : QuantumChannel Label (Option Label), ∀ (A : Op) y z,
      CStarMatrix.ofMatrix.symm (C.toCompletelyPositiveMap (CStarMatrix.ofMatrix A))
        (some y) (some z) = attainingBranch η k m A y z) ∧
    0 < attainingWeight η k ∧
    (∀ a : Label, (trace (markedOutput η k (attainingBranch η k) a)).re = attainingWeight η k) ∧
    R.readout () η k = fun _ => attainingWeight η k * markedGap η k

private def actual : Realization signature :=
  realize signature (fun _ η k => attainingError η k) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => 0) (fun e => nomatch e)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  have h := congrFun (law (1 / 2) 0 (by norm_num) (by norm_num) (by norm_num)).2.2.2
    ((0, 0) : Label)
  change (0 : ℝ) = attainingWeight (1 / 2) 0 * markedGap (1 / 2) 0 at h
  norm_num [attainingWeight, markedGap] at h

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨1 / 2, 0, 1 / 2, ?_⟩
  change attainingError (1 / 2) 0 ≠ attainingError (1 / 2) (1 / 2)
  intro h
  rw [(walsh_marked_clock_attained _ _ (by norm_num) (by norm_num) (by norm_num)).2.2.2,
    (walsh_marked_clock_attained _ _ (by norm_num) (by norm_num) (by norm_num)).2.2.2] at h
  have he := congrFun h ((0, 0) : Label)
  norm_num [attainingWeight, markedGap] at he

def family : Registration arena (type_of% @walsh_marked_clock_attained) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨walsh_marked_clock_attained, rejected, rejected_law⟩
  sensitivity :=
    _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@walsh_marked_clock_attained) (Realization signature) Unit Unit where
  unitName := .str
    (.str `D5.S3.Quantum.Measurement.Dephasing.WalshMarkedClockError
      "walsh_marked_clock_attained") "audit"
  realizationName :=
    `Reg.D5.S3.Quantum.Measurement.Dephasing.WalshMarkedClockError.Attainment.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ η k => attainingError η k) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Measurement.Dephasing.WalshMarkedClockError
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "arg", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Attainment

end Reg.D5.S3.Quantum.Measurement.Dephasing.WalshMarkedClockError
