import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Quantum.Entanglement.BellDiagonalCHSH.ConcurrenceTail

/-! Source-bound observations of the strict concurrence tail in the Bell tetrahedron. -/

namespace Reg.D5.S3.Quantum.Entanglement.BellDiagonalCHSH.ConcurrenceTail

open _root_.D5.S3.Quantum.Entanglement.BellDiagonalCHSH
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit MeasureTheory

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

private abbrev thresholdSignature := signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def survival (a : ℝ) : ℝ :=
  volume.real (concurrenceTail a) / volume.real tetrahedron

private def meanQuotient (a : ℝ) : ℝ :=
  (∫ p in concurrenceTail a, scoreSq p.1 p.2.1 p.2.2 ∂volume) /
    volume.real (concurrenceTail a)

private def actualSurvival : Realization thresholdSignature :=
  realize thresholdSignature (fun _ _ a => survival a) (fun e => nomatch e)

private def actualMean : Realization thresholdSignature :=
  realize thresholdSignature (fun _ _ a => meanQuotient a) (fun e => nomatch e)

private def zeroReadout : Realization thresholdSignature :=
  realize thresholdSignature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev survivalArena : Arena where
  signature := thresholdSignature
  Law R := ∀ a : ℝ, R.readout () () a =
    if a < 0 then 1 else if a < 1 then (1 - a) ^ 3 / 2 else 0

/-- The source uses a real threshold and restricts the conditional mean by `a < 1`. -/
abbrev meanArena : Arena where
  signature := thresholdSignature
  Law R := ∀ {a : ℝ}, a < 1 → R.readout () () a =
    if a < 0 then 47 / 90 else (19 * a ^ 2 + 37 * a + 34) / 45

private theorem survival_zero : survival 0 = 1 / 2 := by
  unfold survival
  rw [concurrenceTail_volume_normalized]
  norm_num

private theorem survival_one : survival 1 = 0 := by
  unfold survival
  rw [concurrenceTail_volume_normalized]
  norm_num

private theorem tailVolume_pos {a : ℝ} (ha : a < 1) :
    0 < volume.real (concurrenceTail a) := by
  have h := concurrenceTail_volume_normalized a
  rw [volume_tetrahedron_real] at h
  by_cases hn : a < 0
  · rw [ite_eq_left hn] at h
    linarith
  · rw [ite_eq_right hn, ite_eq_left ha] at h
    have hpos : 0 < (1 - a) ^ 3 / 2 := by positivity
    linarith

private theorem definedMeanWitnesses :
    ∃ a b : ℝ, a < 1 ∧ b < 1 ∧ 0 < volume.real (concurrenceTail a) ∧
      0 < volume.real (concurrenceTail b) ∧ meanQuotient a ≠ meanQuotient b := by
  have hzero : (0 : ℝ) < 1 := by norm_num
  have hhalf : (1 / 2 : ℝ) < 1 := by norm_num
  refine ⟨0, 1 / 2, hzero, hhalf, tailVolume_pos hzero, tailVolume_pos hhalf, ?_⟩
  unfold meanQuotient
  rw [concurrenceTail_score_second_moment hzero, concurrenceTail_score_second_moment hhalf]
  norm_num

private theorem zero_fails_survival : ¬ survivalArena.Law zeroReadout := by
  intro h
  have hzero := h 0
  change (0 : ℝ) = (if (0 : ℝ) < 0 then 1 else
    if (0 : ℝ) < 1 then (1 - (0 : ℝ)) ^ 3 / 2 else 0) at hzero
  norm_num at hzero

private theorem zero_fails_mean : ¬ meanArena.Law zeroReadout := by
  intro h
  have hzero := h (a := 0) (by norm_num)
  change (0 : ℝ) = (if (0 : ℝ) < 0 then 47 / 90 else
    (19 * (0 : ℝ) ^ 2 + 37 * 0 + 34) / 45) at hzero
  norm_num at hzero

def survivalSource : Registration survivalArena (type_of% @concurrenceTail_volume_normalized) where
  actual := actualSurvival
  bridge := Iff.rfl
  variation := ⟨concurrenceTail_volume_normalized, zeroReadout, zero_fails_survival⟩
  sensitivity := sensitivity survivalArena.Law actualSurvival zeroReadout zero_fails_survival
  dependence := by
    intro i
    refine ⟨(), 0, 1, ?_⟩
    change survival 0 ≠ survival 1
    rw [survival_zero, survival_one]
    norm_num

def meanSource : Registration meanArena (type_of% @concurrenceTail_score_second_moment) where
  actual := actualMean
  bridge := Iff.rfl
  variation := ⟨concurrenceTail_score_second_moment, zeroReadout, zero_fails_mean⟩
  sensitivity := sensitivity meanArena.Law actualMean zeroReadout zero_fails_mean
  dependence := by
    intro i
    obtain ⟨a, b, _, _, _, _, hne⟩ := definedMeanWitnesses
    exact ⟨(), a, b, hne⟩

def survivalAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@concurrenceTail_volume_normalized) (Realization thresholdSignature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.Entanglement.BellDiagonalCHSH.ConcurrenceTail.survivalUnit
  realizationName := `Reg.D5.S3.Quantum.Entanglement.BellDiagonalCHSH.ConcurrenceTail.survivalSource
  realizationSource := none
  generated := false
  arena := .source ⟨survivalArena⟩
  objectArena := .source ⟨survivalArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source survivalArena ⟨survivalSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize thresholdSignature (fun _ _ a => survival a) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Entanglement.BellDiagonalCHSH.ConcurrenceTail
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def meanAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@concurrenceTail_score_second_moment) (Realization thresholdSignature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.Entanglement.BellDiagonalCHSH.ConcurrenceTail.meanUnit
  realizationName := `Reg.D5.S3.Quantum.Entanglement.BellDiagonalCHSH.ConcurrenceTail.meanSource
  realizationSource := none
  generated := false
  arena := .source ⟨meanArena⟩
  objectArena := .source ⟨meanArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source meanArena ⟨meanSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize thresholdSignature (fun _ _ a => meanQuotient a) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Entanglement.BellDiagonalCHSH.ConcurrenceTail
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.Entanglement.BellDiagonalCHSH.ConcurrenceTail
