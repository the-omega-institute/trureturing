import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.Information.GramGeometry.WeightedCycleGram
import Reg.Support.SingleDependentReadout

noncomputable section

namespace Reg.D5.S3.Quantum.Information.GramGeometry.WeightedCycleGram

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Information.GramGeometry.WeightedCycleGram
open LeanInformationAudit
open scoped ComplexOrder MatrixOrder

private abbrev Parameters := Σ m : ℕ, Σ _ : (Fin (m + 1) → ℝ), Σ _ : ℝ, Σ _ : ℝ, ℝ

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Parameters (fun _ => ℂ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ p z => phaseTerm p.1 p.2.2.2.2 (coupling p.2.1 p.2.2.1 p.2.2.2.1) z)
    (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law readout := ∀ {m : ℕ} {b : Fin (m + 1) → ℝ} {a c d : ℝ} {z : ℂ},
    (∀ i, 0 < b i) → 0 < a → ‖z‖ = 1 →
    ((cycleGram b a c d z).PosSemidef ↔ (_root_.D5.S3.Quantum.Information.GramGeometry.WeightedCycleGram.interior b).PosDef ∧
      0 ≤ leftGap b a ∧ 0 ≤ rightGap b c ∧
      readout.readout () ⟨m, b, a, c, d⟩ z ≤ leftGap b a * rightGap b c)

private def rejected : Realization signature :=
  realize signature (fun _ p _ => leftGap p.2.1 p.2.2.1 * rightGap p.2.1 p.2.2.2.1 + 1)
    (fun e => nomatch e)

private def a₅ : ℝ := √((23 : ℝ) / 27)
private def c₅ : ℝ := √((23 : ℝ) / 32)
private def d₅ : ℝ := √((1 : ℝ) / 24)

private theorem fivePSD : (cycleGram fiveWeights a₅ c₅ d₅ 1).PosSemidef :=
  realization_iff.mp ((unequal_five_state 1 (by simp) 3).2.mpr ⟨rfl, le_rfl⟩) |>.1

private theorem five_not_PSD : ¬ (cycleGram fiveWeights a₅ c₅ d₅ (-1)).PosSemidef := by
  intro h
  have he := (unequal_five_state (-1) (by simp) _).2.mp (realization_iff.mpr ⟨h, le_rfl⟩)
  norm_num at he

private theorem b_pos : ∀ i, 0 < fiveWeights i := by
  intro i
  fin_cases i <;> norm_num [fiveWeights]

private theorem a_pos : 0 < a₅ := by unfold a₅; positivity

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hbad := ((h (c := c₅) (d := d₅) (z := (1 : ℂ)) b_pos a_pos (by simp)).mp fivePSD).2.2.2
  change leftGap fiveWeights a₅ * rightGap fiveWeights c₅ + 1 ≤ _ at hbad
  linarith

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨⟨1, fiveWeights, a₅, c₅, d₅⟩, 1, -1, ?_⟩
  intro he
  change phaseTerm 1 d₅ (coupling fiveWeights a₅ c₅) 1 =
    phaseTerm 1 d₅ (coupling fiveWeights a₅ c₅) (-1) at he
  obtain ⟨hB, hs, ht, hq⟩ := (feasible_iff b_pos a_pos (by simp)).mp fivePSD
  have hPSD := (feasible_iff b_pos a_pos (z := -1) (by simp)).mpr ⟨hB, hs, ht, he ▸ hq⟩
  exact five_not_PSD hPSD

def feasibilityEvidence : Registration arena (type_of% @feasible_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@feasible_iff, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

/-- The exact phase contribution as a single state-dependent observation. -/
def feasibilityRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@feasible_iff) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.Information.GramGeometry.WeightedCycleGram.feasibilityUnit
  realizationName := `Reg.D5.S3.Quantum.Information.GramGeometry.WeightedCycleGram.feasibilityEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨feasibilityEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p z =>
    phaseTerm p.1 p.2.2.2.2 (coupling p.2.1 p.2.2.1 p.2.2.2.1) z) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Information.GramGeometry.WeightedCycleGram
    definition := none
    coordinates := #[0, 1, 2, 3, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "arg", "arg", "arg", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.Information.GramGeometry.WeightedCycleGram
