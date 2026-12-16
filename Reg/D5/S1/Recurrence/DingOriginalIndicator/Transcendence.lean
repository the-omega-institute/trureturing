import D5.S1.Recurrence.DingOriginalIndicator.Transcendence
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! The observation sends a natural-valued coefficient sequence to its rational formal series. -/

namespace Reg.D5.S1.Recurrence.DingOriginalIndicator.Transcendence

open _root_.D5.S1.Recurrence.DingOriginalIndicator
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open scoped LaurentSeries RatFunc

noncomputable section

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ → ℕ)
    (fun _ => PowerSeries ℚ)

def actual : Realization signature :=
  realize signature (fun _ _ f => indicatorSeries f) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (m : ℕ) (_hm : 2 ≤ m) (f : ℕ → ℕ) (_hf : OriginalRecurrence m f),
    Transcendental (RatFunc ℚ) (R.readout () () f : LaurentSeries ℚ) ∧
      ∀ P : Polynomial (Polynomial ℚ), P ≠ 0 → Polynomial.aeval (R.readout () () f) P ≠ 0

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  let f := sourceSolution 2
  have hn := (h 2 le_rfl f.val f.property).2 Polynomial.X Polynomial.X_ne_zero
  exact hn (by change Polynomial.aeval (0 : PowerSeries ℚ) Polynomial.X = 0; simp)

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), fun _ => 0, fun _ => 1, ?_⟩
  change indicatorSeries (fun _ => 0) ≠ indicatorSeries (fun _ => 1)
  intro h
  have hc := congrArg (PowerSeries.coeff (R := ℚ) 0) h
  simpa [indicatorSeries] using hc

def family : Registration arena (type_of% (@ding_q5_original_indicator)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨ding_q5_original_indicator, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejected_law
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@ding_q5_original_indicator) (Realization signature) Type Unit where
  unitName := `D5.S1.Recurrence.DingOriginalIndicator.ding_q5_original_indicator.__information_unit
  realizationName := `Reg.D5.S1.Recurrence.DingOriginalIndicator.Transcendence.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ f => indicatorSeries f) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := some (ℕ → ℕ)
  sourceSelection := some {
    owner := `D5.S1.Recurrence.DingOriginalIndicator.Transcendence
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }, {
      path := #["body", "body", "body", "body", "arg", "body", "body", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S1.Recurrence.DingOriginalIndicator.Transcendence
