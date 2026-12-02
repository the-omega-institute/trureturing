import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Weil.Separator.InertTriangleTailObstruction

/-! The observed family is the native autocorrelation weight of the same smooth source. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Reg.D5.S3.Weil.Separator.InertTriangleTailObstruction

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Weil.TestFunctions
open _root_.D5.S3.Weil.Separator.InertTriangleTailObstruction

abbrev signature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => WeilTestFunction) (fun _ => ℕ → ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ f => nativePrimeWeight f) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (p q N : ℕ) (_hp : p.Prime) (_hq : 2 ≤ q) (_hqp : q < p) (_hNq : N < q),
    ∃ (f : WeilTestFunction) (m : ℝ), 0 < m ∧
      (∀ x : ℝ, (f x).im = 0 ∧ 0 ≤ (f x).re) ∧
      (∀ n : ℕ, 2 ≤ n → R.readout () () f n = if n = p ^ 2 then m / p else 0) ∧
      squareRepair f q = 0 ∧ squareRepair f p = m / p ∧
      ∀ (k : ℕ) (a z : Fin k → ℝ), (∀ i, 0 ≤ a i) → (∀ i, 0 < z i) →
        ∀ correction : ℕ → ℝ, (∀ n, N < n → correction n = 0) →
          m / ((p : ℝ) + q) <
            max |triangleMixture a z q + correction q - squareRepair f q|
                |triangleMixture a z p + correction p - squareRepair f p|

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨f, m, _hm, _hf, hw, _⟩ :=
    h 3 2 0 (by decide) (by norm_num) (by norm_num) (by norm_num)
  have he := hw 10 (by norm_num)
  norm_num [rejected, realize] at he

private def zeroSource : WeilTestFunction where
  toFun _ := 0
  contDiff' := contDiff_const
  hasCompactSupport' := HasCompactSupport.zero
  even' _ := rfl

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  obtain ⟨f, m, hm, _hf, hw, _⟩ := native_square_repair_triangle_tail_obstruction
    3 2 0 (by decide) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨(), zeroSource, f, ?_⟩
  intro he
  have he' := congrFun he 9
  have hz : nativePrimeWeight zeroSource 9 = 0 := by
    unfold nativePrimeWeight
    rw [convolutionSquare_apply]
    change (∫ _ : ℝ, (0 : ℂ) * starRingEnd ℂ 0).re / Real.sqrt 9 = 0
    simp
  have hv := hw 9 (by norm_num)
  norm_num [actual, realize, hz] at he' hv
  linarith

def family : Registration arena (type_of% @native_square_repair_triangle_tail_obstruction) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨native_square_repair_triangle_tail_obstruction, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@native_square_repair_triangle_tail_obstruction) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Weil.Separator.InertTriangleTailObstruction.native_square_repair_triangle_tail_obstruction.__information_unit
  realizationName := `Reg.D5.S3.Weil.Separator.InertTriangleTailObstruction.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ f => nativePrimeWeight f) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Weil.Separator.InertTriangleTailObstruction
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "body", "arg", "arg", "fn", "arg", "body", "body", "fn", "arg", "fn"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms family
#print axioms audit

end Reg.D5.S3.Weil.Separator.InertTriangleTailObstruction
end


namespace Reg.D5.S3.Weil.Separator.InertTriangleTailObstruction.RepairSamples

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Weil.TestFunctions
open _root_.D5.S3.Weil.Separator.InertTriangleTailObstruction

noncomputable section
abbrev signature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => WeilTestFunction) (fun _ => ℕ → ℝ)
def actual : Realization signature :=
  realize signature (fun _ _ f => squareRepair f) (fun e => nomatch e)
def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => 1) (fun e => nomatch e)
abbrev arena : Arena where
  signature := signature
  Law R := ∀ (p : ℕ) (hp : p.Prime) (f : WeilTestFunction) (B : ℝ),
    (∀ n : ℕ, 2 ≤ n → nativePrimeWeight f n = if n = p ^ 2 then B else 0) →
    ∀ (n : ℕ), 2 ≤ n →
      R.readout () () f n = (if n = p ^ 2 then B else 0) + (if n = p then B else 0)

private def zeroSource : WeilTestFunction where
  toFun _ := 0
  contDiff' := contDiff_const
  hasCompactSupport' := HasCompactSupport.zero
  even' _ := rfl
private theorem zero_weight (n : ℕ) : nativePrimeWeight zeroSource n = 0 := by
  unfold nativePrimeWeight
  rw [convolutionSquare_apply]
  change (∫ _ : ℝ, (0 : ℂ) * starRingEnd ℂ 0).re / Real.sqrt n = 0
  simp
private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hz : ∀ n : ℕ, 2 ≤ n → nativePrimeWeight zeroSource n =
      if n = 3 ^ 2 then (0 : ℝ) else 0 := by
    intro n _
    simp [zero_weight]
  have he := h 3 (by decide) zeroSource 0 hz 2 (by norm_num)
  norm_num [rejected, realize] at he
private theorem dependence : ObservationalDependence signature actual := by
  intro _
  obtain ⟨f, m, hm, _hf, hw, _⟩ := native_square_repair_triangle_tail_obstruction
    3 2 0 (by decide) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨(), zeroSource, f, ?_⟩
  intro he
  have he' := congrFun he 9
  have hz : squareRepair zeroSource 9 = 0 := by
    unfold squareRepair
    exact tsum_eq_zero (fun j => zero_weight _)
  have hv := repair_samples 3 (by decide) f (m / 3) hw 9 (by norm_num)
  norm_num [actual, realize, hz] at he' hv
  linarith

def family : Registration arena (type_of% @repair_samples) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨repair_samples, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@repair_samples) (Realization signature) Unit Unit where
  unitName := `D5.S3.Weil.Separator.InertTriangleTailObstruction.repair_samples.__information_unit
  realizationName := `Reg.D5.S3.Weil.Separator.InertTriangleTailObstruction.RepairSamples.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ f => squareRepair f) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Weil.Separator.InertTriangleTailObstruction
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg", "fn"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
#print axioms family
#print axioms audit
end
end Reg.D5.S3.Weil.Separator.InertTriangleTailObstruction.RepairSamples
