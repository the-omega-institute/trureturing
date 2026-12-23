import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.Measurement.Dephasing.FixedPinchingBoostDefect
import Reg.Support.SingleDependentReadout

/-! Binding the trace norm of a fixed pinching and boost commutation defect. -/

open _root_.D5.S3.Quantum.Measurement.Dephasing.FixedPinchingBoostDefect
open _root_.D5.S3.Quantum.Measurement.Dephasing.FlatBasisDephasingDiscrimination (dephase)
open _root_.D5.S3.Quantum.Foundation.FiniteTraceDistance (traceNorm traceNorm_of_posSemidef)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Matrix
open scoped Matrix ComplexOrder

noncomputable section

namespace Reg.D5.S3.Quantum.Measurement.Dephasing.FixedPinchingBoostDefect

private abbrev Op (d : ℕ) := Matrix (Fin d) (Fin d) ℂ
private abbrev Params := Σ d : ℕ, Σ _a : ℝ, Σ _b : ℝ, Σ _η : ℝ, Op d

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Params (fun p => Op p.1) (fun _ => ℝ)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {d : ℕ} (a b η : ℝ), b < a → 0 ≤ b → 0 ≤ η → η ≤ 1 →
    ∀ (X ρ : Op d), Xᴴ = X → X * X = 1 → (∀ i, X i i = 0) →
    ρ.PosSemidef → (trace ρ).re = 1 →
    η * (2 * a * b / (a ^ 2 + b ^ 2)) ≤ R.readout () ⟨d, a, b, η, X⟩ ρ

private def actual : Realization signature :=
  realize signature (fun _ p ρ =>
    traceNorm (filtered p.2.1 p.2.2.1 p.2.2.2.2 (dephase p.2.2.2.1 ρ) -
      dephase p.2.2.2.1 (filtered p.2.1 p.2.2.1 p.2.2.2.2 ρ)))
    (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private def swap : Op 2 := !![0, 1; 1, 0]

private def mixed : Op 2 := (1 / 2 : ℝ) • (1 : Op 2)

private theorem control (R : Realization signature) (h : arena.Law R) :
    (2 / 5 : ℝ) ≤ R.readout () ⟨2, 2, 1, 1 / 2, swap⟩ mixed := by
  have hs : swapᴴ = swap := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [swap]
  have hs' : swap * swap = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [swap, Matrix.mul_apply, Fin.sum_univ_two]
  have hd (i : Fin 2) : swap i i = 0 := by
    fin_cases i <;> rfl
  have hp : mixed.PosSemidef := PosSemidef.one.smul (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have ht : (trace mixed).re = 1 := by
    norm_num [mixed, trace_smul, trace_one, Complex.real_smul]
  have hb := h 2 1 (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    swap mixed hs hs' hd hp ht
  norm_num at hb ⊢
  exact hb

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hb := control rejected h
  change (2 / 5 : ℝ) ≤ 0 at hb
  norm_num at hb

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨2, 2, 1, 1 / 2, swap⟩, mixed, 0, ?_⟩
  have hb := control actual boost_pinching_trace_norm_lower
  have hz : actual.readout () ⟨2, 2, 1, 1 / 2, swap⟩ (0 : Op 2) = 0 := by
    have hn : traceNorm (0 : Op 2) = 0 := by
      have h := congrArg Complex.re (traceNorm_of_posSemidef (PosSemidef.zero (n := Fin 2)))
      change traceNorm (0 : Op 2) = (trace (0 : Op 2)).re at h
      simpa using h
    simp [actual, realize, filtered, dephase, hn]
  rw [hz]
  exact ne_of_gt (lt_of_lt_of_le (by norm_num) hb)

def family : Registration arena (type_of% @boost_pinching_trace_norm_lower) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨boost_pinching_trace_norm_lower, rejected, rejected_law⟩
  sensitivity :=
    _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@boost_pinching_trace_norm_lower) (Realization signature) Unit Unit where
  unitName := .str
    (.str `D5.S3.Quantum.Measurement.Dephasing.FixedPinchingBoostDefect
      "boost_pinching_trace_norm_lower") "audit"
  realizationName := `Reg.D5.S3.Quantum.Measurement.Dephasing.FixedPinchingBoostDefect.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p ρ =>
    traceNorm (filtered p.2.1 p.2.2.1 p.2.2.2.2 (dephase p.2.2.2.1 ρ) -
      dephase p.2.2.2.1 (filtered p.2.1 p.2.2.1 p.2.2.2.2 ρ)))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Measurement.Dephasing.FixedPinchingBoostDefect
    definition := none
    coordinates := #[0, 1, 2, 3, 8]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

namespace Sharpness

private abbrev Params := Σ _a : ℝ, ℝ

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Params (fun _ => ℝ) (fun _ => ℝ)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (a b η : ℝ), b < a → 0 ≤ b → 0 ≤ η →
    R.readout () ⟨a, b⟩ η = η * (2 * a * b / (a ^ 2 + b ^ 2))

private def actual : Realization signature :=
  realize signature (fun _ p η =>
    traceNorm (filtered p.1 p.2 flip8 (dephase η density8) -
      dephase η (filtered p.1 p.2 flip8 density8)))
    (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hbad := h 2 1 (1 / 2) (by norm_num) (by norm_num) (by norm_num)
  change (0 : ℝ) = (1 / 2) * (2 * 2 * 1 / (2 ^ 2 + 1 ^ 2)) at hbad
  norm_num at hbad

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨2, 1⟩, 0, 1, ?_⟩
  change traceNorm (filtered 2 1 flip8 (dephase 0 density8) -
      dephase 0 (filtered 2 1 flip8 density8)) ≠
    traceNorm (filtered 2 1 flip8 (dephase 1 density8) -
      dephase 1 (filtered 2 1 flip8 density8))
  rw [boost_pinching_trace_norm_attained _ _ _ (by norm_num) (by norm_num) (by norm_num),
    boost_pinching_trace_norm_attained _ _ _ (by norm_num) (by norm_num) (by norm_num)]
  norm_num

def family : Registration arena (type_of% @boost_pinching_trace_norm_attained) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨boost_pinching_trace_norm_attained, rejected, rejected_law⟩
  sensitivity :=
    _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@boost_pinching_trace_norm_attained) (Realization signature) Unit Unit where
  unitName := .str
    (.str `D5.S3.Quantum.Measurement.Dephasing.FixedPinchingBoostDefect
      "boost_pinching_trace_norm_attained") "audit"
  realizationName :=
    `Reg.D5.S3.Quantum.Measurement.Dephasing.FixedPinchingBoostDefect.Sharpness.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p η =>
    traceNorm (filtered p.1 p.2 flip8 (dephase η density8) -
      dephase η (filtered p.1 p.2 flip8 density8)))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Measurement.Dephasing.FixedPinchingBoostDefect
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Sharpness

end Reg.D5.S3.Quantum.Measurement.Dephasing.FixedPinchingBoostDefect
