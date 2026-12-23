import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Analytic.Polynomial.DencilLeftMiddleBound
import Reg.Support.SingleDependentReadout

open _root_.D5.S3.Analytic.Polynomial.DencilEndpointMinimum
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Polynomial

noncomputable section

namespace Reg.D5.S3.Analytic.Polynomial.DencilLeftMiddleBound

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Σ _ : ℝ, ℕ) (fun _ => ℝ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ p x => (Q (1 + p.1) (p.2 + 2)).eval x) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ p _ => (Q (1 + p.1) (p.2 + 2)).eval (-1) - 1) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ {t x : ℝ}, 0 < t → t < 1 → ∀ {k : ℕ}, 129 ≤ k → Odd k → -1 ≤ x → x ≤ 3 / 4 →
    (Q (1 + t) (k + 2)).eval (-1) ≤ (Q (1 + t) (k + 2)).eval x ∧
      (-1 < x → (Q (1 + t) (k + 2)).eval (-1) < R.readout () ⟨t, k⟩ x)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hbad := (h (t := 1 / 2) (x := 0) (by norm_num) (by norm_num)
    (k := 129) le_rfl (by decide) (by norm_num) (by norm_num)).2 (by norm_num)
  change (Q (1 + 1 / 2) (129 + 2)).eval (-1) <
    (Q (1 + 1 / 2) (129 + 2)).eval (-1) - 1 at hbad
  linarith

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨1 / 2, 129⟩, -1, 0, ?_⟩
  exact ((endpoint_minimum_left_middle_of_large_odd_degree (t := 1 / 2) (x := 0)
    (by norm_num) (by norm_num) (k := 129) le_rfl (by decide)
    (by norm_num) (by norm_num)).2 (by norm_num)).ne

def family : Registration arena (type_of% (@endpoint_minimum_left_middle_of_large_odd_degree)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@endpoint_minimum_left_middle_of_large_odd_degree, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@endpoint_minimum_left_middle_of_large_odd_degree) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Analytic.Polynomial.DencilLeftMiddleBound.unit
  realizationName := `Reg.D5.S3.Analytic.Polynomial.DencilLeftMiddleBound.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p x => (Q (1 + p.1) (p.2 + 2)).eval x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Polynomial.DencilLeftMiddleBound
    definition := none
    coordinates := #[0, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

namespace Threshold117

def arena : Arena where
  signature := signature
  Law R := ∀ {t x : ℝ}, 0 < t → t < 1 → ∀ {k : ℕ}, 115 ≤ k → Odd k → -1 ≤ x → x ≤ 3 / 4 →
    (Q (1 + t) (k + 2)).eval (-1) ≤ (Q (1 + t) (k + 2)).eval x ∧
      (-1 < x → (Q (1 + t) (k + 2)).eval (-1) < R.readout () ⟨t, k⟩ x) ∧
      normalizer (1 + t) (k + 2) ^ 2 * t * (1 - t) * (x + 1) * (10033 / 13455000) ≤
        (Q (1 + t) (k + 2)).eval x - (Q (1 + t) (k + 2)).eval (-1)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hbad := (h (t := 1 / 2) (x := 0) (by norm_num) (by norm_num)
    (k := 115) le_rfl (by decide) (by norm_num) (by norm_num)).2.1 (by norm_num)
  change (Q (1 + 1 / 2) (115 + 2)).eval (-1) <
    (Q (1 + 1 / 2) (115 + 2)).eval (-1) - 1 at hbad
  linarith

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨1 / 2, 115⟩, -1, 0, ?_⟩
  exact ((endpoint_minimum_left_middle_of_odd_degree_ge_117 (t := 1 / 2) (x := 0)
    (by norm_num) (by norm_num) (k := 115) le_rfl (by decide)
    (by norm_num) (by norm_num)).2.1 (by norm_num)).ne

def family : Registration arena (type_of% (@endpoint_minimum_left_middle_of_odd_degree_ge_117)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@endpoint_minimum_left_middle_of_odd_degree_ge_117, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@endpoint_minimum_left_middle_of_odd_degree_ge_117) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Analytic.Polynomial.DencilLeftMiddleBound.Threshold117.unit
  realizationName := `Reg.D5.S3.Analytic.Polynomial.DencilLeftMiddleBound.Threshold117.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p x => (Q (1 + p.1) (p.2 + 2)).eval x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Polynomial.DencilLeftMiddleBound
    definition := none
    coordinates := #[0, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "fn", "arg", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Threshold117

end Reg.D5.S3.Analytic.Polynomial.DencilLeftMiddleBound
