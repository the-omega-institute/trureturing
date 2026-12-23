import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Analytic.Polynomial.DencilThreshold77
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic.NormNum

namespace Reg.D5.S3.Analytic.Polynomial.DencilThreshold77

open _root_.D5.S3.Analytic.Polynomial.DencilEndpointMinimum
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Polynomial

noncomputable section

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Σ _ : ℝ, ℕ) (fun _ => ℝ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ p x => (Q p.1 p.2).eval x) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ p _ => (Q p.1 p.2).eval (-1)) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ {α x : ℝ} {n : ℕ}, Odd n → 77 ≤ n → 1 < α → α ≤ 2 → -1 ≤ x → x ≤ 1 →
    let gap := R.readout () ⟨α, n⟩ x - (Q α n).eval (-1)
    0 ≤ gap ∧ (gap = 0 ↔ α = 2 ∨ x = -1) ∧
      normalizer α n ^ 2 * (α - 1) * (2 - α) * (x + 1) * (1 / 10000) ≤ gap

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hbad := (h (α := 3 / 2) (x := 1) (n := 77)
    (by decide) le_rfl (by norm_num) (by norm_num) (by norm_num) le_rfl).2.1
  have hzero : rejected.readout () ⟨3 / 2, 77⟩ 1 - (Q (3 / 2) 77).eval (-1) = 0 :=
    sub_self _
  have hcases := hbad.mp hzero
  norm_num at hcases

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨3 / 2, 77⟩, -1, 0, ?_⟩
  have h := (endpoint_minimum_of_odd_degree_ge_77 (α := 3 / 2) (x := 0) (n := 77)
    (by decide) le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.1
  intro heq
  have hzero : (Q (3 / 2) 77).eval 0 - (Q (3 / 2) 77).eval (-1) = 0 :=
    sub_eq_zero.mpr heq.symm
  have hcases := h.mp hzero
  norm_num at hcases

def family : Registration arena (type_of% @endpoint_minimum_of_odd_degree_ge_77) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@endpoint_minimum_of_odd_degree_ge_77, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@endpoint_minimum_of_odd_degree_ge_77) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Analytic.Polynomial.DencilThreshold77.unit
  realizationName := `Reg.D5.S3.Analytic.Polynomial.DencilThreshold77.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p x => (Q p.1 p.2).eval x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Polynomial.DencilThreshold77
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "value", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

namespace From67

def arena : Arena where
  signature := signature
  Law R := ∀ {α x : ℝ} {n : ℕ}, Odd n → 67 ≤ n → 1 < α → α ≤ 2 → -1 ≤ x → x ≤ 1 →
    let gap := R.readout () ⟨α, n⟩ x - (Q α n).eval (-1)
    0 ≤ gap ∧ (gap = 0 ↔ α = 2 ∨ x = -1) ∧
      normalizer α n ^ 2 * (α - 1) * (2 - α) * (x + 1) * (1 / 10000) ≤ gap

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hbad := (h (α := 3 / 2) (x := 1) (n := 67)
    (by decide) le_rfl (by norm_num) (by norm_num) (by norm_num) le_rfl).2.1
  have hzero : rejected.readout () ⟨3 / 2, 67⟩ 1 - (Q (3 / 2) 67).eval (-1) = 0 :=
    sub_self _
  have hcases := hbad.mp hzero
  norm_num at hcases

def family : Registration arena (type_of% @endpoint_minimum_of_odd_degree_ge_67) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@endpoint_minimum_of_odd_degree_ge_67, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@endpoint_minimum_of_odd_degree_ge_67) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Analytic.Polynomial.DencilThreshold77.From67.unit
  realizationName := `Reg.D5.S3.Analytic.Polynomial.DencilThreshold77.From67.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p x => (Q p.1 p.2).eval x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Polynomial.DencilThreshold77
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "value", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end From67

namespace From61

def arena : Arena where
  signature := signature
  Law R := ∀ {α x : ℝ} {n : ℕ}, Odd n → 61 ≤ n → 1 < α → α ≤ 2 → -1 ≤ x → x ≤ 1 →
    let gap := R.readout () ⟨α, n⟩ x - (Q α n).eval (-1)
    0 ≤ gap ∧ (gap = 0 ↔ α = 2 ∨ x = -1) ∧
      normalizer α n ^ 2 * (α - 1) * (2 - α) * (x + 1) * (1 / 10000) ≤ gap

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hbad := (h (α := 3 / 2) (x := 1) (n := 61)
    (by decide) le_rfl (by norm_num) (by norm_num) (by norm_num) le_rfl).2.1
  have hzero : rejected.readout () ⟨3 / 2, 61⟩ 1 - (Q (3 / 2) 61).eval (-1) = 0 :=
    sub_self _
  have hcases := hbad.mp hzero
  norm_num at hcases

def family : Registration arena (type_of% @endpoint_minimum_of_odd_degree_ge_61) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@endpoint_minimum_of_odd_degree_ge_61, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@endpoint_minimum_of_odd_degree_ge_61) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Analytic.Polynomial.DencilThreshold77.From61.unit
  realizationName := `Reg.D5.S3.Analytic.Polynomial.DencilThreshold77.From61.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p x => (Q p.1 p.2).eval x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Polynomial.DencilThreshold77
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "value", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end From61

end

end Reg.D5.S3.Analytic.Polynomial.DencilThreshold77
