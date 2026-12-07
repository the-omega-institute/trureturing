import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Analytic.Polynomial.DencilEndpointFinite67To75
import Mathlib.Tactic.Linarith
import Reg.Support.SingleDependentReadout

/-! Source-bound registration for the 67--75 endpoint certificate theorem. -/

namespace Reg.D5.S3.Analytic.Polynomial.DencilEndpointFinite67To75

open _root_.D5.S3.Analytic.Polynomial.DencilEndpointMinimum
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit _root_.Polynomial

noncomputable section

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Σ _ : ℕ, ℝ) (fun _ => ℝ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ p x => (Q p.2 p.1).eval x) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ p _ => (Q p.2 p.1).eval (-1) - 1) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ (n : ℕ) (α x : ℝ), Odd n → 67 ≤ n → n ≤ 75 →
    1 < α → α ≤ 2 → -1 ≤ x → x ≤ 1 → (Q α n).eval (-1) ≤ R.readout () ⟨n, α⟩ x

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hbad := h (n := 67) (α := 2) (x := 1)
    (by decide) (by decide) (by decide) (by norm_num) le_rfl (by norm_num) le_rfl
  change (Q 2 67).eval (-1) ≤ (Q 2 67).eval (-1) - 1 at hbad
  linarith

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨67, (3 / 2 : ℝ)⟩, -1, 1, ?_⟩
  intro he
  change (Q (3 / 2) 67).eval (-1) = (Q (3 / 2) 67).eval 1 at he
  norm_num [Q, beta, coeff, Finset.sum_range_succ, Polynomial.Chebyshev.U,
    Polynomial.Chebyshev.U_eval_one, Polynomial.Chebyshev.U_eval_neg_one] at he

def family : Registration arena (type_of% @odd_endpoint_minimum_67_to_75) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@odd_endpoint_minimum_67_to_75, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@odd_endpoint_minimum_67_to_75) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Analytic.Polynomial.DencilEndpointFinite67To75.unit
  realizationName := `Reg.D5.S3.Analytic.Polynomial.DencilEndpointFinite67To75.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p x => (Q p.2 p.1).eval x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Polynomial.DencilEndpointFinite67To75
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Analytic.Polynomial.DencilEndpointFinite67To75
