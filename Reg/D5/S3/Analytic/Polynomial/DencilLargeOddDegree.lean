import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Analytic.Polynomial.DencilLargeOddDegree
import D5.S3.Analytic.Polynomial.DencilSmoothCorrelation
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Analytic.Polynomial.DencilLargeOddDegree

open _root_.D5.S3.Analytic.Polynomial.DencilEndpointMinimum
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Polynomial

noncomputable section

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Σ _ : ℝ, ℕ) (fun _ => ℝ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ p x => (Q p.1 p.2).eval x) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ p _ => (Q p.1 p.2).eval (-1) - 1) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ {α x : ℝ} {n : ℕ}, Odd n → 155 ≤ n → 1 < α → α ≤ 2 → -1 ≤ x → x ≤ 1 →
    (Q α n).eval (-1) ≤ R.readout () ⟨α, n⟩ x

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hbad := h (α := 2) (x := 1) (n := 155)
    (by decide) le_rfl (by norm_num) le_rfl (by norm_num) le_rfl
  change (Q 2 155).eval (-1) ≤ (Q 2 155).eval (-1) - 1 at hbad
  linarith

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨1 + 1 / 2, 153 + 2⟩, -1, 0, ?_⟩
  have h := (endpoint_minimum_left_middle_of_large_odd_degree (t := 1 / 2) (x := 0)
    (by norm_num) (by norm_num) (k := 153) le_rfl (by decide)
    (by norm_num) (by norm_num)).2 (by norm_num)
  exact h.ne

def family : Registration arena (type_of% @endpoint_minimum_of_large_odd_degree) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@endpoint_minimum_of_large_odd_degree, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@endpoint_minimum_of_large_odd_degree) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Analytic.Polynomial.DencilLargeOddDegree.unit
  realizationName := `Reg.D5.S3.Analytic.Polynomial.DencilLargeOddDegree.family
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
    owner := `D5.S3.Analytic.Polynomial.DencilLargeOddDegree
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Analytic.Polynomial.DencilLargeOddDegree
