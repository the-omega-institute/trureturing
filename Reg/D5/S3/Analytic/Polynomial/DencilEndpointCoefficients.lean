import LeanInformationAuditInterface.Contract.Registration
import Reg.D5.S3.Analytic.Polynomial.DencilEndpointFinite23
import Mathlib.Tactic.Linarith
import Reg.Support.SingleDependentReadout

/-! Source-bound registration for an endpoint certificate theorem. -/

namespace Reg.D5.S3.Analytic.Polynomial.DencilEndpointCoefficients

open _root_.D5.S3.Analytic.Polynomial.DencilEndpointMinimum
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit _root_.Polynomial

noncomputable section

open _root_.Reg.D5.S3.Analytic.Polynomial.DencilEndpointFinite23
  (signature actual rejected dependence)

def arena : Arena where
  signature := signature
  Law R := ∀ {n fuel : ℕ}, 3 ≤ n → checkEndpointMinimum n fuel = true →
    ∀ {α x : ℝ}, 1 < α → α ≤ 2 → -1 ≤ x → x ≤ 1 → (Q α n).eval (-1) ≤ R.readout () ⟨n, α⟩ x

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hbad := h (n := 5) (fuel := 8) (by decide) (by decide +kernel)
    (α := 2) (x := 1) (by norm_num) le_rfl (by norm_num) le_rfl
  change (Q 2 5).eval (-1) ≤ (Q 2 5).eval (-1) - 1 at hbad
  linarith

def family : Registration arena (type_of% @endpoint_minimum_of_check) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@endpoint_minimum_of_check, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@endpoint_minimum_of_check) (Realization signature) (type_of% ℝ) Unit where
  unitName := `Reg.D5.S3.Analytic.Polynomial.DencilEndpointCoefficients.unit
  realizationName := `Reg.D5.S3.Analytic.Polynomial.DencilEndpointCoefficients.family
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
  escapeFrom := some ℝ
  sourceSelection := some {
    owner := `D5.S3.Analytic.Polynomial.DencilEndpointCoefficients
    definition := none
    coordinates := #[0, 4]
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

end Reg.D5.S3.Analytic.Polynomial.DencilEndpointCoefficients
