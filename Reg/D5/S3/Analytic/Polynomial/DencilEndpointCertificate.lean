import LeanInformationAuditInterface.Contract.Registration
import Reg.D5.S3.Analytic.Polynomial.DencilEndpointFinite23
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Reg.Support.SingleDependentReadout

/-! Source-bound registration for an endpoint certificate theorem. -/

namespace Reg.D5.S3.Analytic.Polynomial.DencilEndpointCertificate

open _root_.D5.S3.Analytic.Polynomial.DencilEndpointMinimum
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit _root_.Polynomial

noncomputable section

open _root_.Reg.D5.S3.Analytic.Polynomial.DencilEndpointFinite23
  (signature actual rejected dependence)

def arena : Arena where
  signature := signature
  Law R := ∀ {n scale : ℕ}, 3 ≤ n → 0 < scale → (∀ k ≤ n - 3, (n - 3).choose k ∣ scale) →
    (∀ i < 2 * n - 1, IntegerBernsteinCertificate (n - 3)
      (fun j ↦ integerBernstein (n - 3) scale j (endpointMarginRow n i))) →
    ∀ {α x : ℝ}, 1 < α → α ≤ 2 → -1 ≤ x → x ≤ 1 → (Q α n).eval (-1) ≤ R.readout () ⟨n, α⟩ x

set_option maxHeartbeats 2000000 in
private theorem cubic_rows (i : ℕ) (hi : i < 2 * 3 - 1) :
    IntegerBernsteinCertificate (3 - 3)
      (fun j ↦ integerBernstein (3 - 3) 1 j (endpointMarginRow 3 i)) := by
  apply IntegerBernsteinCertificate.row
  intro j hj
  have hj0 : j = 0 := by omega
  subst j
  have hi5 : i < 5 := hi
  interval_cases i <;>
    norm_num [integerBernstein, endpointMarginRow, endpointPowerRow, endpointWeights,
      clearedLag, clearedNormalized, coefficientScale, normalizedNumerator, commonDenominator,
      factors, linearFactor, Finset.sum_range_succ, Finset.prod_range_succ,
      chebyshevSecantNumerator, Polynomial.Chebyshev.U_one, pow_two, coeff_mul, coeff_divX, coeff_X,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, coeff_C, coeff_one, coeff_ofNat_zero, coeff_ofNat_succ] <;>
    (simp only [Polynomial.coeff_one]; norm_num)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hbad := h (n := 3) (scale := 1) le_rfl (by decide) (by decide +kernel) cubic_rows
    (α := 2) (x := 1) (by norm_num) le_rfl (by norm_num) le_rfl
  change (Q 2 3).eval (-1) ≤ (Q 2 3).eval (-1) - 1 at hbad
  linarith

def family : Registration arena (type_of% @endpoint_minimum_of_integer_rows) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@endpoint_minimum_of_integer_rows, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@endpoint_minimum_of_integer_rows) (Realization signature) (type_of% ℝ) Unit where
  unitName := `Reg.D5.S3.Analytic.Polynomial.DencilEndpointCertificate.unit
  realizationName := `Reg.D5.S3.Analytic.Polynomial.DencilEndpointCertificate.family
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
    owner := `D5.S3.Analytic.Polynomial.DencilEndpointCertificate
    definition := none
    coordinates := #[0, 6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Analytic.Polynomial.DencilEndpointCertificate
