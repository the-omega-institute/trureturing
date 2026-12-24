import D5.S3.Analytic.Chebyshev.ShiftedBernsteinCoefficients
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Observations of the Chebyshev index, the number of factors, and the lower end of the interval
of coefficients. -/

namespace Reg.D5.S3.Analytic.Chebyshev.ShiftedBernsteinCoefficients

open _root_.D5.S3.Analytic.Chebyshev.ShiftedBernsteinCoefficients
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Polynomial Finset
open LeanInformationAudit

noncomputable section

private abbrev indexSignature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℕ) (fun _ => ℕ)

private def indexActual : Realization indexSignature :=
  realize indexSignature (fun _ _ n => n) (fun e => nomatch e)

private def indexOne : Realization indexSignature :=
  realize indexSignature (fun _ _ _ => 1) (fun e => nomatch e)

private theorem index_depends : ObservationalDependence indexSignature indexActual := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  change (0 : ℕ) ≠ 1
  exact zero_ne_one

private abbrev endSignature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℝ) (fun _ => ℝ)

private def endActual : Realization endSignature :=
  realize endSignature (fun _ _ α => α) (fun e => nomatch e)

private def endZero : Realization endSignature :=
  realize endSignature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem end_depends : ObservationalDependence endSignature endActual := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  change (0 : ℝ) ≠ 1
  exact zero_ne_one

private abbrev expansionArena : Arena where
  signature := indexSignature
  Law R := ∀ n : ℕ, (Chebyshev.T ℤ (R.readout () () n)).comp (2 * X - 1) =
    ∑ k ∈ range (n + 1),
      (-1) ^ (n - k) * ((2 * n).choose (2 * k) : ℤ[X]) * X ^ k * (1 - X) ^ (n - k)

private theorem expansion_rejected : ¬ expansionArena.Law indexOne := by
  intro law
  have h := congrArg (Polynomial.eval 0) (law 0)
  change ((Chebyshev.T ℤ (1 : ℕ)).comp (2 * X - 1)).eval 0 = _ at h
  norm_num at h

def expansionFamily : Registration expansionArena (type_of% @chebyshev_comp_two_mul_X_sub_one) where
  actual := indexActual
  bridge := Iff.rfl
  variation := ⟨@chebyshev_comp_two_mul_X_sub_one, indexOne, expansion_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ expansion_rejected
  dependence := index_depends

def expansionRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@chebyshev_comp_two_mul_X_sub_one) (Realization indexSignature) Unit Unit where
  unitName :=
    `D5.S3.Analytic.Chebyshev.ShiftedBernsteinCoefficients.chebyshev_comp_two_mul_X_sub_one.__information_unit
  realizationName := ``expansionFamily
  realizationSource := none
  generated := false
  arena := .source ⟨expansionArena⟩
  objectArena := .source ⟨expansionArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source expansionArena ⟨expansionFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize indexSignature (fun _ _ n => n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Chebyshev.ShiftedBernsteinCoefficients
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg", "fn", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev coefficientsArena : Arena where
  signature := indexSignature
  Law R := ∀ (n : ℕ) (a : Fin (n + 1) → ℝ),
    (Chebyshev.T ℝ (R.readout () () n)).comp (2 * X - 1) =
        ∑ k : Fin (n + 1), C (a k) * bernsteinPolynomial ℝ n k ↔
      ∀ k : Fin (n + 1),
        a k = (-1) ^ (n - k : ℕ) * ((2 * n).choose (2 * k) / n.choose k : ℝ)

private theorem coefficients_rejected : ¬ coefficientsArena.Law indexOne := by
  intro law
  have h := (law 0 fun _ => 1).2 (by simp)
  have h := congrArg (Polynomial.eval 0) h
  change ((Chebyshev.T ℝ (1 : ℕ)).comp (2 * X - 1)).eval 0 = _ at h
  norm_num [bernsteinPolynomial] at h

def coefficientsFamily :
    Registration coefficientsArena (type_of% @chebyshev_eq_sum_bernstein_iff) where
  actual := indexActual
  bridge := Iff.rfl
  variation := ⟨@chebyshev_eq_sum_bernstein_iff, indexOne, coefficients_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ coefficients_rejected
  dependence := index_depends

def coefficientsRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@chebyshev_eq_sum_bernstein_iff) (Realization indexSignature) Unit Unit where
  unitName :=
    `D5.S3.Analytic.Chebyshev.ShiftedBernsteinCoefficients.chebyshev_eq_sum_bernstein_iff.__information_unit
  realizationName := ``coefficientsFamily
  realizationSource := none
  generated := false
  arena := .source ⟨coefficientsArena⟩
  objectArena := .source ⟨coefficientsArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source coefficientsArena ⟨coefficientsFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize indexSignature (fun _ _ n => n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Chebyshev.ShiftedBernsteinCoefficients
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "fn", "arg", "fn", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev modulusArena : Arena where
  signature := indexSignature
  Law R := ∀ n : ℕ,
    (∀ k < n, ((2 * n).choose (2 * (k + 1)) / n.choose (k + 1) : ℚ) /
        ((2 * n).choose (2 * k) / n.choose k) =
          (2 * (R.readout () () n) - 2 * k - 1) / (2 * k + 1)) ∧
    ∀ k ≤ n, ((2 * n).choose (2 * k) / n.choose k : ℚ) ≤
        (2 * n).choose (2 * (n / 2)) / n.choose (n / 2) ∧
      (((2 * n).choose (2 * k) / n.choose k : ℚ) =
        (2 * n).choose (2 * (n / 2)) / n.choose (n / 2) ↔ k = n / 2 ∨ k = (n + 1) / 2)

private theorem modulus_rejected : ¬ modulusArena.Law indexOne := by
  intro law
  have h := (law 2).1 0 two_pos
  change _ = (2 * ((1 : ℕ) : ℚ) - 2 * ((0 : ℕ) : ℚ) - 1) / (2 * ((0 : ℕ) : ℚ) + 1) at h
  norm_num [Nat.choose] at h

def modulusFamily : Registration modulusArena (type_of% @bernstein_modulus_ratio_and_max) where
  actual := indexActual
  bridge := Iff.rfl
  variation := ⟨@bernstein_modulus_ratio_and_max, indexOne, modulus_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ modulus_rejected
  dependence := index_depends

def modulusRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@bernstein_modulus_ratio_and_max) (Realization indexSignature) Unit Unit where
  unitName :=
    `D5.S3.Analytic.Chebyshev.ShiftedBernsteinCoefficients.bernstein_modulus_ratio_and_max.__information_unit
  realizationName := ``modulusFamily
  realizationSource := none
  generated := false
  arena := .source ⟨modulusArena⟩
  objectArena := .source ⟨modulusArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source modulusArena ⟨modulusFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize indexSignature (fun _ _ n => n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Chebyshev.ShiftedBernsteinCoefficients
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg", "body", "body", "arg", "fn", "arg", "fn", "arg", "fn",
        "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev meanArena : Arena where
  signature := endSignature
  Law R := ∀ (N : ℕ) (α β : ℝ) (P : ℝ[X]) {S : Set ℝ} (_ : S.Infinite),
    (∃ s : (Fin N → Bool) → ℝ, (∀ w, s w ∈ Set.Icc α β) ∧
        ∀ p ∈ S, P.eval p = ∑ w, (∏ i, if w i then p else 1 - p) * s w) ↔
      ∃ a : Fin (N + 1) → ℝ, (∀ k, a k ∈ Set.Icc (R.readout () () α) β) ∧
        P = ∑ k : Fin (N + 1), C (a k) * bernsteinPolynomial ℝ N k

private theorem mean_rejected : ¬ meanArena.Law endZero := by
  intro law
  obtain ⟨s, hs, h⟩ := (law 0 1 1 0 Set.infinite_univ).2 ⟨fun _ => 0, fun _ => ⟨le_rfl, zero_le_one⟩, by simp⟩
  have h := h 0 (Set.mem_univ 0)
  rw [eval_zero, Fintype.sum_unique, Finset.prod_of_isEmpty, one_mul] at h
  have hs : (1 : ℝ) ≤ 0 := (hs _).1.trans_eq h.symm
  exact absurd hs (by norm_num)

def meanFamily : Registration meanArena (type_of% @exists_mean_of_bits_iff) where
  actual := endActual
  bridge := Iff.rfl
  variation := ⟨@exists_mean_of_bits_iff, endZero, mean_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ mean_rejected
  dependence := end_depends

def meanRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_mean_of_bits_iff) (Realization endSignature) Unit Unit where
  unitName :=
    `D5.S3.Analytic.Chebyshev.ShiftedBernsteinCoefficients.exists_mean_of_bits_iff.__information_unit
  realizationName := ``meanFamily
  realizationSource := none
  generated := false
  arena := .source ⟨meanArena⟩
  objectArena := .source ⟨meanArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source meanArena ⟨meanFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize endSignature (fun _ _ α => α) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Chebyshev.ShiftedBernsteinCoefficients
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "arg", "body", "fn", "arg", "body", "fn",
        "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Analytic.Chebyshev.ShiftedBernsteinCoefficients
