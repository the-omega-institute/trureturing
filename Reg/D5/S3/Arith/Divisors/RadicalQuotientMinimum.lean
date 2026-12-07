import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Arith.Divisors.RadicalQuotientMinimum
import Reg.Support.SingleDependentReadout

/-! Register the unitary sum, read in the rational objective at each integer. -/

namespace Reg.D5.S3.Arith.Divisors.RadicalQuotientMinimum

open UniqueFactorizationMonoid
open _root_.D5.S3.Arith.Divisors.RadicalQuotientMinimum
open _root_.D5.S3.Arith.EulerFormDivisorSum
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℚ)

private def observe (_ _ : Unit) (n : ℕ) : ℚ := unitarySum n

private def actual : Realization signature :=
  realize signature observe (fun e => nomatch e)

private def constantOne : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private def arena : Arena where
  signature := signature
  Law R := ∀ (m : ℕ), 0 < m →
    let a := m * primorial m
    let J : ℕ → ℚ := fun n => (R.readout () () n + (squarefreeSum n : ℚ)) / n
    0 < a ∧ a / radical a = m ∧ a.primeFactors = Nat.primesLE m ∧
      ∀ n : ℕ, 0 < n → n / radical n = m → Nat.primesLE m ⊆ n.primeFactors →
        J a ≤ J n ∧ (J a = J n ↔ n = a)

private theorem constant_one_fails : ¬ arena.Law constantOne := by
  intro h
  have hrad : (2 : ℕ) / radical 2 = 1 := by
    rw [Nat.radical_eq_prod_primeFactors, Nat.prime_two.primeFactors, Finset.prod_singleton]
  have hsupport : Nat.primesLE 1 ⊆ (2 : ℕ).primeFactors := by
    rw [← primeFactors_primorial, primorial_one]
    simp
  have huniq := (h 1 (by decide)).2.2.2 2 (by decide) hrad hsupport
  have hSqOne : squarefreeSum 1 = 1 := by
    simp [squarefreeSum_eq_product 1 (by decide)]
  have hSqTwo : squarefreeSum 2 = 3 := by
    rw [squarefreeSum_eq_product 2 (by decide), Nat.prime_two.primeFactors,
      Finset.prod_singleton]
  have hJ : (1 + (squarefreeSum (1 * primorial 1) : ℚ)) / ((1 * primorial 1 : ℕ) : ℚ) =
      (1 + (squarefreeSum 2 : ℚ)) / 2 := by
    norm_num [hSqOne, hSqTwo]
  have hfalse : 2 = 1 * primorial 1 := huniq.2.mp hJ
  simp at hfalse

def sourceRegistration : Registration arena
    (type_of% (@normalized_divisor_sum_minimum_at_primorial)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨normalized_divisor_sum_minimum_at_primorial, constantOne, constant_one_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual constantOne constant_one_fails
  dependence := by
    intro role
    refine ⟨(), (1 : ℕ), (2 : ℕ), ?_⟩
    change (unitarySum 1 : ℚ) ≠ (unitarySum 2 : ℚ)
    have hUOne : unitarySum 1 = 1 := by decide
    have hUTwo : unitarySum 2 = 3 := by decide
    norm_num [hUOne, hUTwo]

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@normalized_divisor_sum_minimum_at_primorial) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Arith.Divisors.RadicalQuotientMinimum.normalized_divisor_sum_minimum_at_primorial.__information_unit
  realizationName := `Reg.D5.S3.Arith.Divisors.RadicalQuotientMinimum.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature observe (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.Divisors.RadicalQuotientMinimum
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "value", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Arith.Divisors.RadicalQuotientMinimum
