import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Combinatorics.Permutation.SillsCycleLengthExpectation

/-! The observation at budget `j) and ambient size `n` is the expectation in Eq. (4.4). -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Permutation.SillsCycleLengthExpectation

open LeanInformationAudit
open _root_.D5.S3.Combinatorics.Permutation.SillsCycleLengthExpectation
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open scoped BigOperators Nat

private abbrev signature : Signature where
  Params := ℕ
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℚ
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature :=
  realize signature (fun _ j n => uniformExpectation n (fun σ => cycleLength σ (n - j)))
    (fun anchor => nomatch anchor)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun anchor => nomatch anchor)

private abbrev arena : Arena where
  signature := signature
  Law r := ∀ (j : ℕ), 1 ≤ j →
    ∃ a : ℕ → ℕ,
      a = supportCoefficient j ∧
      (∀ i, 2 ≤ i → i ≤ 2 * j → 0 < a i) ∧
      (∀ n, 2 * j + 1 ≤ n →
        (n.factorial : ℚ) * r.readout () j n =
          1 + ∑ i ∈ Finset.Icc 2 (2 * j), (n.choose i : ℚ) * a i) ∧
      a (2 * j) = (2 * j - 1)‼ ∧
      (2 ≤ j → a (2 * j - 1) = (2 * j + 1)‼ / 3 - (2 * j - 1)‼) ∧
      a 2 = 1 ∧ (2 ≤ j → a 3 = 2) ∧ (3 ≤ j → a 4 = 9)

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  obtain ⟨a, _, _, expansion, _, _, two, _, _⟩ := law 1 (by decide)
  have h := expansion 3 (by decide)
  change ((3 : ℕ).factorial : ℚ) * 0 =
    1 + ∑ i ∈ Finset.Icc 2 (2 * 1), ((3 : ℕ).choose i : ℚ) * a i at h
  rw [show (Finset.Icc 2 (2 * 1) : Finset ℕ) = {2} by decide] at h
  norm_num [two] at h

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  obtain ⟨a, _, _, expansion, _, _, two, _, _⟩ :=
    ranked_cycle_length_expectation 1 (by decide)
  refine ⟨1, 3, 4, ?_⟩
  change uniformExpectation 3 (fun σ => cycleLength σ (3 - 1)) ≠
    uniformExpectation 4 (fun σ => cycleLength σ (4 - 1))
  have h₃ := expansion 3 (by decide)
  have h₄ := expansion 4 (by decide)
  have interval : (Finset.Icc 2 (2 * 1) : Finset ℕ) = {2} := by decide
  simp only [interval, Finset.sum_singleton, two, Nat.cast_one, mul_one] at h₃ h₄
  norm_num [show (3 : ℕ).choose 2 = 3 by decide, show (4 : ℕ).choose 2 = 6 by decide,
    show (3 : ℕ).factorial = 6 by decide, show (4 : ℕ).factorial = 24 by decide] at h₃ h₄
  intro heq
  rw [heq] at h₃
  have scaled := congrArg (fun x : ℚ => 4 * x) h₃
  change 4 * (6 * _) = _ at scaled
  rw [← mul_assoc] at scaled
  norm_num at scaled
  rw [h₄] at scaled
  norm_num at scaled

def evidence : Registration arena (type_of% ranked_cycle_length_expectation) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨ranked_cycle_length_expectation, erased, erased_fails⟩
  sensitivity := by
    constructor
    · intro role
      refine ⟨erased, ?_, rfl, erased_fails⟩
      intro other hne
      exact (hne (Subsingleton.elim other role)).elim
    · intro anchor
      exact nomatch anchor
  dependence := dependence

set_option linter.style.longLine false in
def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    ranked_cycle_length_expectation (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.Permutation.SillsCycleLengthExpectation.ranked_cycle_length_expectation.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.SillsCycleLengthExpectation.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ j n => uniformExpectation n (fun σ => cycleLength σ (n - j)))
    (fun anchor => nomatch anchor))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.SillsCycleLengthExpectation
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "arg", "body", "arg", "arg", "fn", "arg", "body", "body",
        "fn", "arg", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Permutation.SillsCycleLengthExpectation
