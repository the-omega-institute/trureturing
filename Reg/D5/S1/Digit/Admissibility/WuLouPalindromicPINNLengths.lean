import LeanInformationAuditInterface.Contract.Registration
import D5.S1.Digit.Admissibility.WuLouPalindromicPINNLengths
import Reg.Support.DependentFamily

namespace Reg.D5.S1.Digit.Admissibility.WuLouPalindromicPINNLengths

open _root_.D5.S1.Digit.Admissibility.WuLouPermutationInvariantNivenDigitSum (DecimalPINN)
open _root_.D5.S1.Digit.Admissibility.WuLouPalindromicPINNLengths
  (palindromic_pinn_lengths)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

abbrev signature : Signature where
  Params := Unit
  State _ := DecimalPINN
  Role := Bool
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Nat
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ d => d.digits.length) (fun e => nomatch e)

def rejected (role : Bool) : Realization signature :=
  realize signature (fun j _ d => if j = role then 0 else d.digits.length) (fun e => nomatch e)

abbrev palindromicLengthsArena : Arena where
  signature := signature
  Law R := ∀ k : Nat,
    ((∃ d : DecimalPINN, R.readout false () d = k ∧ d.digits.Palindrome) ↔ Odd k) ∧
    ((∃ d : DecimalPINN, R.readout true () d = k ∧ d.digits.Palindrome ∧
      ∃ a ∈ d.digits, ∃ b ∈ d.digits, a ≠ b) ↔ Odd k ∧ 3 ≤ k)

private theorem rejected_palindromic_lengths_law (role : Bool) :
    ¬ palindromicLengthsArena.Law (rejected role) := by
  intro h
  cases role
  · obtain ⟨d, hd, _⟩ := (h 1).1.mpr ⟨0, rfl⟩
    simp [rejected, realize] at hd
  · obtain ⟨d, hd, _⟩ := (h 3).2.mpr ⟨⟨1, rfl⟩, by decide⟩
    simp [rejected, realize] at hd

def palindromicLengthsRegistration :
    Registration palindromicLengthsArena (type_of% @palindromic_pinn_lengths) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨palindromic_pinn_lengths, rejected false, rejected_palindromic_lengths_law false⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected i, ?_, rfl, rejected_palindromic_lengths_law i⟩
      intro j hji
      funext p d
      simp [actual, rejected, realize, hji]
    · intro e
      exact nomatch e
  dependence := by
    intro i
    obtain ⟨d1, h1, _⟩ := (palindromic_pinn_lengths 1).1.mpr ⟨0, rfl⟩
    obtain ⟨d3, h3, _⟩ := (palindromic_pinn_lengths 3).2.mpr ⟨⟨1, rfl⟩, by decide⟩
    refine ⟨(), d1, d3, ?_⟩
    change d1.digits.length ≠ d3.digits.length
    rw [h1, h3]
    decide

noncomputable def palindromicLengthsAudit : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@palindromic_pinn_lengths) (Realization signature) Unit Unit where
  unitName := `D5.S1.Digit.Admissibility.WuLouPalindromicPINNLengths.palindromic_pinn_lengths.__information_unit
  realizationName := `Reg.D5.S1.Digit.Admissibility.WuLouPalindromicPINNLengths.palindromicLengthsRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨palindromicLengthsArena⟩
  objectArena := .source ⟨palindromicLengthsArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source palindromicLengthsArena ⟨palindromicLengthsRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ d => d.digits.length) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Digit.Admissibility.WuLouPalindromicPINNLengths
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg", "fn", "arg", "arg", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }, {
      path := #["body", "arg", "fn", "arg", "arg", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms palindromicLengthsAudit

end Reg.D5.S1.Digit.Admissibility.WuLouPalindromicPINNLengths
