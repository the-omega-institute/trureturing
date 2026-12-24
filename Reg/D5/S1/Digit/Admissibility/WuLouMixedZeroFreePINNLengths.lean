import LeanInformationAuditInterface.Contract.Registration
import D5.S1.Digit.Admissibility.WuLouMixedZeroFreePINNLengths
import Reg.Support.DependentFamily
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S1.Digit.Admissibility.WuLouMixedZeroFreePINNLengths

open _root_.D5.S1.Digit.Admissibility.WuLouPermutationInvariantNivenDigitSum (DecimalPINN)
open _root_.D5.S1.Digit.Admissibility.WuLouMixedZeroFreePINNLengths (result)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => DecimalPINN) (fun _ => Nat)

def actual : Realization signature :=
  realize signature (fun _ _ d => d.digits.length) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (k : Nat) (_ : 10 ≤ k),
    (∃ d : DecimalPINN, R.readout () () d = k ∧
      (∀ a ∈ d.digits, 0 < a) ∧ (∃ a ∈ d.digits, ∃ b ∈ d.digits, a ≠ b)) ↔
    k ∈ [12, 15, 18, 21, 24, 42]

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨d, hd, _⟩ := (h 12 (by decide)).mpr (by decide)
  change 0 = 12 at hd
  exact Nat.noConfusion hd

def registration : Registration arena (type_of% @result) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨result, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    intro i
    obtain ⟨d12, h12, _⟩ := (result 12 (by decide)).mpr (by decide)
    obtain ⟨d42, h42, _⟩ := (result 42 (by decide)).mpr (by decide)
    refine ⟨(), d12, d42, ?_⟩
    change d12.digits.length ≠ d42.digits.length
    rw [h12, h42]
    decide

noncomputable def audit : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@result) (Realization signature) Unit Unit where
  unitName := `D5.S1.Digit.Admissibility.WuLouMixedZeroFreePINNLengths.result.__information_unit
  realizationName := `Reg.D5.S1.Digit.Admissibility.WuLouMixedZeroFreePINNLengths.registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ d => d.digits.length) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Digit.Admissibility.WuLouMixedZeroFreePINNLengths
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "arg", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms result
#print axioms audit

end Reg.D5.S1.Digit.Admissibility.WuLouMixedZeroFreePINNLengths
