import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Arith.Additive.NathansonDoubleSumsetPolynomialBound
import Reg.Support.SingleDependentReadout

/-! The size of the ordinary sumset witness is the registered observation. -/

set_option autoImplicit false

noncomputable section

namespace Reg.D5.S3.Arith.Additive.NathansonDoubleSumsetPolynomialBound

open _root_.D5.S3.Arith.Additive.NathansonDoubleSumsetPolynomialBound (result)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open scoped Pointwise

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit
    (fun _ => Finset ℕ) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ _ A => A.card) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

/-- The observation is the cardinality of the ordinary branch's witness. -/
def arena : Arena where
  signature := signature
  Law family :=
    (∀ k t : ℕ, 1 ≤ k → 2 * k - 1 ≤ t → t ≤ (k + 1).choose 2 →
      ∃ A : Finset ℕ, family.readout () () A = k ∧
        A ⊆ Finset.Icc 0 (32 * k ^ 4) ∧ (A + A).card = t) ∧
    (∀ k t : ℕ, 2 ≤ k → 2 * k - 3 ≤ t → t ≤ k.choose 2 →
      ∃ A : Finset ℕ, A.card = k ∧ A ⊆ Finset.Icc 0 (32 * k ^ 4) ∧
        (_root_.D5.S3.Arith.Additive.NathansonDoubleSumsetPolynomialBound.NathansonP7.restrictedDoubleSums A).card = t)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨A, hcard, _, _⟩ := h.1 1 1 (by decide) (by decide) (by decide)
  change (0 : ℕ) = 1 at hcard
  exact Nat.zero_ne_one hcard

def evidence : Registration arena (type_of% result) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨result, rejected, rejected_law⟩
  sensitivity :=
    _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro role
    refine ⟨(), ({0} : Finset ℕ), (∅ : Finset ℕ), ?_⟩
    change ({0} : Finset ℕ).card ≠ (∅ : Finset ℕ).card
    simp

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@result) (Realization signature) Unit Unit where
  unitName := `D5.S3.Arith.Additive.NathansonDoubleSumsetPolynomialBound.result.__information_unit
  realizationName := `Reg.D5.S3.Arith.Additive.NathansonDoubleSumsetPolynomialBound.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ A => A.card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.Additive.NathansonDoubleSumsetPolynomialBound
    definition := none
    coordinates := #[]
    readouts := #[{
      -- Enter the ordinary branch, the five forall bodies and the witness predicate.
      -- Select the left operand of the first equality, after k, t, and the three hypotheses.
      path := #["fn", "arg", "body", "body", "body", "body", "body",
        "arg", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Arith.Additive.NathansonDoubleSumsetPolynomialBound
