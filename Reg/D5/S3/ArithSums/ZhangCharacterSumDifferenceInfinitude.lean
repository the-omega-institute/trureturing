import LeanInformationAuditInterface.Contract.Registration
import D5.S3.ArithSums.ZhangCharacterSumDifferenceInfinitude
import Reg.Support.SingleDependentReadout

/-!
Registers the dependence of Zhang's character sum difference infinitude result
on the polynomial supplied to the right-hand character sum.
-/

set_option autoImplicit false

noncomputable section

namespace Reg.D5.S3.ArithSums.ZhangCharacterSumDifferenceInfinitude

open _root_.D5.S3.ArithSums.ZhangCharacterSumDifferenceInfinitude (result)
open _root_.D5.S3.ArithSums.ZhangCharacterSumDifferenceRefutation
  (characterSum FundamentallyDifferent)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open scoped BigOperators

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit
    (fun _ => Polynomial ℤ × Polynomial ℤ) (fun _ => Polynomial ℤ)

def actual : Realization signature :=
  realize signature (fun _ _ fg => fg.2) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

/-- The second polynomial supplied to the right-hand character sum is the observation. -/
def arena : Arena where
  signature := signature
  Law family :=
    ∃ c : ℤ, c = 1 ∧ Set.Infinite {fg : Polynomial ℤ × Polynomial ℤ |
      ∀ (p : ℕ) (hp : p.Prime), p ≠ 2 →
        haveI : Fact p.Prime := ⟨hp⟩
        FundamentallyDifferent p fg.1 fg.2 ∧
          characterSum p fg.1 - characterSum p (family.readout () () fg) = c}

private theorem rejected_law : ¬ arena.Law rejected := by
  rintro ⟨c, rfl, hinfinite⟩
  obtain ⟨fg, hfg⟩ := hinfinite.nonempty
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hdiff := (hfg 3 Nat.prime_three (by decide)).2
  change characterSum 3 fg.1 - characterSum 3 (1 : Polynomial ℤ) = 1 at hdiff
  have hright : characterSum 3 (1 : Polynomial ℤ) = 2 := by
    simp [characterSum, Nat.card_Ico]
  have hleft : characterSum 3 fg.1 ≤ 2 := by
    unfold characterSum
    calc
      _ ≤ ∑ x ∈ Finset.Ico 1 3, (1 : ℤ) := by
        apply Finset.sum_le_sum
        intro x _
        let v : ℤ := fg.1.eval (x : ℤ)
        by_cases hx : (v : ZMod 3) = 0
        · rw [(legendreSym.eq_zero_iff 3 _).2 hx]
          decide
        · rcases legendreSym.eq_one_or_neg_one 3 hx with h | h
          · rw [h]
          · rw [h]
            decide
      _ = 2 := by simp [Nat.card_Ico]
  rw [hright] at hdiff
  omega

def evidence : Registration arena (type_of% result) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨result, rejected, rejected_law⟩
  sensitivity :=
    _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro role
    refine ⟨(), (0, 1), (0, 0), ?_⟩
    change (1 : Polynomial ℤ) ≠ 0
    exact one_ne_zero

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@result) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.ArithSums.ZhangCharacterSumDifferenceInfinitude.result.__information_unit
  realizationName := `Reg.D5.S3.ArithSums.ZhangCharacterSumDifferenceInfinitude.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ fg => fg.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ArithSums.ZhangCharacterSumDifferenceInfinitude
    definition := none
    coordinates := #[]
    readouts := #[{
      -- Enter the set predicate and its three binders. Term-level haveI is inlined.
      -- Take the polynomial argument of the right-hand sum.
      path := #["arg", "body", "arg", "arg", "arg", "body",
        "body", "body", "body", "arg", "fn", "arg", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.ArithSums.ZhangCharacterSumDifferenceInfinitude
