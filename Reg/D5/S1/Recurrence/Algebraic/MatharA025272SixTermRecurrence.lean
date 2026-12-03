import LeanInformationAuditInterface.Contract.Registration
import D5.S1.Recurrence.Algebraic.MatharA025272SixTermRecurrence
import Reg.Support.DependentFamily

/-! Six ordered integer observations of the original convolution sequence. -/

namespace Reg.D5.S1.Recurrence.Algebraic.MatharA025272SixTermRecurrence

open _root_.D5.S1.Recurrence.Algebraic.MatharA025272SixTermRecurrence
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

inductive Lag where
  | current
  | lagOne
  | lagTwo
  | lagThree
  | lagFour
  | lagFive
  deriving DecidableEq

@[instance_reducible] private def lagFintype : Fintype Lag where
  elems := ⟨[Lag.current, .lagOne, .lagTwo, .lagThree, .lagFour, .lagFive], by simp⟩
  complete := by intro lag; cases lag <;> simp

abbrev signature : Signature where
  Params := Unit
  State _ := ℕ
  Role := Lag
  finiteRole := lagFintype
  nonemptyRole := ⟨.current⟩
  Output _ _ := ℤ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ n => a025272 n) (fun e => nomatch e)

def changed (i : Lag) : Realization signature :=
  realize signature (fun j _ n => if j = i then a025272 n + 1 else a025272 n)
    (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ n : ℕ, 6 ≤ n →
    (n : ℤ) * R.readout .current () n + ((n : ℤ) + 1) * R.readout .lagOne () (n - 1) +
      10 * (-2 * (n : ℤ) + 5) * R.readout .lagTwo () (n - 2) +
      2 * (2 * (n : ℤ) - 9) * R.readout .lagThree () (n - 3) +
      2 * (12 * (n : ℤ) - 67) * R.readout .lagFour () (n - 4) +
      20 * ((n : ℤ) - 7) * R.readout .lagFive () (n - 5) = 0

private theorem changed_law (i : Lag) : ¬ arena.Law (changed i) := by
  intro h
  have hh := h 6 (by decide)
  have ha := mathar_recurrence 6 (by decide)
  cases i <;> simp +decide [changed, realize] at hh <;>
    norm_num [mul_add] at hh ha <;> omega

def family : Registration arena (type_of% mathar_recurrence) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨mathar_recurrence, changed .current, changed_law .current⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨changed i, ?_, ?_, changed_law i⟩
      · intro j hj
        funext p n
        simp [changed, actual, realize, hj]
      · funext e
        exact nomatch e
    · intro e
      exact nomatch e
  dependence := by
    intro i
    refine ⟨(), 3, 4, ?_⟩
    change a025272 3 ≠ a025272 4
    rw [a025272, a025272]
    decide

def audit : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    mathar_recurrence (Realization signature) Type Unit where
  unitName := `Reg.D5.S1.Recurrence.Algebraic.MatharA025272SixTermRecurrence.auditUnit
  realizationName := `Reg.D5.S1.Recurrence.Algebraic.MatharA025272SixTermRecurrence.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => a025272 n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Recurrence.Algebraic.MatharA025272SixTermRecurrence
    definition := none
    coordinates := #[]
    readouts := #[
      { path := #["body", "body", "fn", "arg", "fn", "arg", "fn", "arg",
          "fn", "arg", "fn", "arg", "fn", "arg", "arg"]
        stateBinder := 0, functionOperand := false
        stateOperand := some #["arg"], booleanPredicate := false },
      { path := #["body", "body", "fn", "arg", "fn", "arg", "fn", "arg",
          "fn", "arg", "fn", "arg", "arg", "arg"]
        stateBinder := 0, functionOperand := false
        stateOperand := some #["arg"], booleanPredicate := false },
      { path := #["body", "body", "fn", "arg", "fn", "arg", "fn", "arg",
          "fn", "arg", "arg", "arg"]
        stateBinder := 0, functionOperand := false
        stateOperand := some #["arg"], booleanPredicate := false },
      { path := #["body", "body", "fn", "arg", "fn", "arg", "fn", "arg", "arg", "arg"]
        stateBinder := 0, functionOperand := false
        stateOperand := some #["arg"], booleanPredicate := false },
      { path := #["body", "body", "fn", "arg", "fn", "arg", "arg", "arg"]
        stateBinder := 0, functionOperand := false
        stateOperand := some #["arg"], booleanPredicate := false },
      { path := #["body", "body", "fn", "arg", "arg", "arg"]
        stateBinder := 0, functionOperand := false
        stateOperand := some #["arg"], booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S1.Recurrence.Algebraic.MatharA025272SixTermRecurrence
