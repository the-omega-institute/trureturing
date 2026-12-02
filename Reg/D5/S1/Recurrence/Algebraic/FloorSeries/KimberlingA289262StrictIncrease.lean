import D5.S1.Recurrence.Algebraic.FloorSeries.KimberlingA289262StrictIncrease
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

namespace Reg.D5.S1.Recurrence.Algebraic.FloorSeries.KimberlingA289262StrictIncrease

open _root_.D5.S1.Recurrence.Algebraic.FloorSeries.KimberlingA289262StrictIncrease
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit PowerSeries

set_option autoImplicit false

noncomputable section

abbrev signature : Signature where
  Params := PowerSeries ℤ
  State _ := ℕ
  Role := Bool
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℤ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ A n => coeff n A) (fun e => nomatch e)

-- Replacing one observation by the other makes the comparison an equality.
def rejected (role : Bool) : Realization signature :=
  realize signature
    (fun r A n => if r = role then coeff (if r then n + 1 else n - 1) A else coeff n A)
    (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R :=
    (∃! A : PowerSeries ℤ, A * floorSeries = 1) ∧
      ∀ A : PowerSeries ℤ, A * floorSeries = 1 → ∀ n : ℕ,
        R.readout true A n < R.readout false A (n + 1)

private theorem rejected_law (role : Bool) : ¬ arena.Law (rejected role) := by
  intro h
  obtain ⟨A, hA, _⟩ := h.1
  have first := h.2 A hA 0
  cases role <;> simpa [rejected, realize, actual] using first

def family : Registration arena (type_of% result) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨result, rejected true, rejected_law true⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected i, ?_, rfl, rejected_law i⟩
      intro j hj
      funext A n
      simp [actual, rejected, realize, hj]
    · intro i
      exact nomatch i
  dependence := by
    intro i
    refine ⟨X, 0, 1, ?_⟩
    change coeff 0 (X : PowerSeries ℤ) ≠ coeff 1 (X : PowerSeries ℤ)
    simp [coeff_X]

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    result (Realization signature) (PowerSeries ℤ) Unit where
  unitName := Lean.Name.str
    `D5.S1.Recurrence.Algebraic.FloorSeries.KimberlingA289262StrictIncrease.result
    "__information_unit"
  realizationName :=
    `Reg.D5.S1.Recurrence.Algebraic.FloorSeries.KimberlingA289262StrictIncrease.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ A n => coeff n A) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Recurrence.Algebraic.FloorSeries.KimberlingA289262StrictIncrease
    definition := some {
      owner := `D5.S1.Recurrence.Algebraic.FloorSeries.KimberlingA289262StrictIncrease
      name := `D5.S1.Recurrence.Algebraic.FloorSeries.KimberlingA289262StrictIncrease.claim
      path := #[] }
    coordinates := #[0]
    readouts := #[
      { path := #["arg", "body", "body", "body", "fn", "arg"], stateBinder := 0
        functionOperand := false, stateOperand := some #["fn", "arg", "arg"]
        booleanPredicate := false },
      { path := #["arg", "body", "body", "body", "arg"], stateBinder := 0
        functionOperand := false, stateOperand := some #["fn", "arg", "arg"]
        booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S1.Recurrence.Algebraic.FloorSeries.KimberlingA289262StrictIncrease
