import LeanInformationAuditInterface.Contract.Registration
import D5.S3.FiniteGroups.CayleyTables.ChernevCayleyPrimeSquares
import Reg.Support.DependentFamily

/-! Readouts of the minimum identifying filling size at prime-square orders. -/

namespace Reg.D5.S3.FiniteGroups.CayleyTables.ChernevCayleyPrimeSquareLowerBound

open ChernevCayley
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

set_option autoImplicit false

noncomputable section

private abbrev signature : Signature where
  Params := Unit
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature :=
  realize signature (fun _ _ n => a n) (fun e => nomatch e)

private def zeroReadout : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)


private abbrev lowerBoundArena : Arena where
  signature := signature
  Law R := ∀ {p k : ℕ}, p.Prime → 2 ^ k < p → (3 * k).choose 2 < p ^ 2 →
    k + 1 ≤ R.readout () () (p ^ 2)

private theorem lowerBound_zero_fails : ¬ lowerBoundArena.Law zeroReadout := by
  intro h
  have h49 := h (p := 7) (k := 2) (by decide) (by decide) (by decide)
  change 3 ≤ 0 at h49
  omega

def lowerBoundSource : Registration lowerBoundArena (type_of% (@succ_le_a_prime_sq)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨(fun hp hminor hpairs => succ_le_a_prime_sq hp hminor hpairs), zeroReadout, lowerBound_zero_fails⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨zeroReadout, fun j h => (h (Subsingleton.elim j i)).elim,
        rfl, lowerBound_zero_fails⟩
    · intro e
      exact nomatch e
  dependence := by
    intro _
    refine ⟨(), 49, 121, ?_⟩
    change a 49 ≠ a 121
    rw [a_order49, a_order121]
    decide

def lowerBoundRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@succ_le_a_prime_sq) (Realization signature) Unit Unit := {
  unitName := `ChernevCayley.succ_le_a_prime_sq.__information_unit
  realizationName :=
    `Reg.D5.S3.FiniteGroups.CayleyTables.ChernevCayleyPrimeSquareLowerBound.lowerBoundSource
  realizationSource := none
  generated := false
  arena := .source ⟨lowerBoundArena⟩
  objectArena := .source ⟨lowerBoundArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source lowerBoundArena ⟨lowerBoundSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => a n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.FiniteGroups.CayleyTables.ChernevCayleyPrimeSquareLowerBound
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end
end Reg.D5.S3.FiniteGroups.CayleyTables.ChernevCayleyPrimeSquareLowerBound
