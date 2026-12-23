import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S1.Words.Cartesian.SquareFreeCode

/-! The binary witness reads the ordered shape of every window of a complete word. -/

namespace Reg.D5.S1.Words.Cartesian.SquareFreeCode

open _root_.CartesianCode (Shape window shibata_binary_witness)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
set_option autoImplicit false

-- The two roles read the same window function at the two occurrences in the theorem.
private abbrev WindowReadout : Signature where
  Params := Unit
  State _ := Nat → Bool
  Role := Bool
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Nat → Nat → Shape
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization WindowReadout :=
  realize WindowReadout (fun _ _ word => window word) (fun e => nomatch e)

-- Shift one readout so both sides inspect the same half, with the other readout fixed.
private def shifted (side : Bool) : Realization WindowReadout :=
  realize WindowReadout
    (fun role _ word i h =>
      window word (if role = side then (if side then i - h else i + h) else i) h)
    (fun e => nomatch e)

private abbrev witnessArena : Arena where
  signature := WindowReadout
  Law R := ∃ word : Nat → Bool, ∀ i h : Nat, 4 ≤ h →
    R.readout false () word i h ≠ R.readout true () word (i + h) h

private theorem shiftedFails (side : Bool) : ¬ witnessArena.Law (shifted side) := by
  rintro ⟨_, avoids⟩
  cases side <;> exact avoids 0 4 (by decide) rfl

private theorem windowSensitivity : Sensitivity witnessArena actual := by
  constructor
  · intro side
    refine ⟨shifted side, ?_, rfl, shiftedFails side⟩
    intro other different
    funext parameter word i h
    change window word i h =
      window word (if other = side then (if side then i - h else i + h) else i) h
    rw [if_neg different]
  · intro anchor
    exact nomatch anchor

private theorem windowDependence : ObservationalDependence WindowReadout actual := by
  intro _
  let constant : Nat → Bool := fun _ => false
  let initialOne : Nat → Bool := fun n => n == 0
  have separated : window constant 0 4 ≠ window initialOne 0 4 := by decide +kernel
  exact ⟨(), constant, initialOne, fun equal => separated (congrFun (congrFun equal 0) 4)⟩

def witnessFamily : Registration witnessArena (type_of% (@shibata_binary_witness)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨shibata_binary_witness, shifted false, shiftedFails false⟩
  sensitivity := windowSensitivity
  dependence := windowDependence

def witnessAudit : Contract.Registration.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@shibata_binary_witness) (Realization WindowReadout) Unit True where
  unitName := `CartesianCode.shibata_binary_witness.__information_unit
  realizationName := `Reg.D5.S1.Words.Cartesian.SquareFreeCode.witnessFamily
  realizationSource := none
  generated := false
  arena := .source ⟨witnessArena⟩
  objectArena := .source ⟨witnessArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source witnessArena ⟨witnessFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize WindowReadout (fun _ _ word => window word) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Words.Cartesian.SquareFreeCode
    definition := none
    coordinates := #[]
    readouts := #[
      { path := #["arg", "body", "body", "body", "body", "fn", "arg", "fn", "fn"]
        stateBinder := 0, stateOperand := some #["arg"], functionOperand := false
        booleanPredicate := false },
      { path := #["arg", "body", "body", "body", "body", "arg", "fn", "fn"]
        stateBinder := 0, stateOperand := some #["arg"], functionOperand := false
        booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S1.Words.Cartesian.SquareFreeCode
