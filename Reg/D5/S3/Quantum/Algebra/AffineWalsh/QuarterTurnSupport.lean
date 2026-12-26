import D5.S3.Quantum.Algebra.AffineWalsh.QuarterTurnSupport
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Quantum.Algebra.AffineWalsh.QuarterTurnSupport

open _root_.D5.S3.Quantum.Algebra.AffineWalsh
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit Matrix

set_option autoImplicit false
noncomputable section

private abbrev turnSignature : Signature := signature Unit (fun _ => Cell) (fun _ => CellMatrix)

private def actual : Realization turnSignature :=
  realize turnSignature (fun _ _ h => quarterTurn h) (fun e => nomatch e)

private def constantTurn : Realization turnSignature :=
  realize turnSignature (fun _ _ _ => quarterTurn (1, 1, 1)) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := turnSignature
  Law O := ∀ (h : Cell) (R : CellMatrix),
    walshBasisMatrixᵀ * R * walshBasisMatrix = O.readout () () h →
    Algebra.adjoin ℚ (insert R forwardGenerators) = ⊤ → FullSupport h

private theorem constant_fails : ¬ arena.Law constantTurn := by
  intro claimed
  have support : FullSupport ((1, 1, 1) : Cell) := ⟨by decide, by decide, by decide⟩
  obtain ⟨R, _, _, changeBasis, generates⟩ := (rational_quarter_turn_extension _ support).2
  have wrong := claimed (0, 0, 0) R changeBasis generates
  exact wrong.1 rfl

private theorem actual_depends : ObservationalDependence turnSignature actual := by
  intro _
  refine ⟨(), (0, 0, 0), (1, 1, 1), ?_⟩
  intro equal
  have support : FullSupport ((1, 1, 1) : Cell) := ⟨by decide, by decide, by decide⟩
  obtain ⟨R, _, _, changeBasis, generates⟩ := (rational_quarter_turn_extension _ support).2
  have source : quarterTurn ((0, 0, 0) : Cell) = quarterTurn ((1, 1, 1) : Cell) := equal
  have wrong := rational_quarter_turn_requires_full_support (0, 0, 0) R
    (changeBasis.trans source.symm) generates
  exact wrong.1 rfl

def family : Registration arena (type_of% @rational_quarter_turn_requires_full_support) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨rational_quarter_turn_requires_full_support, constantTurn, constant_fails⟩
  sensitivity := sensitivity _ _ _ constant_fails
  dependence := actual_depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    rational_quarter_turn_requires_full_support (Realization turnSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.rational_quarter_turn_requires_full_support.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.QuarterTurnSupport.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize turnSignature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.QuarterTurnSupport
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "domain", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.Algebra.AffineWalsh.QuarterTurnSupport
