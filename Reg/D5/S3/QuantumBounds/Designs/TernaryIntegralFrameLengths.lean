import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.QuantumBounds.Designs.TernaryIntegralFrameLengths

/-! The seven-column obstruction inside the integral frame length spectrum. -/

namespace Reg.D5.S3.QuantumBounds.Designs.TernaryIntegralFrameLengths

open _root_.D5.S3.QuantumBounds.Designs.TernaryIntegralFrameLengths
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open scoped BigOperators

set_option autoImplicit false
noncomputable section

private abbrev lengthSignature := signature Unit (fun _ => ℕ) (fun _ => Prop)

private def actual : Realization lengthSignature :=
  realize lengthSignature (fun _ _ m => m ≠ 7) (fun e => nomatch e)

private def rejected : Realization lengthSignature :=
  realize lengthSignature (fun _ _ _ => True) (fun e => nomatch e)

/-- Observe the seven-column obstruction within the full length spectrum. -/
private abbrev arena : Arena where
  signature := lengthSignature
  Law R := ∀ {m : ℕ} (_ : 3 ≤ m),
    (∃ (n : ℕ) (U : Matrix (Fin 3) (Fin m) ℤ), 0 < n ∧
      (∀ j, ∑ i, U i j ^ 2 = (n : ℤ)) ∧
      (3 : ℤ) • (U * U.transpose) = ((m : ℤ) * (n : ℤ)) • (1 : Matrix (Fin 3) (Fin 3) ℤ)) ↔
      m ≠ 5 ∧ R.readout () () m ∧ m ≠ 10 ∧ m ≠ 13

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  have hf := (law (m := 7) (by decide)).mpr ⟨by decide,True.intro,by decide,by decide⟩
  exact ((result (m := 7) (by decide)).mp hf).2.1 rfl

def source : Registration arena (type_of% @result) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@result, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro i
    refine ⟨(), (7 : ℕ), (8 : ℕ), ?_⟩
    change ((7 : ℕ) ≠ 7) ≠ ((8 : ℕ) ≠ 7)
    exact fun heq => (heq.mpr (by decide : (8:ℕ) ≠ 7)) rfl

def audit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@result) (Realization lengthSignature) Unit Unit where
  unitName := `Reg.D5.S3.QuantumBounds.Designs.TernaryIntegralFrameLengths.unit
  realizationName := `Reg.D5.S3.QuantumBounds.Designs.TernaryIntegralFrameLengths.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize lengthSignature (fun _ _ m => m ≠ 7) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuantumBounds.Designs.TernaryIntegralFrameLengths
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","arg","arg","fn","arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn","arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.QuantumBounds.Designs.TernaryIntegralFrameLengths
