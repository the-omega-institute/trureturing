import D5.S3.Quantum.Dynamics.CompleteGraphProducts.FourFactorClassification
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The fourth shifted order in the direct-product sedentariness criterion. -/

namespace Reg.D5.S3.Quantum.Dynamics.CompleteGraphProducts.FourFactorClassification

open _root_.D5.S3.Quantum.Dynamics.CompleteGraphProducts
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

private abbrev threshold : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization threshold :=
  realize threshold (fun _ _ d => d) (fun e => nomatch e)

private def rejected : Realization threshold :=
  realize threshold (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := threshold
  Law R := ∀ a b c d : ℕ, 1 ≤ a → 1 ≤ b → 1 ≤ c → 1 ≤ d →
    ((∀ u, SedentaryAt (fourBox a b c d) u) ↔ 2 ≤ a ∧ 2 ≤ b ∧ 2 ≤ c ∧ 2 ≤ d) ∧
    ((∀ u, SedentaryAt (fourGraph a b c d) u) ↔ 2 ≤ a ∧ 2 ≤ b ∧ 2 ≤ c ∧ 2 ≤ R.readout () () d)

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  have hx := h 2 2 2 2 (by decide) (by decide) (by decide) (by decide)
  have hc := four_family_sedentariness 2 2 2 2 (by decide) (by decide) (by decide) (by decide)
  have he : 2 ≤ (1 : ℕ) := (hx.2.mp (hc.2.mpr ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩)).2.2.2
  exact (by decide : ¬ 2 ≤ (1 : ℕ)) he

def thresholdFamily : Registration arena (type_of% four_family_sedentariness) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨four_family_sedentariness, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejected_fails
  dependence := by
    intro _
    refine ⟨(), 2, 1, ?_⟩
    change (2 : ℕ) ≠ 1
    decide

def thresholdAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    four_family_sedentariness (Realization threshold) Unit Unit where
  unitName := Lean.Name.str ``four_family_sedentariness "__information_unit"
  realizationName := ``thresholdFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨thresholdFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize threshold (fun _ _ d => d) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Dynamics.CompleteGraphProducts.FourFactorClassification
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "arg", "arg", "arg", "arg", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.Dynamics.CompleteGraphProducts.FourFactorClassification
