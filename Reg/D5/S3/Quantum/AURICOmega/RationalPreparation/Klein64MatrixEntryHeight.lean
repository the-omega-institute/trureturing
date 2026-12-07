import D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64MatrixEntryHeight
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

namespace Reg.D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64MatrixEntryHeight

open _root_.D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64MatrixEntryHeight
open _root_.D5.S3.Quantum.AURICOmega.Klein64TwoSheetPurity
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature (Σ _ : ℕ, ℤ) (fun _ => ℤ) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ p b => height p.1 p.2 b) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (D : ℕ), 0 < D → ∀ (a b : ℤ), (∃ u v w : ℤ, a*u + b*v + (D:ℤ)*w = 1) →
    let h := R.readout () ⟨D, a⟩ b
    IsLeast {H : ℕ | 0 < H ∧ clears H (output ((a : ℚ) / D) ((b : ℚ) / D))} h ∧
      ∀ H : ℕ, clears H (output ((a : ℚ) / D) ((b : ℚ) / D)) ↔ h ∣ H

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have impossible := (h 1 (by decide) 1 0 ⟨0,0,1,by norm_num⟩).1.1.1
  exact (Nat.lt_irrefl 0) impossible

def source : Registration arena (type_of% @exact_height) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨exact_height, erased, erased_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := by
    intro role
    refine ⟨⟨1,0⟩, 0, 1, ?_⟩
    change height 1 0 0 ≠ height 1 0 1
    decide

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exact_height) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64MatrixEntryHeight.exact_height.__information_unit
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p b => height p.1 p.2 b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64MatrixEntryHeight
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "value"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64MatrixEntryHeight
