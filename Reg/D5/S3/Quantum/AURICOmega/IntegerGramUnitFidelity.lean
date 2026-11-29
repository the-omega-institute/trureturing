import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Quantum.AURICOmega.IntegerGramUnitFidelity

/-! Audit the scaled gap tested by a bounded integer weight budget. -/

namespace Reg.D5.S3.Quantum.AURICOmega.IntegerGramUnitFidelity

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.AURICOmega.IntegerGramUnitFidelity (exists_integer_gram_gap_iff)
open LeanInformationAudit

set_option autoImplicit false

noncomputable section

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature {B : ℤ // 0 < B} (fun _ => ℚ) (fun _ => ℚ)

private def actual : Realization signature :=
  realize signature (fun _ B d => 2 * (B.val : ℚ) * d) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ B d => 2 * (B.val : ℚ) * d + 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (B : ℤ) (hB : 0 < B) (d : ℚ),
    (∃ a b : ℚ, 0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ b ∧ b ≤ 1 ∧ |a - b| = d ∧
      ∀ p q r : ℤ, |p| ≤ B → |q| ≤ B → |r| ≤ B →
        0 ≤ ((p : ℚ) + (q : ℚ)) ^ 2 + (r : ℚ) ^ 2 +
          2 * (r : ℚ) * ((p : ℚ) * a + (q : ℚ) * b)) ↔
    0 ≤ d ∧ R.readout () ⟨B, hB⟩ d ≤ 1

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hB : (0 : ℤ) < 1 := by norm_num
  have attainable := (exists_integer_gram_gap_iff 1 hB (1/2)).mpr (by norm_num)
  have bound := ((h 1 hB (1/2)).mp attainable).2
  change (2 : ℚ) * (1 : ℤ) * (1/2) + 1 ≤ 1 at bound
  norm_num at bound

def family : Registration arena (type_of% @exists_integer_gram_gap_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_integer_gram_gap_iff, rejected, rejected_law⟩
  sensitivity :=
    Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := fun _ => ⟨⟨1, by norm_num⟩, 0, 1, by
    change (2 : ℚ) * (1 : ℤ) * 0 ≠ 2 * (1 : ℤ) * 1
    norm_num⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_integer_gram_gap_iff) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.AURICOmega.IntegerGramUnitFidelity.unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.IntegerGramUnitFidelity.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ B d => 2 * (B.val : ℚ) * d) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.IntegerGramUnitFidelity
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.AURICOmega.IntegerGramUnitFidelity
