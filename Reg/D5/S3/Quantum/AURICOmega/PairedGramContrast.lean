import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Quantum.AURICOmega.PairedGramContrast

/-! Audit the squared contrast in the exact rational contrast between two pairs. -/

namespace Reg.D5.S3.Quantum.AURICOmega.PairedGramContrast

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.AURICOmega.PairedGramContrast (exists_paired_contrast_iff)
open LeanInformationAudit

set_option autoImplicit false

noncomputable section

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℚ) (fun _ => ℚ)

private def actual : Realization signature :=
  realize signature (fun _ _ c => c ^ 2) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ c => c ^ 2 + 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ r s d : ℚ,
    (∃ a b c e : ℚ, a - b - c + e = d ∧
      ∀ p q u v : ℚ, 0 ≤ p ^ 2 + q ^ 2 + u ^ 2 + v ^ 2 +
        2 * (r * p * q + s * u * v + a * p * u + b * p * v + c * q * u + e * q * v)) ↔
    -1 ≤ r ∧ r ≤ 1 ∧ -1 ≤ s ∧ s ≤ 1 ∧ R.readout () () d ≤ 4 * (1 - r) * (1 - s)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have attainable := (exists_paired_contrast_iff 1 1 0).mpr (by norm_num)
  have bound := ((h 1 1 0).mp attainable).2.2.2.2
  change (0 : ℚ) ^ 2 + 1 ≤ 4 * (1 - 1) * (1 - 1) at bound
  norm_num at bound

def family : Registration arena (type_of% @exists_paired_contrast_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_paired_contrast_iff, rejected, rejected_law⟩
  sensitivity :=
    Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := fun _ => ⟨(), 0, 1, by change (0 : ℚ) ^ 2 ≠ 1 ^ 2; norm_num⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_paired_contrast_iff) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.AURICOmega.PairedGramContrast.unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.PairedGramContrast.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ c => c ^ 2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.PairedGramContrast
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "arg", "arg", "arg", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.AURICOmega.PairedGramContrast
