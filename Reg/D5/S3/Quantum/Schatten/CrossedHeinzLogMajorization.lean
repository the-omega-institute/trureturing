import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.Schatten.CrossedHeinzLogMajorization
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Quantum.Schatten.CrossedHeinzLogMajorization

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Schatten.CrossedHeinzLogMajorization

noncomputable section

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ _ n => n) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 2) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (n : ℕ) (_ : 2 ≤ n) (t : ℝ) (_ : 0 < t) (_ : t < 1),
    UniversalWeakLog n t ↔ R.readout () () n = 2 ∨ t = 1/2

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hbad := (h 3 (by decide) (1/4) (by norm_num) (by norm_num)).2
    (Or.inl rfl)
  rcases (classify 3 (by decide) (1/4) (by norm_num) (by norm_num)).mp hbad with he | he
  · omega
  · norm_num at he

def source_registration : Registration arena (type_of% @classify) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨classify, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro _
    exact ⟨(), 2, 3, show (2 : ℕ) ≠ 3 by decide⟩

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@classify) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Schatten.CrossedHeinzLogMajorization.classify.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Schatten.CrossedHeinzLogMajorization.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Schatten.CrossedHeinzLogMajorization
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.Schatten.CrossedHeinzLogMajorization
