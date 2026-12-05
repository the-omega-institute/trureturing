import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.QuantumBounds.Designs.TernaryIntegralFrameLengths

/-! The Gram matrix observation in the integral frame length spectrum. -/

namespace Reg.D5.S3.QuantumBounds.Designs.TernaryIntegralFrameLengths

open _root_.D5.S3.QuantumBounds.Designs.TernaryIntegralFrameLengths
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open scoped BigOperators

set_option autoImplicit false
noncomputable section

private abbrev lengthSignature := signature ℕ (fun m => Matrix (Fin 3) (Fin m) ℤ)
  (fun _ => Matrix (Fin 3) (Fin 3) ℤ)

private def actual : Realization lengthSignature :=
  realize lengthSignature (fun _ _ U => U * U.transpose) (fun e => nomatch e)

private def rejected : Realization lengthSignature :=
  realize lengthSignature (fun _ _ _ => 0) (fun e => nomatch e)

/-- Observe the unnormalized row Gram matrix of the proposed synthesis matrix. -/
private abbrev arena : Arena where
  signature := lengthSignature
  Law R := ∀ {m : ℕ} (_ : 3 ≤ m),
    (∃ (n : ℕ) (U : Matrix (Fin 3) (Fin m) ℤ), 0 < n ∧
      (∀ j, ∑ i, U i j ^ 2 = (n : ℤ)) ∧
      (3 : ℤ) • (R.readout () m U) = ((m : ℤ) * (n : ℤ)) • (1 : Matrix (Fin 3) (Fin 3) ℤ)) ↔
      m ≠ 5 ∧ m ≠ 7 ∧ m ≠ 10 ∧ m ≠ 13

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  obtain ⟨n,U,hn,_,h⟩ := (law (m := 3) (by decide)).mpr (by decide)
  have h0 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℤ => M 0 0) h
  change (3 : ℤ) * 0 = ((3 : ℤ) * (n : ℤ)) * 1 at h0
  omega

def source : Registration arena (type_of% @result) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@result, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro i
    refine ⟨3, (0 : Matrix (Fin 3) (Fin 3) ℤ), (1 : Matrix (Fin 3) (Fin 3) ℤ), ?_⟩
    change (0 : Matrix (Fin 3) (Fin 3) ℤ) * (0 : Matrix (Fin 3) (Fin 3) ℤ).transpose ≠
      (1 : Matrix (Fin 3) (Fin 3) ℤ) * (1 : Matrix (Fin 3) (Fin 3) ℤ).transpose
    simp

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
  readout := some (realize lengthSignature (fun _ _ U => U * U.transpose) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuantumBounds.Designs.TernaryIntegralFrameLengths
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body","body","fn","arg","arg","body","arg","body","arg","arg","fn","arg","arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := some #["fn","arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.QuantumBounds.Designs.TernaryIntegralFrameLengths
