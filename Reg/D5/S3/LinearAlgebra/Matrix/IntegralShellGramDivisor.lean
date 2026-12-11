import D5.S3.LinearAlgebra.Matrix.IntegralShellGramDivisor
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The arithmetic size comparison retains the nonzero-minor witness. -/

open scoped BigOperators Matrix

namespace Reg.D5.S3.LinearAlgebra.Matrix.IntegralShellGramDivisor

open _root_.D5.S3.LinearAlgebra.Matrix.IntegralShellGramDivisor
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit

set_option autoImplicit false
noncomputable section
universe u

abbrev signature : Signature :=
  SingleDependentReadout.signature Unit (fun _ => ℤ) (fun _ => ℤ → Prop)

def actual : Realization signature :=
  realize signature (fun _ _ x y => x ≤ y) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => False) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {r : ℕ} (A : Matrix ι (Fin r) ℤ) (d : ℤ)
    (_hd : ∀ S : {S : Finset ι // S.card = r},
      d ∣ (A.submatrix (S.val.orderEmbOfFin S.property) id).det),
    d^2 ∣ (Aᵀ * A).det ∧
      ((∃ S : {S : Finset ι // S.card = r},
        (A.submatrix (S.val.orderEmbOfFin S.property) id).det ≠ 0) →
        R.readout () () (d^2) (Aᵀ * A).det)

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  have hc := h (ι := ULift.{u} Unit) (r := 0) 0 1 (fun _ => one_dvd _)
  apply hc.2
  refine ⟨⟨∅, by simp⟩, ?_⟩
  simp

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  intro he
  have H : (1 : ℤ) ≤ 0 := Eq.mp (congrFun he 0) le_rfl
  norm_num at H

def evidence : Registration arena.{u} (type_of% (@gram_divisor_and_size.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@gram_divisor_and_size.{u}, rejected, rejected_law⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@gram_divisor_and_size.{u}) (Realization signature) Unit Unit where
  unitName := `D5.S3.LinearAlgebra.Matrix.IntegralShellGramDivisor.gram_divisor_and_size.audit
  realizationName := `Reg.D5.S3.LinearAlgebra.Matrix.IntegralShellGramDivisor.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨evidence.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x y => x ≤ y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.Matrix.IntegralShellGramDivisor
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.LinearAlgebra.Matrix.IntegralShellGramDivisor
