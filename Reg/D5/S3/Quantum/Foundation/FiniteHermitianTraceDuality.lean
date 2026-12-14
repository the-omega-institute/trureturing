import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.Foundation.FiniteHermitianTraceDuality
import Reg.Support.DependentFamily
import Mathlib.Algebra.Field.ULift
import Mathlib.Order.ULift

/-! Readout evidence for the absolute spectral sum of a finite Hermitian matrix. -/

namespace Reg.D5.S3.Quantum.Foundation.FiniteHermitianTraceDuality

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open scoped BigOperators Matrix

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.checkUnivs false
noncomputable section
universe u_1

namespace HermitianTraceNorm

open LeanInformationAudit
open scoped ComplexOrder

open _root_.D5.S3.Quantum.Foundation.FiniteTraceDistance (traceNorm traceNorm_of_posSemidef)
open _root_.D5.S3.Quantum.Foundation.FiniteHermitianTraceDuality (traceNorm_hermitian_eq_sum_abs)

private abbrev signature : Signature where
  Params := Σ n : Type u_1, Fintype n
  State p := Matrix p.1 p.1 ℂ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature :=
  realize signature (fun _ p M => @traceNorm _ _ _ p.2 p.2 _ M) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {n : Type u_1} [fn : Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : M.IsHermitian),
    R.readout () ⟨n, fn⟩ M = ∑ i, |hM.eigenvalues i|

private theorem traceNorm_singleton_one :
    traceNorm (1 : Matrix (ULift.{u_1} Unit) (ULift.{u_1} Unit) ℂ) = 1 := by
  have h := traceNorm_of_posSemidef (Matrix.PosSemidef.one :
    (1 : Matrix (ULift.{u_1} Unit) (ULift.{u_1} Unit) ℂ).PosSemidef)
  have hre := congrArg Complex.re h
  simpa [Matrix.trace] using hre

private theorem rejected_law : ¬ arena.{u_1}.Law rejected := by
  intro h
  have hM : (1 : Matrix (ULift.{u_1} Unit) (ULift.{u_1} Unit) ℂ).IsHermitian := Matrix.isHermitian_one
  have hactual := traceNorm_hermitian_eq_sum_abs hM
  rw [traceNorm_singleton_one, ← h hM] at hactual
  change (1 : ℝ) = 0 at hactual
  norm_num at hactual

private theorem actual_dependence : ObservationalDependence signature.{u_1} actual := by
  intro _
  refine ⟨⟨ULift.{u_1} Unit, inferInstance⟩, 0, 1, ?_⟩
  let n := ULift.{u_1} Unit
  change traceNorm (0 : Matrix n n ℂ) ≠ traceNorm (1 : Matrix n n ℂ)
  have hz := traceNorm_of_posSemidef (Matrix.PosSemidef.zero : (0 : Matrix n n ℂ).PosSemidef)
  have hre := congrArg Complex.re hz
  rw [traceNorm_singleton_one, show traceNorm (0 : Matrix n n ℂ) = 0 by simpa using hre]
  norm_num

def source_registration : Registration arena.{u_1} (type_of% @traceNorm_hermitian_eq_sum_abs.{u_1}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@traceNorm_hermitian_eq_sum_abs.{u_1}, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨rejected, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected_law⟩
    · intro e
      exact nomatch e
  dependence := actual_dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@traceNorm_hermitian_eq_sum_abs.{u_1}) (Realization signature.{u_1}) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.Foundation.FiniteHermitianTraceDuality.HermitianTraceNorm.unit
  realizationName :=
    `Reg.D5.S3.Quantum.Foundation.FiniteHermitianTraceDuality.HermitianTraceNorm.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p M => @traceNorm _ _ _ p.2 p.2 _ M) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Foundation.FiniteHermitianTraceDuality
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg",
        "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end HermitianTraceNorm

end
end Reg.D5.S3.Quantum.Foundation.FiniteHermitianTraceDuality
