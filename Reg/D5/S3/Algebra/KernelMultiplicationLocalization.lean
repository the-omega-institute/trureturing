import D5.S3.Algebra.KernelMultiplicationLocalization
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The endomorphism-value observation in the mixed-prime scalar theorem. -/

namespace Reg.D5.S3.Algebra.KernelMultiplicationLocalization

open _root_.D5.S3.Algebra.KernelMultiplicationLocalization
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

noncomputable section

private abbrev sig := signature (mixedModule →ₗ[ℤ] mixedModule)
  (fun _ => mixedModule) (fun _ => ℚ × ℚ)

private def actual : Realization sig :=
  realize sig (fun _ f v => (f v).val) (fun e => nomatch e)

private def erased : Realization sig :=
  realize sig (fun _ _ _ => (1, 0)) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ f : mixedModule →ₗ[ℤ] mixedModule,
    ∃ c : ℚ, ∀ v : mixedModule, R.readout () f v = c • v.val

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  obtain ⟨c, hc⟩ := h LinearMap.id
  have hv := congrArg Prod.fst (hc 0)
  change (1 : ℚ) = (c • (0 : mixedModule).val).1 at hv
  simp at hv

private def witness : mixedModule :=
  ⟨(1,0), (denomRing 10).one_mem, (denomRing 15).zero_mem,
    by simp⟩

private theorem dependence : ObservationalDependence sig actual := by
  intro i
  cases i
  refine ⟨LinearMap.id, witness, 0, ?_⟩
  change witness.val ≠ (0 : mixedModule).val
  intro h
  have he := congrArg Prod.fst h
  norm_num [witness] at he

def source : Registration arena (type_of% mixedModule_scalar) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨mixedModule_scalar, erased, erased_fails⟩
  sensitivity := sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    mixedModule_scalar (Realization sig) Unit Unit where
  unitName := `D5.S3.Algebra.KernelMultiplicationLocalization.mixedModule_scalar.__information_unit
  realizationName := `Reg.D5.S3.Algebra.KernelMultiplicationLocalization.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ f v => (f v).val) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.KernelMultiplicationLocalization
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "arg", "body", "body", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Algebra.KernelMultiplicationLocalization
