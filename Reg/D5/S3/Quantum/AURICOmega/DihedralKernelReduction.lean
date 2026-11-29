import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Quantum.AURICOmega.DihedralKernelReduction

/-! Source-bound first reading of the unrestricted integer profile. -/

namespace Reg.D5.S3.Quantum.AURICOmega.DihedralKernelReduction

open _root_.D5.S3.Quantum.AURICOmega.CoordinateInterchangeKernel
open _root_.D5.S3.Quantum.AURICOmega.DihedralKernelReduction
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

set_option autoImplicit false

noncomputable section

private def constantKernel (G : Type*) : G → G → ℝ := fun _ _ => 1

private theorem constant_isKernel (G : Type*) [Group G] : IsKernel (constantKernel G) where
  normalized := by simp [constantKernel]
  nonneg := by simp [constantKernel]
  symmetric := by simp [constantKernel]
  left := by simp [constantKernel]
  right := by simp [constantKernel]
  psd := by
    intro n x c
    simp only [constantKernel, mul_one, ← Finset.mul_sum, ← Finset.sum_mul]
    exact mul_self_nonneg _

private theorem constant_attainable : Attainable 1 0 := by
  refine ⟨Unit, inferInstance, constantKernel Unit, 1, 1, constant_isKernel Unit, rfl, ?_⟩
  norm_num [discrepancy, constantKernel]

namespace IntegerProfile

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit
    (fun _ => Cyclic 0 → ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ F => F (Multiplicative.ofAdd 1)) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 2) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ t J : ℝ, Attainable t J ↔ ∃ F : Cyclic 0 → ℝ, IsProfile F ∧
      R.readout () () F = t ∧
      1 - F (Multiplicative.ofAdd (2 : ZMod 0)) = J

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨_F, _, hRead, _⟩ := (h 1 0).mp constant_attainable
  change (2 : ℝ) = 1 at hRead
  norm_num [overlap, discrepancy, constantKernel] at hRead

def family : Registration arena (type_of% @attainable_iff_profile) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@attainable_iff_profile, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro _
    refine ⟨(), fun _ => 1, fun _ => 0, ?_⟩
    norm_num [actual, realize, discrepancy, constantKernel]

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@attainable_iff_profile) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.AURICOmega.DihedralKernelReduction.IntegerProfile.unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.DihedralKernelReduction.IntegerProfile.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ F => F (Multiplicative.ofAdd 1)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.DihedralKernelReduction
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "arg", "body", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end IntegerProfile

end
end Reg.D5.S3.Quantum.AURICOmega.DihedralKernelReduction
