import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Weil.Mertens.IntegratedExplicit.SparseMangoldt.UniformBlockError
import Reg.Support.SingleDependentReadout

/-! The readout is the norm of the difference of the actual quadrature and the block integral. -/

set_option autoImplicit false

noncomputable section

namespace Reg.D5.S3.Weil.Mertens.IntegratedExplicit.SparseMangoldt.UniformBlockError

open _root_.D5.S3.Analytic.FejerFirstQuadrature
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Weil.Mertens.IntegratedExplicit.SparseMangoldtSamples
open _root_.D5.S3.Weil.Mertens.IntegratedExplicit.SparseMangoldt.UniformBlockError
open LeanInformationAudit
open scoped BigOperators Interval

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℂ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ z => ‖z‖) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => uniformBlockConstant 0 * 2 + 1) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ (A : ℝ) (j : ℕ), 1 ≤ j → ∀ s : ℂ, ‖s‖ ≤ A →
    R.readout () () ((∑ i : Fin (j + 1), (weight i : ℂ) * sampleIntegrand j s i) -
      ∫ t in (1 : ℝ)..2, blockIntegrand j s t) ≤ uniformBlockConstant A * (j + 1)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hbad := h 0 1 (by decide) 0 (by simp)
  simp only [Nat.cast_one] at hbad
  change uniformBlockConstant 0 * 2 + 1 ≤ uniformBlockConstant 0 * ((1 : ℝ) + 1) at hbad
  linarith

def family : Registration arena (type_of% sparse_mangoldt_uniform_block_error) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨sparse_mangoldt_uniform_block_error, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    intro i
    refine ⟨(), (0 : ℂ), (1 : ℂ), ?_⟩
    change ‖(0 : ℂ)‖ ≠ ‖(1 : ℂ)‖
    simp

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    sparse_mangoldt_uniform_block_error (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Weil.Mertens.IntegratedExplicit.SparseMangoldt.UniformBlockError.sparse_mangoldt_uniform_block_error.audit
  realizationName :=
    `Reg.D5.S3.Weil.Mertens.IntegratedExplicit.SparseMangoldt.UniformBlockError.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ z => ‖z‖) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Weil.Mertens.IntegratedExplicit.SparseMangoldt.UniformBlockError
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Weil.Mertens.IntegratedExplicit.SparseMangoldt.UniformBlockError
