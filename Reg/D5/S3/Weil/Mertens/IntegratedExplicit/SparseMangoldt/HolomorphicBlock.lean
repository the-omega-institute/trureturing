import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Weil.Mertens.IntegratedExplicit.SparseMangoldt.HolomorphicBlock
import Reg.Support.SingleDependentReadout

/-! The selected readout is the norm in the closed-disk estimate. -/

set_option autoImplicit false

noncomputable section

namespace Reg.D5.S3.Weil.Mertens.IntegratedExplicit.SparseMangoldt.HolomorphicBlock

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Weil.Mertens.IntegratedExplicit.SparseMangoldt.HolomorphicBlock
open _root_.D5.S3.Weil.Mertens.IntegratedExplicit.SparseMangoldtSamples
open LeanInformationAudit Metric Set

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℂ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ z => ‖z‖) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 654) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ j : ℕ,
    EqOn (fun t : ℝ => centeredBlock j t)
      (fun t => (centered ((2 : ℝ) ^ j * t) : ℂ)) (Ioi 0) ∧
    DifferentiableOn ℂ (centeredBlock j) {z : ℂ | 0 < z.re} ∧
    ∀ z ∈ closedBall ((3 / 2 : ℝ) : ℂ) 1,
      R.readout () () (centeredBlock j z) ≤ 653 * (2 : ℝ) ^ j * (j + 1)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hbad := (h 0).2.2 ((3 / 2 : ℝ) : ℂ) (mem_closedBall_self (by norm_num))
  norm_num [rejected, realize] at hbad

def family : Registration arena (type_of% centeredBlock_spec) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨centeredBlock_spec, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    intro i
    refine ⟨(), (0 : ℂ), (1 : ℂ), ?_⟩
    change ‖(0 : ℂ)‖ ≠ ‖(1 : ℂ)‖
    simp

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    centeredBlock_spec (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Weil.Mertens.IntegratedExplicit.SparseMangoldt.HolomorphicBlock.centeredBlock_spec.audit
  realizationName :=
    `Reg.D5.S3.Weil.Mertens.IntegratedExplicit.SparseMangoldt.HolomorphicBlock.family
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
    owner := `D5.S3.Weil.Mertens.IntegratedExplicit.SparseMangoldt.HolomorphicBlock
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "arg", "body", "body", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Weil.Mertens.IntegratedExplicit.SparseMangoldt.HolomorphicBlock
