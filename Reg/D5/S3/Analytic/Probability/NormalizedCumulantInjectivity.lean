import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Analytic.Probability.NormalizedCumulantInjectivity
import Reg.Support.DependentFamily
import Reg.Support.SingleDependentReadout

/-! # Source realization for normalized cumulant injectivity -/

open _root_.D5.S3.Analytic.Probability.NormalizedCumulantInjectivity
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

set_option autoImplicit false

noncomputable section
namespace Reg.D5.S3.Analytic.Probability.NormalizedCumulantInjectivity

private abbrev signature : Signature where
  Params := ℝ
  State _ := ℝ × ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ × ℝ × ℝ × ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature :=
  realize signature (fun _ a x => Phi a x) (fun e => nomatch e)

private def constant : Realization signature :=
  realize signature (fun _ _ _ => (0, 0, 0, 0)) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law r := ∀ a : ℝ, Function.Injective (r.readout () a) ↔ a ≠ 0

theorem source_bridge :
    (type_of% @D5.S3.Analytic.Probability.NormalizedCumulantInjectivity.phi_injective_iff) ↔
      arena.Law actual := Iff.rfl

theorem actual_law : arena.Law actual := by
  apply source_bridge.mp
  exact phi_injective_iff

private theorem constant_fails : ¬ arena.Law constant := by
  intro h
  have hi := (h 1).mpr (by norm_num : (1 : ℝ) ≠ 0)
  have hp : ((0, 0) : ℝ × ℝ) = (0, 1) := hi rfl
  have hs := congrArg Prod.snd hp
  norm_num at hs

theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨0, (0, 0), (0, 1), ?_⟩
  intro h
  have h4 := congrArg (fun v : ℝ × ℝ × ℝ × ℝ => v.2.1) h
  norm_num [actual, realize, Phi, C4] at h4

def source_registration : Registration arena
    (type_of% @D5.S3.Analytic.Probability.NormalizedCumulantInjectivity.phi_injective_iff) where
  actual := actual
  bridge := source_bridge
  variation := ⟨actual_law, constant, constant_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual constant constant_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@D5.S3.Analytic.Probability.NormalizedCumulantInjectivity.phi_injective_iff)
    (Realization signature) Unit Unit := {
  unitName := `Reg.D5.S3.Analytic.Probability.NormalizedCumulantInjectivity.unit
  realizationName :=
    `Reg.D5.S3.Analytic.Probability.NormalizedCumulantInjectivity.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ a x => Phi a x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Probability.NormalizedCumulantInjectivity
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end Reg.D5.S3.Analytic.Probability.NormalizedCumulantInjectivity

end
