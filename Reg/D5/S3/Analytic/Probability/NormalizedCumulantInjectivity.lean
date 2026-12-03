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


private abbrev collisionSignature : Signature where
  Params := ℝ
  State _ := ℝ × ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ × ℝ × ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

private def collisionActual : Realization collisionSignature :=
  realize collisionSignature (fun _ a x => (C3 a x.1 x.2, C4 a x.1 x.2, C5 a x.1 x.2))
    (fun e => nomatch e)

private def collisionIntervention : Realization collisionSignature :=
  realize collisionSignature (fun _ _ x => (x.1, 0, 0)) (fun e => nomatch e)

private abbrev collisionArena : Arena where
  signature := collisionSignature
  Law r := ∀ a : ℝ, a ≠ 0 → ∃ d e delta gamma : ℝ, d - e = 2 ∧
    (r.readout () a (d, delta)).1 = (r.readout () a (e, gamma)).1 ∧
    (r.readout () a (d, delta)).2.1 = (r.readout () a (e, gamma)).2.1 ∧
    (r.readout () a (d, delta)).2.2 = (r.readout () a (e, gamma)).2.2

theorem collision_source_bridge :
    (type_of% @D5.S3.Analytic.Probability.NormalizedCumulantInjectivity.prefix_collision) ↔
      collisionArena.Law collisionActual := Iff.rfl

private theorem collision_actual_law : collisionArena.Law collisionActual :=
  collision_source_bridge.mp prefix_collision

private theorem collision_intervention_fails : ¬ collisionArena.Law collisionIntervention := by
  intro h
  obtain ⟨d, e, delta, gamma, hgap, heq, _, _⟩ := h 1 (by norm_num)
  change d = e at heq
  rw [heq, sub_self] at hgap
  norm_num at hgap

theorem collision_dependence : ObservationalDependence collisionSignature collisionActual := by
  intro _
  refine ⟨1, (0, 0), (1, 0), ?_⟩
  intro h
  have h3 := congrArg Prod.fst h
  norm_num [collisionActual, realize, C3] at h3

def collision_source_registration : Registration collisionArena
    (type_of% @D5.S3.Analytic.Probability.NormalizedCumulantInjectivity.prefix_collision) where
  actual := collisionActual
  bridge := collision_source_bridge
  variation := ⟨collision_actual_law, collisionIntervention, collision_intervention_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    collisionArena.Law collisionActual collisionIntervention collision_intervention_fails
  dependence := collision_dependence

private abbrev scale3Signature : Signature where
  Params := ℝ
  State _ := ℝ × ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

private def scale3Actual : Realization scale3Signature :=
  realize scale3Signature (fun _ a x => C3 a x.1 x.2) (fun e => nomatch e)

private def scale3Constant : Realization scale3Signature :=
  realize scale3Signature (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev scale3Arena : Arena where
  signature := scale3Signature
  Law r := ∀ a d delta s : ℝ,
    r.readout () a (s * d, s ^ 2 * delta) = s ^ 3 * r.readout () a (d, delta)

theorem scale3_source_bridge :
    (type_of% @D5.S3.Analytic.Probability.NormalizedCumulantInjectivity.scale_c3) ↔
      scale3Arena.Law scale3Actual := Iff.rfl

private theorem scale3_constant_fails : ¬ scale3Arena.Law scale3Constant := by
  intro h
  have hh := h 1 0 0 0
  norm_num [scale3Constant, realize] at hh

theorem scale3_dependence : ObservationalDependence scale3Signature scale3Actual := by
  intro _
  refine ⟨1, (0, 0), (1, 0), ?_⟩
  norm_num [scale3Actual, realize, C3]

def scale3_source_registration : Registration scale3Arena
    (type_of% @D5.S3.Analytic.Probability.NormalizedCumulantInjectivity.scale_c3) where
  actual := scale3Actual
  bridge := scale3_source_bridge
  variation := ⟨scale3_source_bridge.mp scale_c3, scale3Constant, scale3_constant_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    scale3Arena.Law scale3Actual scale3Constant scale3_constant_fails
  dependence := scale3_dependence

private abbrev scale4Signature : Signature where
  Params := ℝ
  State _ := ℝ × ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

private def scale4Actual : Realization scale4Signature :=
  realize scale4Signature (fun _ a x => C4 a x.1 x.2) (fun e => nomatch e)

private def scale4Constant : Realization scale4Signature :=
  realize scale4Signature (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev scale4Arena : Arena where
  signature := scale4Signature
  Law r := ∀ a d delta s : ℝ,
    r.readout () a (s * d, s ^ 2 * delta) = s ^ 4 * r.readout () a (d, delta)

theorem scale4_source_bridge :
    (type_of% @D5.S3.Analytic.Probability.NormalizedCumulantInjectivity.scale_c4) ↔
      scale4Arena.Law scale4Actual := Iff.rfl

private theorem scale4_constant_fails : ¬ scale4Arena.Law scale4Constant := by
  intro h
  have hh := h 1 0 0 0
  norm_num [scale4Constant, realize] at hh

theorem scale4_dependence : ObservationalDependence scale4Signature scale4Actual := by
  intro _
  refine ⟨1, (0, 0), (1, 0), ?_⟩
  norm_num [scale4Actual, realize, C4]

def scale4_source_registration : Registration scale4Arena
    (type_of% @D5.S3.Analytic.Probability.NormalizedCumulantInjectivity.scale_c4) where
  actual := scale4Actual
  bridge := scale4_source_bridge
  variation := ⟨scale4_source_bridge.mp scale_c4, scale4Constant, scale4_constant_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    scale4Arena.Law scale4Actual scale4Constant scale4_constant_fails
  dependence := scale4_dependence

private abbrev scale5Signature : Signature where
  Params := ℝ
  State _ := ℝ × ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

private def scale5Actual : Realization scale5Signature :=
  realize scale5Signature (fun _ a x => C5 a x.1 x.2) (fun e => nomatch e)

private def scale5Constant : Realization scale5Signature :=
  realize scale5Signature (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev scale5Arena : Arena where
  signature := scale5Signature
  Law r := ∀ a d delta s : ℝ,
    r.readout () a (s * d, s ^ 2 * delta) = s ^ 5 * r.readout () a (d, delta)

theorem scale5_source_bridge :
    (type_of% @D5.S3.Analytic.Probability.NormalizedCumulantInjectivity.scale_c5) ↔
      scale5Arena.Law scale5Actual := Iff.rfl

private theorem scale5_constant_fails : ¬ scale5Arena.Law scale5Constant := by
  intro h
  have hh := h 1 0 0 0
  norm_num [scale5Constant, realize] at hh

theorem scale5_dependence : ObservationalDependence scale5Signature scale5Actual := by
  intro _
  refine ⟨1, (0, 0), (1, 0), ?_⟩
  norm_num [scale5Actual, realize, C5]

def scale5_source_registration : Registration scale5Arena
    (type_of% @D5.S3.Analytic.Probability.NormalizedCumulantInjectivity.scale_c5) where
  actual := scale5Actual
  bridge := scale5_source_bridge
  variation := ⟨scale5_source_bridge.mp scale_c5, scale5Constant, scale5_constant_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    scale5Arena.Law scale5Actual scale5Constant scale5_constant_fails
  dependence := scale5_dependence

private abbrev scale6Signature : Signature where
  Params := ℝ
  State _ := ℝ × ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

private def scale6Actual : Realization scale6Signature :=
  realize scale6Signature (fun _ a x => C6 a x.1 x.2) (fun e => nomatch e)

private def scale6Constant : Realization scale6Signature :=
  realize scale6Signature (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev scale6Arena : Arena where
  signature := scale6Signature
  Law r := ∀ a d delta s : ℝ,
    r.readout () a (s * d, s ^ 2 * delta) = s ^ 6 * r.readout () a (d, delta)

theorem scale6_source_bridge :
    (type_of% @D5.S3.Analytic.Probability.NormalizedCumulantInjectivity.scale_c6) ↔
      scale6Arena.Law scale6Actual := Iff.rfl

private theorem scale6_constant_fails : ¬ scale6Arena.Law scale6Constant := by
  intro h
  have hh := h 1 0 0 0
  norm_num [scale6Constant, realize] at hh

theorem scale6_dependence : ObservationalDependence scale6Signature scale6Actual := by
  intro _
  refine ⟨1, (0, 0), (1, 0), ?_⟩
  norm_num [scale6Actual, realize, C6]

def scale6_source_registration : Registration scale6Arena
    (type_of% @D5.S3.Analytic.Probability.NormalizedCumulantInjectivity.scale_c6) where
  actual := scale6Actual
  bridge := scale6_source_bridge
  variation := ⟨scale6_source_bridge.mp scale_c6, scale6Constant, scale6_constant_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    scale6Arena.Law scale6Actual scale6Constant scale6_constant_fails
  dependence := scale6_dependence

end Reg.D5.S3.Analytic.Probability.NormalizedCumulantInjectivity

end
