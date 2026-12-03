import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Analytic.Probability.NormalizedCumulantPrefixObstruction
import Reg.Support.DependentFamily
import Reg.Support.SingleDependentReadout

open _root_.D5.S3.Analytic.Probability.NormalizedCumulantInjectivity
open _root_.D5.S3.Analytic.Probability.NormalizedCumulantPrefixObstruction
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

set_option autoImplicit false

noncomputable section
namespace Reg.D5.S3.Analytic.Probability.NormalizedCumulantPrefixObstruction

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

theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨0, (0, 0), (0, 1), ?_⟩
  intro h
  have h4 := congrArg (fun v : ℝ × ℝ × ℝ × ℝ => v.2.1) h
  norm_num [actual, realize, Phi, C4] at h4

private abbrev prefixArena : Arena where
  signature := signature
  Law r := ∀ a : ℝ, a ≠ 0 → ∀ rho : ℝ, 0 < rho →
    ∀ alpha : ℝ, (1 / 6 : ℝ) < alpha → ∀ C : ℝ, 0 < C →
    ∃ d e delta gamma : ℝ,
      |d| < rho ∧ |e| < rho ∧ |delta| < rho ∧ |gamma| < rho ∧ d ≠ e ∧
      (r.readout () a (d, delta)).1 = (r.readout () a (e, gamma)).1 ∧
      (r.readout () a (d, delta)).2.1 = (r.readout () a (e, gamma)).2.1 ∧
      (r.readout () a (d, delta)).2.2.1 = (r.readout () a (e, gamma)).2.2.1 ∧
      0 < |(r.readout () a (d, delta)).2.2.2 - (r.readout () a (e, gamma)).2.2.2| ∧
      C * Real.rpow
        |(r.readout () a (d, delta)).2.2.2 - (r.readout () a (e, gamma)).2.2.2| alpha
          < |d - e|

theorem prefix_source_bridge :
    (type_of% @D5.S3.Analytic.Probability.NormalizedCumulantPrefixObstruction.prefix_sixth_order_obstruction) ↔
      prefixArena.Law actual := Iff.rfl

private theorem prefix_actual_law : prefixArena.Law actual :=
  prefix_source_bridge.mp prefix_sixth_order_obstruction

private theorem prefix_constant_fails : ¬ prefixArena.Law constant := by
  intro h
  obtain ⟨d, e, delta, gamma, _, _, _, _, _, _, _, _, hpositive, _⟩ :=
    h 1 (by norm_num) 1 (by norm_num) 1 (by norm_num) 1 (by norm_num)
  change (0 : ℝ) < |0 - 0| at hpositive
  norm_num at hpositive

def prefix_source_registration : Registration prefixArena
    (type_of% @D5.S3.Analytic.Probability.NormalizedCumulantPrefixObstruction.prefix_sixth_order_obstruction) where
  actual := actual
  bridge := prefix_source_bridge
  variation := ⟨prefix_actual_law, constant, prefix_constant_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    prefixArena.Law actual constant prefix_constant_fails
  dependence := dependence


end Reg.D5.S3.Analytic.Probability.NormalizedCumulantPrefixObstruction

end
