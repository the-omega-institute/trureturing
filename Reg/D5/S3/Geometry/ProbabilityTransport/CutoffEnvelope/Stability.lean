import D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.Stability
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

namespace Reg.D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.Stability

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open _root_.CostTransport.CutoffEnvelope
open _root_.CostTransport.JointCappedCompactDual
open _root_.CostTransport.JointCappedZeroMoments (contactSet gap)
open LeanInformationAudit MeasureTheory Set

set_option autoImplicit false

noncomputable section

private abbrev DistanceSignature : Signature :=
  signature Unit (fun _ => ℝ) (fun _ => Set ℝ → ℝ)

private def actual : Realization DistanceSignature :=
  realize DistanceSignature (fun _ _ x => Metric.infDist x) (fun e => nomatch e)

private def rejected : Realization DistanceSignature :=
  realize DistanceSignature (fun _ _ x A => Metric.infDist x A + 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := DistanceSignature
  Law O := ∀ {K : Set ℝ} (_ : IsCompact K)
    {F : ℝ → ℝ} (_ : ContinuousOn F K) (C : FiniteMeasure ℝ)
    (_ : ∀ᵐ x ∂(C : Measure ℝ), x ∈ K) {B b top τ η : ℝ}
    (_ : top ∈ K) (_ : IsMaxOn (fun x => F x - b * x) K top)
    (_ : 0 ≤ τ) (_ : 0 < η)
    (_ : (C : Measure ℝ).real {x | τ < gap F b top x} ≤ B)
    (_ : τ = 0 ∨ B ≤ (C : Measure ℝ).real {x | τ ≤ gap F b top x})
    (p n : FiniteMeasure ℝ) (_ : Feasible K C (2 * B) p n),
    let d := gap F b top
    let m := if τ = 0 then min B (C.mass : ℝ) else B
    let v := B * τ + ∫ x, max (d x - τ) 0 ∂(C : Measure ℝ)
    let δ := v - (readoutDifference F p n - b * momentDefect p n)
    ∃ l u : ℝ, IsLeast (contactSet K F b top) l ∧ IsGreatest (contactSet K F b top) u ∧
      let ω := sSup ((fun x : ℝ => Metric.infDist x (Icc l u)) '' {x ∈ K | d x < η})
      O.readout () () (momentDefect p n) (activeDefects K F C B b v) ≤
        m * ω + Metric.diam K *
          (min m (max ((C : Measure ℝ).real {x | 0 < τ - d x ∧ τ - d x < η})
            ((C : Measure ℝ).real {x | 0 < d x - τ ∧ d x - τ < η})) + δ / η)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  let K : Set ℝ := {0}
  let F : ℝ → ℝ := fun _ => 0
  have hK : IsCompact K := isCompact_singleton
  have htop : IsMaxOn (fun x => F x - 0 * x) K 0 := by
    intro x hx
    simp [F]
  have hpair : Feasible K 0 (2 * 0) 0 0 := by
    simp [Feasible, FiniteMeasure.toMeasure_zero]
  obtain ⟨l, u, _, _, h⟩ :=
    law (K := K) hK (F := F) continuousOn_const 0
      (by simp [FiniteMeasure.toMeasure_zero]) (B := 0) (b := 0) (top := 0) (τ := 0) (η := 1)
      (mem_singleton _) htop le_rfl zero_lt_one
      (by simp [FiniteMeasure.toMeasure_zero]) (Or.inl rfl) 0 0 hpair
  have hdist : Metric.infDist (momentDefect 0 0)
      (activeDefects K F 0 0 0 0) + 1 ≤ 0 := by
    simpa [K, rejected, realize, FiniteMeasure.toMeasure_zero] using h
  linarith [Metric.infDist_nonneg (x := momentDefect 0 0)
    (s := activeDefects K F 0 0 0 0)]

private theorem dependence : ObservationalDependence DistanceSignature actual := by
  intro role
  refine ⟨(), 0, 1, fun h => ?_⟩
  have heq := congrFun h ({0} : Set ℝ)
  change Metric.infDist (0 : ℝ) {0} = Metric.infDist (1 : ℝ) {0} at heq
  norm_num [Metric.infDist_singleton, Real.dist_eq] at heq

def family : Registration arena (type_of% @qualifying_cutoff_moment_stability) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@qualifying_cutoff_moment_stability, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence


def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@qualifying_cutoff_moment_stability) (Realization DistanceSignature) Unit Unit where
  unitName := `CostTransport.CutoffEnvelope.qualifying_cutoff_moment_stability.audit
  realizationName := `Reg.D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.Stability.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize DistanceSignature (fun _ _ x => Metric.infDist x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.Stability
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "arg", "body", "arg",
        "body", "arg", "arg", "body", "fn", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.Stability
