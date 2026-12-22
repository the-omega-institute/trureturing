import D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.SquareRoot
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

namespace Reg.D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.SquareRoot

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open _root_.CostTransport.CutoffEnvelope
open _root_.CostTransport.JointCappedCompactDual
open _root_.CostTransport.JointCappedZeroMoments (contactSet gap)
open LeanInformationAudit MeasureTheory Set

set_option autoImplicit false

noncomputable section

namespace MassCost

universe u

private abbrev PowerSignature : Signature :=
  signature Unit (fun _ => ℝ) (fun _ => ℕ → ℝ)

private def actual : Realization PowerSignature :=
  realize PowerSignature (fun _ _ x n => x ^ n) (fun e => nomatch e)

private def rejected : Realization PowerSignature :=
  realize PowerSignature (fun _ _ x n => x ^ n + 2) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := PowerSignature
  Law O := ∀ {X : Type u} [MeasurableSpace X]
    (M : Measure X) [IsFiniteMeasure M] {f : X → ℝ}
    (_ : Integrable f M)
    (_ : ∀ᵐ x ∂M, 0 < f x) {L : ℝ}
    (_ : ∀ s > 0, M.real {x | 0 < f x ∧ f x < s} ≤ L * s),
    @LE.le ℝ _ (O.readout () () (M.real univ) 2) (2 * L * ∫ x, f x ∂M)

/-- A unit atom with constant cost one gives a cost budget of two. -/
private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro law
  let M : Measure (ULift.{u} ℝ) := Measure.dirac (ULift.up 0)
  let f : ULift.{u} ℝ → ℝ := fun _ => 1
  have hpos : ∀ᵐ x ∂M, 0 < f x :=
    Filter.Eventually.of_forall fun _ => zero_lt_one
  have hband : ∀ s > 0, M.real {x | 0 < f x ∧ f x < s} ≤ 1 * s := by
    intro s hs
    by_cases h : 1 < s
    · simpa [M, f, h, measureReal_def] using h.le
    · simpa [f, h] using hs.le
  have h := law M (f := f) (integrable_const _) hpos (L := 1) hband
  have hmass : M.real univ = 1 := by simp [M, measureReal_def]
  have hcost : (∫ x, f x ∂M) = 1 := by simp [M, f, integral_const, measureReal_def]
  change (M.real univ) ^ (2 : ℕ) + 2 ≤ 2 * 1 * ∫ x, f x ∂M at h
  rw [hmass, hcost] at h
  norm_num at h

private theorem dependence : ObservationalDependence PowerSignature actual := by
  intro _
  refine ⟨(), 0, 1, fun h => ?_⟩
  have heq := congrFun h (2 : ℕ)
  change (0 : ℝ) ^ (2 : ℕ) = 1 ^ (2 : ℕ) at heq
  norm_num at heq

def family : Registration arena.{u} (type_of% @mass_sq_le_two_mul_integral_of_punctured_band.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@mass_sq_le_two_mul_integral_of_punctured_band.{u}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.{u}.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mass_sq_le_two_mul_integral_of_punctured_band.{u}) (Realization PowerSignature) Unit Unit where
  unitName := `CostTransport.CutoffEnvelope.mass_sq_le_two_mul_integral_of_punctured_band.audit
  realizationName := `Reg.D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.SquareRoot.MassCost.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena.{u} ⟨family.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize PowerSignature (fun _ _ x n => x ^ n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.SquareRoot
    definition := none
    coordinates := #[]
    readouts := #[{
      -- The real power operator in the conclusion, with its base as state.
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end MassCost

namespace CutoffMoment

private abbrev DistanceSignature : Signature :=
  signature Unit (fun _ => ℝ) (fun _ => Set ℝ → ℝ)

private def actual : Realization DistanceSignature :=
  realize DistanceSignature (fun _ _ x => Metric.infDist x) (fun e => nomatch e)

private def rejected : Realization DistanceSignature :=
  realize DistanceSignature (fun _ _ x S => Metric.infDist x S + 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := DistanceSignature
  Law O := ∀ {K : Set ℝ} (_ : IsCompact K)
    {F : ℝ → ℝ} (_ : ContinuousOn F K) (C : FiniteMeasure ℝ)
    (_ : ∀ᵐ x ∂(C : Measure ℝ), x ∈ K) {B b top τ A L l u : ℝ}
    (_ : top ∈ K) (_ : IsMaxOn (fun x => F x - b * x) K top)
    (_ : 0 ≤ τ)
    (_ : (C : Measure ℝ).real {x | τ < gap F b top x} ≤ B)
    (_ : τ = 0 ∨ B ≤ (C : Measure ℝ).real {x | τ ≤ gap F b top x})
    (_ : IsLeast (contactSet K F b top) l) (_ : IsGreatest (contactSet K F b top) u)
    (_ : ∀ x ∈ K, Metric.infDist x (Icc l u)^2 ≤ A * gap F b top x)
    (_ : ∀ s > 0,
      max ((C : Measure ℝ).real {x | 0 < τ - gap F b top x ∧ τ - gap F b top x < s})
          ((C : Measure ℝ).real {x | 0 < gap F b top x - τ ∧ gap F b top x - τ < s}) ≤ L*s)
    (p n : FiniteMeasure ℝ) (_ : Feasible K C (2 * B) p n),
    let d := gap F b top
    let m := if τ = 0 then min B (C.mass : ℝ) else B
    let v := B * τ + ∫ x, max (d x - τ) 0 ∂(C : Measure ℝ)
    let δ := v - (readoutDifference F p n - b * momentDefect p n)
    let D := Metric.diam K
    ∃ r : FiniteMeasure ℝ, (r : Measure ℝ) ≤ (C : Measure ℝ) - (n : Measure ℝ) ∧
      Feasible K C (2*B) (p+r) (n+r) ∧
      ((p+r).mass : ℝ) = m ∧ ((n+r).mass : ℝ) = m ∧
      momentDefect (p+r) (n+r) = momentDefect p n ∧
      readoutDifference F (p+r) (n+r) = readoutDifference F p n ∧
      let P := ((p+r : FiniteMeasure ℝ) : Measure ℝ)
      let N := ((n+r : FiniteMeasure ℝ) : Measure ℝ)
      let δP := ∫ x, d x ∂P
      let δlo := ∫ x, max (τ - d x) 0 ∂N
      let δhi := ∫ x, max (d x - τ) 0 ∂((C : Measure ℝ) - N)
      let δN := δlo + δhi
      0 ≤ δP ∧ 0 ≤ δN ∧ δ = δP + δN ∧
      (O.readout () () (momentDefect p n) (activeDefects K F C B b v) : ℝ) ≤
        Real.sqrt (m * A * δP) + D * Real.sqrt (2 * L * max δlo δhi) ∧
      Real.sqrt (m * A * δP) + D * Real.sqrt (2 * L * max δlo δhi) ≤
        Real.sqrt (m * A * δP) + D * Real.sqrt (2 * L * δN) ∧
      Real.sqrt (m * A * δP) + D * Real.sqrt (2 * L * δN) ≤
        Real.sqrt ((m * A + 2 * L * D ^ 2) * δ)

/-- On a singleton with zero measures, both cutoff penalties vanish for every padding. -/
private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  let K : Set ℝ := {0}
  let F : ℝ → ℝ := fun _ => 0
  have hK : IsCompact K := isCompact_singleton
  have htop : IsMaxOn (fun x => F x - 0 * x) K 0 := by
    intro x hx
    simp [F]
  have hcontacts : contactSet K F 0 0 = {0} := by
    ext x
    simp [contactSet, gap, K, F]
  have hl : IsLeast (contactSet K F 0 0) 0 := hcontacts ▸ isLeast_singleton
  have hu : IsGreatest (contactSet K F 0 0) 0 := hcontacts ▸ isGreatest_singleton
  have hgrowth : ∀ x ∈ K, Metric.infDist x (Icc (0 : ℝ) 0)^2 ≤ 0 * gap F 0 0 x := by
    intro x hx
    have hx' : x = 0 := hx
    simp [hx', Icc_self, Metric.infDist_singleton]
  have hpair : Feasible K 0 (2 * 0) 0 0 := by
    simp [Feasible, FiniteMeasure.toMeasure_zero]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hdist, _⟩ :=
    law hK (F := F) continuousOn_const 0
      (by simp [FiniteMeasure.toMeasure_zero])
      (B := 0) (b := 0) (top := 0) (τ := 0) (A := 0) (L := 0) (l := 0) (u := 0)
      (mem_singleton _) htop le_rfl (by simp [FiniteMeasure.toMeasure_zero]) (Or.inl rfl)
      hl hu hgrowth (by simp [FiniteMeasure.toMeasure_zero]) 0 0 hpair
  have hfalse : Metric.infDist (momentDefect 0 0) (activeDefects K F 0 0 0 0) + 1 ≤ 0 := by
    simpa [K, rejected, realize, FiniteMeasure.toMeasure_zero] using hdist
  linarith [Metric.infDist_nonneg (x := momentDefect 0 0) (s := activeDefects K F 0 0 0 0)]

private theorem dependence : ObservationalDependence DistanceSignature actual := by
  intro _
  refine ⟨(), 0, 1, fun h => ?_⟩
  have heq := congrFun h ({0} : Set ℝ)
  change Metric.infDist (0 : ℝ) {0} = Metric.infDist (1 : ℝ) {0} at heq
  norm_num [Metric.infDist_singleton, Real.dist_eq] at heq

def family : Registration arena (type_of% @qualifying_cutoff_moment_stability_sqrt) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@qualifying_cutoff_moment_stability_sqrt, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@qualifying_cutoff_moment_stability_sqrt) (Realization DistanceSignature) Unit Unit where
  unitName := `CostTransport.CutoffEnvelope.qualifying_cutoff_moment_stability_sqrt.audit
  realizationName := `Reg.D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.SquareRoot.CutoffMoment.family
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
    owner := `D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.SquareRoot
    definition := none
    coordinates := #[]
    readouts := #[{
      -- The partial distance application in the conclusion, with the active set fixed.
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "arg", "body", "arg", "arg", "arg",
        "arg", "arg", "arg", "body", "body", "body", "body", "body", "body",
        "arg", "arg", "arg", "fn", "arg", "fn", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end CutoffMoment

end
end Reg.D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.SquareRoot
