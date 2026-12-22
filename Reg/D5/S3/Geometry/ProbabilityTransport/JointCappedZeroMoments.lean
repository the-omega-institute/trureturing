import D5.S3.Geometry.ProbabilityTransport.JointCappedZeroMoments
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Source-bound audits of saturation and first-moment matching at cutoff zero. -/

namespace Reg.D5.S3.Geometry.ProbabilityTransport.JointCappedZeroMoments

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open _root_.CostTransport.JointCappedCompactDual
open _root_.CostTransport.JointCappedPlateauMoments
open _root_.CostTransport.JointCappedZeroMoments
open LeanInformationAudit MeasureTheory Set

set_option autoImplicit false

noncomputable section

private abbrev sampleK : Set ℝ := {0}

private theorem sample_max : IsMaxOn (fun x : ℝ => (0 : ℝ) - 0 * x) sampleK 0 := by
  intro x _
  simp

private theorem sample_attains :
    ZeroAttains sampleK (fun _ => 0) 0 0 0 0 0 0 := by
  simp [ZeroAttains, Feasible, momentDefect, readoutDifference, zeroCertificate,
    FiniteMeasure.toMeasure_zero]

namespace EqualityReadout

private abbrev EqualitySignature : Signature :=
  signature Unit (fun _ => ℝ) (fun _ => ℝ → Prop)

private def actual : Realization EqualitySignature :=
  realize EqualitySignature (fun _ _ x y => x = y) (fun e => nomatch e)

private def rejected : Realization EqualitySignature :=
  realize EqualitySignature (fun _ _ x y => x < y) (fun e => nomatch e)

private theorem dependence : ObservationalDependence EqualitySignature actual := by
  intro i
  refine ⟨(), 0, 1, fun h => ?_⟩
  have heq : (0 : ℝ) = 0 ↔ (1 : ℝ) = 0 := Iff.of_eq (congrFun h 0)
  exact one_ne_zero (heq.mp rfl)

end EqualityReadout

namespace CommonPadding

open EqualityReadout

private abbrev arena : Arena where
  signature := EqualitySignature
  Law O := ∀ {K : Set ℝ} (_ : IsCompact K)
    {F : ℝ → ℝ} (_ : ContinuousOn F K) {C p n : FiniteMeasure ℝ}
    (_ : ∀ᵐ x ∂(C : Measure ℝ), x ∈ K) {B b top : ℝ}
    (_ : IsMaxOn (fun x => F x - b * x) K top)
    (_ : ZeroAttains K F C B b top p n),
    let m := min B (C.mass : ℝ)
    let T := contactSet K F b top
    ∃ P : FiniteMeasure ℝ, (P : Measure ℝ) ≤ (C : Measure ℝ) - (n : Measure ℝ) ∧
      ZeroAttains K F C B b top (p + P) (n + P) ∧
      O.readout () () ((p + P).mass : ℝ) m ∧ ((n + P).mass : ℝ) = m ∧
      (∀ᵐ x ∂(P : Measure ℝ), x ∈ T) ∧
      (∀ᵐ x ∂((p + P : FiniteMeasure ℝ) : Measure ℝ), x ∈ T) ∧
      (∀ᵐ x ∂((n + P : FiniteMeasure ℝ) : Measure ℝ), x ∈ K) ∧
      (∀ᵐ x ∂((C : Measure ℝ) - ((n + P : FiniteMeasure ℝ) : Measure ℝ)), x ∈ T)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  obtain ⟨P, _, _, hmass, _⟩ := law (C := 0) isCompact_singleton continuousOn_const
    (by simp [FiniteMeasure.toMeasure_zero]) sample_max sample_attains
  change (((0 : FiniteMeasure ℝ) + P).mass : ℝ) <
    min 0 ((0 : FiniteMeasure ℝ).mass : ℝ) at hmass
  exact (not_lt_of_ge (NNReal.coe_nonneg P.mass)) (by simpa using hmass)

def family : Registration arena (type_of% @zero_cutoff_common_padding) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@zero_cutoff_common_padding, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@zero_cutoff_common_padding) (Realization EqualitySignature) Unit Unit where
  unitName := `CostTransport.JointCappedZeroMoments.zero_cutoff_common_padding.audit
  realizationName :=
    `Reg.D5.S3.Geometry.ProbabilityTransport.JointCappedZeroMoments.CommonPadding.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize EqualitySignature (fun _ _ x y => x = y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.JointCappedZeroMoments
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "arg", "body", "arg", "arg", "fn", "arg",
        "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end CommonPadding

namespace MomentIntersection

private abbrev IntervalSignature : Signature :=
  signature Unit (fun _ => ℝ) (fun _ => ℝ → Set ℝ)

private def actual : Realization IntervalSignature :=
  realize IntervalSignature (fun _ _ lo hi => Icc lo hi) (fun e => nomatch e)

private def rejected : Realization IntervalSignature :=
  realize IntervalSignature (fun _ _ lo hi => Ioo lo hi) (fun e => nomatch e)

private theorem dependence : ObservationalDependence IntervalSignature actual := by
  intro i
  refine ⟨(), 0, 1, fun h => ?_⟩
  have hz : (0 : ℝ) ∈ Icc 0 1 := by norm_num
  have heq : Icc (0 : ℝ) 1 = Icc 1 1 := congrFun h 1
  rw [heq] at hz
  norm_num at hz

private abbrev arena : Arena where
  signature := IntervalSignature
  Law O := ∀ {K : Set ℝ} (_ : IsCompact K)
    {F : ℝ → ℝ} (_ : ContinuousOn F K) {C : FiniteMeasure ℝ}
    (_ : ∀ᵐ x ∂(C : Measure ℝ), x ∈ K) {B b top : ℝ}
    (_ : top ∈ K) (_ : IsMaxOn (fun x => F x - b * x) K top)
    (_ : (C : Measure ℝ).real {x | 0 < gap F b top x} ≤ B),
    let m := min B (C.mass : ℝ)
    let T := contactSet K F b top
    let A := (C : Measure ℝ).restrict {x | 0 < gap F b top x}
    let D := (C : Measure ℝ).restrict {x | gap F b top x = 0}
    let r := m - A.real univ
    let s := ∫ x, x ∂A
    ∃ l u lo hi : ℝ, IsLeast T l ∧ IsGreatest T u ∧ lo ≤ hi ∧
      AttainableIntegral D (fun x => x) r = Icc lo hi ∧
      IsGreatest {z | ∃ p n : FiniteMeasure ℝ, Feasible K C (2 * B) p n ∧
        readoutDifference F p n - b * momentDefect p n = z} (zeroCertificate F C b top) ∧
      let overlap := (O.readout () () (m * l) (m * u) ∩ Icc (s + lo) (s + hi)).Nonempty
      ((∃ p n : FiniteMeasure ℝ, ZeroAttains K F C B b top p n) ↔ overlap) ∧
      (overlap → ∃ p n : FiniteMeasure ℝ, ZeroAttains K F C B b top p n ∧
        (p.mass : ℝ) = m ∧ (n.mass : ℝ) = m)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  obtain ⟨l, u, lo, hi, _, _, _, _, _, hiff, _⟩ :=
    law (C := 0) (B := 0) isCompact_singleton continuousOn_const
      (by simp [FiniteMeasure.toMeasure_zero]) (mem_singleton _) sample_max
      (by simp [FiniteMeasure.toMeasure_zero])
  obtain ⟨z, hz, _⟩ := hiff.mp ⟨0, 0, sample_attains⟩
  change z ∈ Ioo (min 0 ((0 : FiniteMeasure ℝ).mass : ℝ) * l)
    (min 0 ((0 : FiniteMeasure ℝ).mass : ℝ) * u) at hz
  simp at hz

def family : Registration arena (type_of% @zero_cutoff_moment_intersection) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@zero_cutoff_moment_intersection, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@zero_cutoff_moment_intersection) (Realization IntervalSignature) Unit Unit where
  unitName := `CostTransport.JointCappedZeroMoments.zero_cutoff_moment_intersection.audit
  realizationName :=
    `Reg.D5.S3.Geometry.ProbabilityTransport.JointCappedZeroMoments.MomentIntersection.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize IntervalSignature (fun _ _ lo hi => Icc lo hi) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.JointCappedZeroMoments
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "arg", "body",
        "arg", "body", "arg", "body", "arg", "body", "arg", "arg", "arg", "arg",
        "arg", "value", "arg", "fn", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end MomentIntersection

namespace Singleton

open EqualityReadout

private abbrev arena : Arena where
  signature := EqualitySignature
  Law O := ∀ {K : Set ℝ} (_ : IsCompact K)
    {F : ℝ → ℝ} (_ : ContinuousOn F K) {C : FiniteMeasure ℝ}
    (_ : ∀ᵐ x ∂(C : Measure ℝ), x ∈ K) {B b top : ℝ}
    (_ : IsMaxOn (fun x => F x - b * x) K top)
    (_ : (C : Measure ℝ).real {x | 0 < gap F b top x} ≤ B)
    (_ : contactSet K F b top = {top}),
    let A := (C : Measure ℝ).restrict {x | 0 < gap F b top x}
    (∃ p n : FiniteMeasure ℝ, ZeroAttains K F C B b top p n) ↔
      O.readout () () (∫ x, x ∂A) (A.real univ * top)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  have hiff := law (C := 0) (B := 0) isCompact_singleton continuousOn_const
    (by simp [FiniteMeasure.toMeasure_zero]) sample_max
    (by simp [FiniteMeasure.toMeasure_zero]) (by simp [contactSet, gap, sampleK])
  have hbad := hiff.mp ⟨0, 0, sample_attains⟩
  change (∫ x : ℝ, x ∂_) < Measure.real _ univ * (0 : ℝ) at hbad
  simp [FiniteMeasure.toMeasure_zero] at hbad

def family : Registration arena (type_of% @zero_cutoff_singleton_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@zero_cutoff_singleton_iff, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@zero_cutoff_singleton_iff) (Realization EqualitySignature) Unit Unit where
  unitName := `CostTransport.JointCappedZeroMoments.zero_cutoff_singleton_iff.audit
  realizationName :=
    `Reg.D5.S3.Geometry.ProbabilityTransport.JointCappedZeroMoments.Singleton.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize EqualitySignature (fun _ _ x y => x = y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.JointCappedZeroMoments
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Singleton

namespace SaturatedMassBounds

private abbrev MassSignature : Signature :=
  signature Unit (fun _ => ℝ) (fun _ => ℝ → ℝ)

private def actual : Realization MassSignature :=
  realize MassSignature (fun _ _ B capMass => min B capMass) (fun e => nomatch e)

private def rejected : Realization MassSignature :=
  realize MassSignature (fun _ _ B capMass => max B capMass) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := MassSignature
  Law O := ∀ {K : Set ℝ} {F : ℝ → ℝ} {C : FiniteMeasure ℝ}
    (_ : ∀ᵐ x ∂(C : Measure ℝ), x ∈ K) {B b top : ℝ}
    (_ : IsMaxOn (fun x => F x - b * x) K top)
    (_ : (C : Measure ℝ).real {x | 0 < gap F b top x} ≤ B),
    let m := O.readout () () B (C.mass : ℝ)
    0 ≤ m ∧ (C : Measure ℝ).real {x | 0 < gap F b top x} ≤ m ∧
      m ≤ (C : Measure ℝ).real {x | 0 ≤ gap F b top x}

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  have h := (law (C := 0) (B := 1) (by simp [FiniteMeasure.toMeasure_zero])
    sample_max (by simp [FiniteMeasure.toMeasure_zero])).2.2
  norm_num [rejected, realize, FiniteMeasure.toMeasure_zero] at h

private theorem dependence : ObservationalDependence MassSignature actual := by
  intro role
  refine ⟨(), 0, 1, fun h => ?_⟩
  have heq : min (0 : ℝ) 1 = min 1 1 := congrFun h 1
  norm_num at heq

def family : Registration arena (type_of% @saturated_mass_bounds) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@saturated_mass_bounds, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@saturated_mass_bounds) (Realization MassSignature) Unit Unit where
  unitName := `CostTransport.JointCappedZeroMoments.saturated_mass_bounds.audit
  realizationName :=
    `Reg.D5.S3.Geometry.ProbabilityTransport.JointCappedZeroMoments.SaturatedMassBounds.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize MassSignature (fun _ _ B capMass => min B capMass) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.JointCappedZeroMoments
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "value", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SaturatedMassBounds

end
end Reg.D5.S3.Geometry.ProbabilityTransport.JointCappedZeroMoments
