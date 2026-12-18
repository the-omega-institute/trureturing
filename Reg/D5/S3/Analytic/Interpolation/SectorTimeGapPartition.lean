import D5.S3.Analytic.Interpolation.SectorTimeGapPartition
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Source-bound audit of the ordinary-tail comparison for a gap partition. -/

open MeasureTheory Set LeanInformationAudit
open D5.S3.Analytic.Interpolation.FirstTransitionStability
open D5.S3.Analytic.Interpolation.SectorTimeGapPartition
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

namespace Reg.D5.S3.Analytic.Interpolation.SectorTimeGapPartition

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ → Prop)

private def actual : Realization signature :=
  realize signature (fun _ _ x y => x ≤ y) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => False) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law V := ∀ {a b cut ε : ℝ} (ha : 0 < a)
    (hac : a ≤ cut) (hcb : cut ≤ b) (he : 0 ≤ ε)
    (μ ν : Measure (Icc a b)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (N : ℕ) (endpoint : ℕ → ℝ) (hmono : Monotone endpoint)
    (hfirst : endpoint 0 = cut) (hlast : endpoint N = b)
    (hμ : ∀ i < N, μ (Subtype.val ⁻¹' Ioo (endpoint i) (endpoint (i + 1))) = 0)
    (hν : ∀ i < N, ν (Subtype.val ⁻¹' Ioo (endpoint i) (endpoint (i + 1))) = 0)
    (hobs : ∀ t ∈ Icc a b, |survival μ t - survival ν t| ≤ ε),
    V.readout () () (∫ t in Icc a b, |tail μ t - tail ν t|)
      ((b - a) * ε + b * Real.sqrt ((cut - a) * (ε * (4 * a⁻¹))) + N * (2 * b * ε))

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  let base : Icc (1 : ℝ) 1 := ⟨1, le_rfl, le_rfl⟩
  let μ := Measure.dirac base
  exact h (a := 1) (b := 1) (cut := 1) (ε := 0) zero_lt_one le_rfl le_rfl le_rfl
    μ μ 0 (fun _ => 1) (fun _ _ _ => le_rfl) rfl rfl
    (by simp) (by simp) (by simp)

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨(), 0, 1, ?_⟩
  intro h
  exact (show ¬ (1 : ℝ) ≤ 0 by norm_num) ((congrFun h 0).mp le_rfl)

def family : Registration arena (type_of% @tail_area_le_of_gap_partition) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@tail_area_le_of_gap_partition, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual
    rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@tail_area_le_of_gap_partition) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.Interpolation.SectorTimeGapPartition.tail_area_le_of_gap_partition.audit
  realizationName := `Reg.D5.S3.Analytic.Interpolation.SectorTimeGapPartition.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x y => x ≤ y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Interpolation.SectorTimeGapPartition
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Analytic.Interpolation.SectorTimeGapPartition
