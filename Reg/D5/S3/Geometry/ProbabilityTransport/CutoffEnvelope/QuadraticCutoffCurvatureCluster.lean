import D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.QuadraticCutoffCurvatureCluster
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Source-bound audit of the target cluster interval in the realization direction. -/

namespace Reg.D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.QuadraticCutoffCurvatureCluster

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open _root_.CostTransport.CutoffEnvelope
open _root_.CostTransport.JointCappedZeroMoments
open Filter LeanInformationAudit MeasureTheory Set
open scoped Topology

set_option autoImplicit false

noncomputable section

private abbrev intervalSignature : Signature :=
  signature ℝ (fun _ => ℝ) (fun _ => Set ℝ)

private def actual : Realization intervalSignature :=
  realize intervalSignature (fun _ l u => Icc l u) (fun e => nomatch e)

private def rejected : Realization intervalSignature :=
  realize intervalSignature (fun _ _ _ => ∅) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := intervalSignature
  Law R :=
    let budget := fun f : ℝ → ℝ => ∫ x in (0 : ℝ)..1, f x
    let H := fun (f : ℝ → ℝ) (hf : Continuous f) =>
      envelope (Icc (-1 : ℝ) 1) (fun x => -x ^ 2) (densityCap hf) (budget f)
    let Q := fun (f : ℝ → ℝ) (hf : Continuous f) (b : ℝ) =>
      H f hf 1 + (∫ x in (0 : ℝ)..1, x * f x) * (b - 1) + budget f / 4 * (b ^ 2 - 1)
    let K := fun (f : ℝ → ℝ) (hf : Continuous f) (s : ℝ) =>
      (deriv (deriv (H f hf)) (1 - s) - budget f / 2) / s
    let qualifies := fun (f : ℝ → ℝ) (hf : Continuous f) =>
      (∀ x, 0 ≤ f x) ∧
      (∃ δ > 0, ∀ t ∈ Ioo 0 δ, 0 < f (-1 + t) ∧ 0 < f t) ∧
      Tendsto (fun t : ℝ => (∫ x in (-1 : ℝ)..(-1 + t), f x) / t ^ 2)
        (𝓝[>] 0) (𝓝 (1 / 2)) ∧
      Tendsto (fun t : ℝ => (∫ x in (0 : ℝ)..t, f x) / t ^ 2)
        (𝓝[>] 0) (𝓝 (1 / 2)) ∧
      Tendsto (fun s : ℝ => (H f hf (1 - s) - Q f hf (1 - s)) / s ^ 3)
        (𝓝[>] 0) (𝓝 (1 / 24)) ∧
      (∃ l u : ℝ, ∀ᶠ s in 𝓝[>] 0, l ≤ K f hf s ∧ K f hf s ≤ u)
    (∀ (f : ℝ → ℝ) (hf : Continuous f), qualifies f hf →
      ∃ l u : ℝ, 0 ≤ l ∧ l ≤ 1 / 4 ∧ 1 / 4 ≤ u ∧
        {z | MapClusterPt z (𝓝[>] (0 : ℝ)) (K f hf)} = Icc l u) ∧
    (∀ l u : ℝ, 0 ≤ l → l ≤ 1 / 4 → 1 / 4 ≤ u →
      ∃ (f : ℝ → ℝ) (hf : Continuous f),
        qualifies f hf ∧
        (densityCap hf : Measure ℝ).real (Ioc 0 1) = budget f ∧
        (∀ b ∈ Ico (1 : ℝ) 2, H f hf b = Q f hf b) ∧
        (∀ t ∈ Ioo (0 : ℝ) (1 / 2), f (-1 + t) = f t) ∧
        (∀ s ∈ Ioo (0 : ℝ) 1,
          (densityCap hf : Measure ℝ).real (Ico (-1) (-1 + s / 2) ∪ Ioc (s / 2) 1) = budget f ∧
          DifferentiableAt ℝ (H f hf) (1 - s) ∧
          DifferentiableAt ℝ (deriv (H f hf)) (1 - s)) ∧
        {z | MapClusterPt z (𝓝[>] (0 : ℝ)) (K f hf)} = R.readout () l u)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  dsimp only [arena] at h
  obtain ⟨f, hf, hqualifies, _, _, _, _, hempty⟩ :=
    h.2 0 (1 / 4) le_rfl (by norm_num) le_rfl
  obtain ⟨l, u, _, hl, hu, hinterval⟩ := h.1 f hf hqualifies
  rw [hempty] at hinterval
  change (∅ : Set ℝ) = Icc l u at hinterval
  have hquarter : (1 / 4 : ℝ) ∈ Icc l u := ⟨hl, hu⟩
  rw [← hinterval] at hquarter
  exact hquarter

private theorem dependence : ObservationalDependence intervalSignature actual := by
  intro _
  refine ⟨0, 0, 1, ?_⟩
  change Icc (0 : ℝ) 0 ≠ Icc 0 1
  intro h
  have h₁ : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  rw [← h] at h₁
  exact not_le_of_gt zero_lt_one h₁.2

def family : Registration arena (type_of% @quadratic_cutoff_curvature_cluster_classification) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@quadratic_cutoff_curvature_cluster_classification, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@quadratic_cutoff_curvature_cluster_classification) (Realization intervalSignature) Unit Unit where
  unitName := `CostTransport.CutoffEnvelope.quadratic_cutoff_curvature_cluster_classification.audit
  realizationName := `Reg.D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.QuadraticCutoffCurvatureCluster.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize intervalSignature (fun _ l u => Icc l u) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.QuadraticCutoffCurvatureCluster
    definition := none
    coordinates := #[5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "body", "arg", "arg", "arg", "arg", "arg", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.QuadraticCutoffCurvatureCluster
