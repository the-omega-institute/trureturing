import D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.QuadraticCutoffHolderCurvature
import D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.QuadraticCutoffCurvatureCluster
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Source-bound audit of the target cluster interval in the realization direction. -/

namespace Reg.D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.QuadraticCutoffHolderCurvature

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
  Law R := ∀ {α : ℝ}, 0 < α → α < 1 →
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
    (∀ l u : ℝ, 0 ≤ l → l ≤ 1 / 4 → 1 / 4 ≤ u →
      ∃ (f : ℝ → ℝ) (hf : Continuous f),
        qualifies f hf ∧
        (densityCap hf : Measure ℝ).real (Ioc 0 1) = budget f ∧
        ContDiffAt ℝ 2 (H f hf) 1 ∧ HasDerivAt (deriv (H f hf)) (budget f / 2) 1 ∧
        (∀ b ∈ Ico (1 : ℝ) 2, H f hf b = Q f hf b) ∧
        (∀ t ∈ Ioo (0 : ℝ) (1 / 2), f (-1 + t) = f t) ∧
        (∀ x ∈ Icc (0 : ℝ) (1 / 2), ∀ y ∈ Icc (0 : ℝ) (1 / 2),
          |f (-1 + x) - f (-1 + y)| ≤ (1 + 32 * u * (8 : ℝ) ^ α) * |x - y| ^ α ∧
          |f x - f y| ≤ (1 + 32 * u * (8 : ℝ) ^ α) * |x - y| ^ α) ∧
        (∀ s ∈ Ioo (0 : ℝ) 1,
          (densityCap hf : Measure ℝ).real (Ico (-1) (-1 + s / 2) ∪ Ioc (s / 2) 1) = budget f ∧
          DifferentiableAt ℝ (H f hf) (1 - s) ∧
          DifferentiableAt ℝ (deriv (H f hf)) (1 - s)) ∧
        (∃ A ≥ 0, ∀ t ∈ Ioo (0 : ℝ) (1 / 2),
          |(∫ x in (-1 : ℝ)..(-1 + t), f x) - t ^ 2 / 2| ≤ A * t ^ (1 + α⁻¹) ∧
          |(∫ x in (0 : ℝ)..t, f x) - t ^ 2 / 2| ≤ A * t ^ (1 + α⁻¹)) ∧
        {z | MapClusterPt z (𝓝[>] (0 : ℝ)) (K f hf)} = R.readout () l u)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  dsimp only [arena] at h
  obtain ⟨f, hf, hqualifies, _, _, _, _, _, _, _, _, hempty⟩ :=
    h (α := 1 / 2) (by norm_num) (by norm_num) 0 (1 / 4) le_rfl (by norm_num) le_rfl
  obtain ⟨l, u, _, hl, hu, hinterval⟩ :=
    quadratic_cutoff_curvature_cluster_classification.1 f hf hqualifies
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

def family : Registration arena (type_of% @quadratic_cutoff_holder_cluster_realization) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@quadratic_cutoff_holder_cluster_realization, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@quadratic_cutoff_holder_cluster_realization) (Realization intervalSignature) Unit Unit where
  unitName := `CostTransport.CutoffEnvelope.quadratic_cutoff_holder_cluster_realization.audit
  realizationName := `Reg.D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.QuadraticCutoffHolderCurvature.family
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
    owner := `D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.QuadraticCutoffHolderCurvature
    definition := none
    coordinates := #[8]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "arg", "body", "arg", "body", "arg", "arg", "arg", "arg", "arg", "arg", "arg", "arg", "arg", "arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.QuadraticCutoffHolderCurvature
