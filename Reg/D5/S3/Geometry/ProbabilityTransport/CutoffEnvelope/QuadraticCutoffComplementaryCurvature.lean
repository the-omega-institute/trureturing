import D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.QuadraticCutoffComplementaryCurvature
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Source-bound audit of the two phase-dependent limits of the left incoming density ratio. -/

namespace Reg.D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.QuadraticCutoffComplementaryCurvature

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open _root_.CostTransport.CutoffEnvelope
open _root_.CostTransport.JointCappedZeroMoments
open Filter LeanInformationAudit MeasureTheory Set
open scoped Topology

set_option autoImplicit false

noncomputable section

private abbrev phaseSignature : Signature :=
  signature Unit (fun _ => Bool) (fun _ => ℝ)

private def actual : Realization phaseSignature :=
  realize phaseSignature (fun _ _ swap => if swap then 8 / 7 else 8 / 9) (fun e => nomatch e)

private def rejected : Realization phaseSignature :=
  realize phaseSignature (fun _ _ _ => 8 / 9) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := phaseSignature
  Law O :=
    let displacement := fun (a s : ℝ) => s / 2 + a * (s ^ 2 * Real.sin s⁻¹)
    let p := displacement (-(1 / 16))
    let q := displacement (1 / 16)
    let phase := fun (swap : Bool) (n : ℕ) =>
      ((if swap then Real.pi else 0) + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi))⁻¹
    let f := complementaryCutoffDensity
    ∃ hf : Continuous f, (∀ x, 0 ≤ f x) ∧
      let C := densityCap hf
      let B := ∫ x in (0 : ℝ)..1, f x
      let M := ∫ x in (0 : ℝ)..1, x * f x
      let H := envelope (Icc (-1 : ℝ) 1) (fun x => -x ^ 2) C B
      let Q := fun b : ℝ => H 1 + M * (b - 1) + B / 4 * (b ^ 2 - 1)
      (C : Measure ℝ).real (Ioc 0 1) = B ∧
      Tendsto (fun t : ℝ => (∫ x in (-1 : ℝ)..(-1 + t), f x) / t ^ 2)
        (𝓝[>] 0) (𝓝 (1 / 2)) ∧
      Tendsto (fun t : ℝ => (∫ x in (0 : ℝ)..t, f x) / t ^ 2)
        (𝓝[>] 0) (𝓝 (1 / 2)) ∧
      (∀ s ∈ Ioo (0 : ℝ) (1 / 4),
        0 < p s ∧ 0 < q s ∧ p s + q s = s ∧
        (∫ x in (-1 : ℝ)..(-1 + p s), f x) = s ^ 2 / 8 ∧
        (∫ x in (0 : ℝ)..q s, f x) = s ^ 2 / 8 ∧
        (C : Measure ℝ).real (Ico (-1) (-1 + p s) ∪ Ioc (q s) 1) = B ∧
        DifferentiableAt ℝ H (1 - s) ∧
        HasDerivAt (deriv H) (B / 2 + s * (1 / 4 + s ^ 2 * Real.sin s⁻¹ / 32)) (1 - s)) ∧
      (∀ b ∈ Ico (1 : ℝ) 2, H b = Q b) ∧
      Tendsto (fun s : ℝ => (H (1 - s) - Q (1 - s)) / s ^ 3) (𝓝[>] 0) (𝓝 (1 / 24)) ∧
      Tendsto (fun s : ℝ => (deriv (deriv H) (1 - s) - B / 2) / s) (𝓝[>] 0) (𝓝 (1 / 4)) ∧
      (∀ swap : Bool,
        Tendsto (fun n => f (-1 + p (phase swap n)) / p (phase swap n))
          atTop (𝓝 (O.readout () () swap)) ∧
        Tendsto (fun n => f (q (phase swap n)) / q (phase swap n))
          atTop (𝓝 (if swap then 8 / 9 else 8 / 7))) ∧
      (¬ ∃ l : ℝ, Tendsto (fun t : ℝ => f (-1 + t) / t) (𝓝[>] 0) (𝓝 l)) ∧
      (¬ ∃ l : ℝ, Tendsto (fun t : ℝ => f t / t) (𝓝[>] 0) (𝓝 l))

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  rcases law with ⟨hr, _, _, _, _, _, _, _, _, hRejected, _, _⟩
  rcases quadratic_cutoff_complementary_densities_allow_stable_curvature with
    ⟨ha, _, _, _, _, _, _, _, _, hActual, _, _⟩
  have h : hr = ha := Subsingleton.elim _ _
  cases h
  have heq := tendsto_nhds_unique (hRejected true).1 (hActual true).1
  norm_num [rejected, realize] at heq

private theorem dependence : ObservationalDependence phaseSignature actual := by
  intro _
  refine ⟨(), false, true, ?_⟩
  change (8 : ℝ) / 9 ≠ 8 / 7
  norm_num

def family : Registration arena
    (type_of% @quadratic_cutoff_complementary_densities_allow_stable_curvature) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@quadratic_cutoff_complementary_densities_allow_stable_curvature, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@quadratic_cutoff_complementary_densities_allow_stable_curvature)
    (Realization phaseSignature) Unit Unit where
  unitName := `CostTransport.CutoffEnvelope.quadratic_cutoff_complementary_densities_allow_stable_curvature.audit
  realizationName :=
    `Reg.D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.QuadraticCutoffComplementaryCurvature.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize phaseSignature
    (fun _ _ swap => if swap then 8 / 7 else 8 / 9) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.QuadraticCutoffComplementaryCurvature
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "body", "arg",
        "body", "body", "body", "body", "body", "arg", "arg", "arg", "arg",
        "arg", "arg", "arg", "fn", "arg", "body", "fn", "arg", "arg", "arg"]
      stateBinder := 11
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.QuadraticCutoffComplementaryCurvature
