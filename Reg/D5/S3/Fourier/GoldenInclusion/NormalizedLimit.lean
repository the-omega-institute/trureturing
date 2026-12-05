import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Fourier.GoldenInclusion.NormalizedLimit
import Reg.Support.SingleDependentReadout

/-! Source-bound observations of the inclusion length in the normalized limits. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Filter LeanInformationAudit
open scoped Topology
open _root_.D5.S3.Fourier.GoldenInclusion
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

namespace Reg.D5.S3.Fourier.GoldenInclusion.NormalizedLimit

local notation "φ" => Real.goldenRatio

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ ε => inclusionLength ε) (fun e => nomatch e)

private def zeroReadout : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro role
  cases role
  refine ⟨(), 0, ?_⟩
  change ∃ ε : ℝ, inclusionLength 0 ≠ inclusionLength ε
  by_contra! hconstant
  have hid : Tendsto (fun ε : ℝ => ε) (𝓝 (0 : ℝ)) (𝓝 0) := tendsto_id
  have hlimit : Tendsto (fun ε : ℝ => ε * inclusionLength 0) (𝓝 (0 : ℝ)) (𝓝 0) := by
    simpa only [zero_mul] using hid.mul_const (inclusionLength 0)
  exact cosine_normalized_no_limit ⟨0, tendsto_nhdsWithin_of_tendsto_nhds
    (hlimit.congr' (Eventually.of_forall fun ε => congrArg (ε * ·) (hconstant ε)))⟩

namespace DistinctSubsequenceLimits

abbrev arena : Arena where
  signature := signature
  Law R :=
    ∃ s₀ κ : ℝ, κ = cosineDirectionalNorm (s₀, φ * s₀ + 1) ∧ 0 < κ ∧
      (∀ s : ℝ, κ ≤ cosineDirectionalNorm (s, φ * s + 1)) ∧
      Tendsto (fibonacciTolerance κ (5 / 4)) atTop (𝓝[>] 0) ∧
      Tendsto (fibonacciTolerance κ (3 / 2)) atTop (𝓝[>] 0) ∧
      Tendsto (fun j => fibonacciTolerance κ (5 / 4) j *
        R.readout () () (fibonacciTolerance κ (5 / 4) j)) atTop
        (𝓝 (κ * (5 / 4) * φ ^ 2 / (2 * √5))) ∧
      Tendsto (fun j => fibonacciTolerance κ (3 / 2) j *
        inclusionLength (fibonacciTolerance κ (3 / 2) j)) atTop
        (𝓝 (κ * (3 / 2) * φ ^ 2 / (2 * √5))) ∧
      κ * (5 / 4) * φ ^ 2 / (2 * √5) < κ * (3 / 2) * φ ^ 2 / (2 * √5)

private theorem zero_fails : ¬ arena.Law zeroReadout := by
  rintro ⟨_, κ, _, hκ, _, _, _, hlimit, _, _⟩
  change Tendsto (fun j => fibonacciTolerance κ (5 / 4) j * 0) atTop
    (𝓝 (κ * (5 / 4) * φ ^ 2 / (2 * √5))) at hlimit
  simp only [mul_zero] at hlimit
  have hpos : 0 < κ * (5 / 4) * φ ^ 2 / (2 * √5) := by
    positivity [Real.goldenRatio_pos]
  exact hpos.ne' (tendsto_nhds_unique hlimit tendsto_const_nhds)

def family : Registration arena (type_of% cosine_normalized_distinct_subsequence_limits) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨cosine_normalized_distinct_subsequence_limits, zeroReadout, zero_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual zeroReadout zero_fails
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    cosine_normalized_distinct_subsequence_limits (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Fourier.GoldenInclusion.cosine_normalized_distinct_subsequence_limits.__information_unit
  realizationName :=
    `Reg.D5.S3.Fourier.GoldenInclusion.NormalizedLimit.DistinctSubsequenceLimits.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ ε => inclusionLength ε) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Fourier.GoldenInclusion.NormalizedLimit
    definition := none
    coordinates := #[]
    readouts := #[{
      -- The inclusion length in the limit at scale 5/4.
      path := #["arg", "body", "arg", "body", "arg", "arg", "arg", "arg", "arg",
        "fn", "arg", "fn", "fn", "arg", "body", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end DistinctSubsequenceLimits

namespace NoLimit

abbrev arena : Arena where
  signature := signature
  Law R := ¬ ∃ l : ℝ, Tendsto (fun ε => ε * R.readout () () ε) (𝓝[>] 0) (𝓝 l)

private theorem zero_fails : ¬ arena.Law zeroReadout := by
  intro h
  apply h
  refine ⟨0, ?_⟩
  change Tendsto (fun ε : ℝ => ε * 0) (𝓝[>] 0) (𝓝 (0 : ℝ))
  simpa only [mul_zero] using tendsto_const_nhds

def family : Registration arena (type_of% cosine_normalized_no_limit) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨cosine_normalized_no_limit, zeroReadout, zero_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual zeroReadout zero_fails
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    cosine_normalized_no_limit (Realization signature) Unit Unit where
  unitName := `D5.S3.Fourier.GoldenInclusion.cosine_normalized_no_limit.__information_unit
  realizationName := `Reg.D5.S3.Fourier.GoldenInclusion.NormalizedLimit.NoLimit.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ ε => inclusionLength ε) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Fourier.GoldenInclusion.NormalizedLimit
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "arg", "body", "fn", "fn", "arg", "body", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end NoLimit

end Reg.D5.S3.Fourier.GoldenInclusion.NormalizedLimit
