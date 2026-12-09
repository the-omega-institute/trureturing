import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedOuterOnlyInfimum
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The outer-only infimum depends on the full legal family of weighted inverse costs. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedOuterOnlyInfimum

open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedOuterOnlyInfimum
  (weighted_outer_only_infimum)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedOuter (weightedCost)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness (legalRatios)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Filter LeanInformationAudit Set
open scoped Topology

attribute [local irreducible] weightedCost

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Σ _ : ℝ, ℝ)
    (fun _ => ℝ × ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ w z => weightedCost 0 0 w.1 w.2 z.1 z.2) (fun e => nomatch e)

private def zeroReadout : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private def arena : Arena where
  signature := signature
  Law R := ∀ {γ t : ℝ}, 0 < γ → t ∈ Ioc (0 : ℝ) 1 →
    let L := 4 * γ * (1 + Real.sqrt (1 - t))
    let cost := R.readout () ⟨γ, t⟩
    IsGLB (cost '' legalRatios) L ∧
      (∀ z ∈ legalRatios, L < cost z) ∧
      ∀ z : ℕ → ℝ × ℝ, (∀ n, z n ∈ legalRatios) →
        (Tendsto (cost ∘ z) atTop (𝓝 L) ↔ Tendsto z atTop (𝓝 (0, 1)))

private def sample : ℝ × ℝ := (1 / 2, 1)

private theorem sample_mem : sample ∈ legalRatios := by
  norm_num [sample, legalRatios]

private theorem one_mem : (1 : ℝ) ∈ Ioc 0 1 := by norm_num

private theorem zero_rejected : ¬ arena.Law zeroReadout := by
  intro h
  have hbad := (h (γ := 1) (t := 1) zero_lt_one one_mem).2.1 sample sample_mem
  change 4 * (1 : ℝ) * (1 + Real.sqrt (1 - 1)) < 0 at hbad
  norm_num at hbad

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  let cost (z : ℝ × ℝ) := weightedCost 0 0 1 1 z.1 z.2
  let L := 4 * (1 : ℝ) * (1 + Real.sqrt (1 - 1))
  obtain ⟨hglb, hstrict, _⟩ := weighted_outer_only_infimum (γ := 1) (t := 1) zero_lt_one one_mem
  have hex : ∃ z ∈ legalRatios, cost sample ≠ cost z := by
    by_contra! hall
    have hlo : cost sample ∈ lowerBounds (cost '' legalRatios) := by
      rintro _ ⟨p, hp, rfl⟩
      exact (hall p hp).le
    have hle : cost sample ≤ L := hglb.2 hlo
    exact (not_lt_of_ge hle) (hstrict sample sample_mem)
  obtain ⟨p, _, hp⟩ := hex
  cases i
  exact ⟨⟨1, 1⟩, sample, p, hp⟩

def infimumFamily : Registration arena (type_of% @weighted_outer_only_infimum) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@weighted_outer_only_infimum, zeroReadout, zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual
    zeroReadout zero_rejected
  dependence := dependence

set_option linter.style.longLine false in
def infimumAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@weighted_outer_only_infimum) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedOuterOnlyInfimum.weighted_outer_only_infimum.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedOuterOnlyInfimum.infimumFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨infimumFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedOuterOnlyInfimum
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedOuterOnlyInfimum
