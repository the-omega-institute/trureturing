import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceCrossover
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceExpansion
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The crossover law depends on the original weighted inverse cost over all shares. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceCrossover

open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceCrossover
  (weighted_anchor_share_crossover)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceExpansion
  (weighted_tolerance_expansion)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedOuter (weightedCost)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness (legalRatios)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Set Filter
open scoped Topology

attribute [local irreducible] weightedCost

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Σ _ : ℝ, Σ _ : ℝ, ℝ)
    (fun _ => ℝ × (ℝ × ℝ)) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ w a =>
    weightedCost (w.2.1 * w.1 ^ 3 * a.1) (w.2.1 * w.1 ^ 3 * (1 - a.1))
      w.2.1 w.2.2 a.2.1 a.2.2) (fun e => nomatch e)

private def zeroReadout : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private def arena : Arena where
  signature := signature
  Law R :=
    ∃ scale : ℝ → ℝ,
      Tendsto (fun η => scale η / η ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 (4 * (2 : ℝ) ^ ((2 : ℝ) / 3))) ∧
      ∀ η ∈ Ioc (0 : ℝ) (1 / 32), scale η ∈ Ioc (0 : ℝ) 1 ∧
        ∀ {γ t p₁ p₂ : ℝ}, 0 < γ → t ∈ Ioc (0 : ℝ) 1 →
          p₁ ∈ Icc (0 : ℝ) 1 → p₂ ∈ Icc (0 : ℝ) 1 → p₁ < p₂ →
          let cost := R.readout () ⟨η, γ, t⟩
          ∀ {z₁ z₂ : ℝ × ℝ}, z₁ ∈ legalRatios → z₂ ∈ legalRatios →
            IsMinOn (fun z => cost (p₁, z)) legalRatios z₁ →
            IsMinOn (fun z => cost (p₂, z)) legalRatios z₂ → cost (p₂, z₂) < cost (p₁, z₁) ∧
              (z₂.1 < z₁.1 ↔ scale η < t) ∧ (z₂.1 = z₁.1 ↔ scale η = t) ∧
              (z₁.1 < z₂.1 ↔ t < scale η)

private def sample : ℝ × ℝ := (1 / 4, 1 / 2)

private theorem sample_mem : sample ∈ legalRatios := by
  norm_num [sample, legalRatios]

private theorem unit_scale : (1 : ℝ) ∈ Ioc 0 1 := by norm_num

private theorem unit_share : (1 : ℝ) ∈ Icc 0 1 := by norm_num

private theorem zero_rejected : ¬ arena.Law zeroReadout := by
  rintro ⟨scale, hlim, h⟩
  have hη : (1 / 32 : ℝ) ∈ Ioc 0 (1 / 32) := by norm_num
  have hp₀ : (0 : ℝ) ∈ Icc 0 1 := by norm_num
  have hmin (p : ℝ) :
      IsMinOn (fun z => zeroReadout.readout () ⟨1 / 32, 1, 1⟩ (p, z)) legalRatios sample := by
    intro z hz
    change (0 : ℝ) ≤ 0
    exact le_rfl
  have hbad := ((h (1 / 32) hη).2 (γ := 1) zero_lt_one unit_scale hp₀ unit_share
    zero_lt_one sample_mem sample_mem (hmin 0) (hmin 1)).1
  exact (lt_irrefl (0 : ℝ)) hbad

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  let η : ℝ := 1 / 32
  let cost := fun z => actual.readout () ⟨η, 1, 1⟩ (1, z)
  have hη : 0 < η := by norm_num [η]
  have hex : ∃ z ∈ legalRatios, cost sample ≠ cost z := by
    by_contra! hall
    have hm : IsMinOn cost legalRatios sample := fun z hz => (hall z hz).le
    have hy := (weighted_tolerance_expansion (γ := 1) (η := η) (t := 1)
      zero_lt_one hη le_rfl unit_scale unit_share sample sample_mem hm).1
    norm_num [sample] at hy
  obtain ⟨z, _, hz⟩ := hex
  cases i
  exact ⟨⟨η, 1, 1⟩, (1, sample), (1, z), hz⟩

def crossoverFamily : Registration arena (type_of% @weighted_anchor_share_crossover) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@weighted_anchor_share_crossover, zeroReadout, zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual
    zeroReadout zero_rejected
  dependence := dependence

set_option linter.style.longLine false in
def crossoverAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@weighted_anchor_share_crossover) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceCrossover.weighted_anchor_share_crossover.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceCrossover.crossoverFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨crossoverFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceCrossover
    definition := none
    coordinates := #[1, 3, 4]
    readouts := #[{
      path := #["arg", "body", "arg", "body", "body", "arg", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceCrossover
