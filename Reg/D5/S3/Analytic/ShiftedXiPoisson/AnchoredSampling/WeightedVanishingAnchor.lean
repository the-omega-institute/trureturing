import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedVanishingAnchor
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The scaled optimizer estimates depend on the original weighted inverse cost. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedVanishingAnchor

open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedVanishingAnchor
  (weighted_vanishing_anchor_estimates)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedOuter (weightedCost)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness (legalRatios)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Set

attribute [local irreducible] weightedCost

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Σ _ : ℝ, Σ _ : ℝ, ℝ)
    (fun _ => ℝ × ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ w z =>
    weightedCost (w.1 * w.2.1 ^ 3) 0 w.1 w.2.2 z.1 z.2) (fun e => nomatch e)

private def zeroReadout : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private def arena : Arena where
  signature := signature
  Law R := ∀ {γ η t : ℝ}, 0 < γ → 0 < η → η ≤ 1 / 168 → t ∈ Ioc (0 : ℝ) 1 →
    let r := (4 / (1 + Real.sqrt (1 - t))) ^ ((1 : ℝ) / 3)
    let L := 4 * (1 + Real.sqrt (1 - t))
    let B := L * (1 - t / 4)
    let cost := R.readout () ⟨γ, η, t⟩
    ∀ z ∈ legalRatios, IsMinOn cost legalRatios z →
      z.2 = 1 ∧ (z.1 / η - r) ^ 2 ≤ 31000 * η ∧
        |(cost z / γ - L) / η - (3 / 2 : ℝ) * B * r| ≤ 3280 * η

private def sample : ℝ × ℝ := (1 / 4, 1 / 2)

private theorem sample_mem : sample ∈ legalRatios := by
  norm_num [sample, legalRatios]

private theorem unit_scale : (1 : ℝ) ∈ Ioc 0 1 := by norm_num

private theorem zero_rejected : ¬ arena.Law zeroReadout := by
  intro h
  have hmin : IsMinOn (zeroReadout.readout () ⟨1, 1 / 168, 1⟩) legalRatios sample := by
    intro z hz
    change (0 : ℝ) ≤ 0
    exact le_rfl
  have hbad := (h (γ := 1) (η := 1 / 168) (t := 1) zero_lt_one
    (by norm_num) le_rfl unit_scale sample sample_mem hmin).1
  norm_num [sample] at hbad

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  let η : ℝ := 1 / 168
  let cost (z : ℝ × ℝ) := weightedCost (1 * η ^ 3) 0 1 1 z.1 z.2
  have hη : 0 < η := by norm_num [η]
  have hex : ∃ z ∈ legalRatios, cost sample ≠ cost z := by
    by_contra! hall
    have hm : IsMinOn cost legalRatios sample := fun z hz => (hall z hz).le
    have hy := (weighted_vanishing_anchor_estimates (γ := 1) (η := η) (t := 1)
      zero_lt_one hη le_rfl unit_scale sample sample_mem hm).1
    norm_num [sample] at hy
  obtain ⟨z, _, hz⟩ := hex
  cases i
  exact ⟨⟨1, η, 1⟩, sample, z, hz⟩

def estimateFamily : Registration arena (type_of% @weighted_vanishing_anchor_estimates) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@weighted_vanishing_anchor_estimates, zeroReadout, zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual
    zeroReadout zero_rejected
  dependence := dependence

set_option linter.style.longLine false in
def estimateAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@weighted_vanishing_anchor_estimates) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedVanishingAnchor.weighted_vanishing_anchor_estimates.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedVanishingAnchor.estimateFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨estimateFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedVanishingAnchor
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedVanishingAnchor
