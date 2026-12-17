import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceShareCurvature
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Dependent observations of the original cost in the attained share curvature law. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceShareCurvature

open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceShareCurvature
  (weighted_anchor_share_curvature)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceCrossover
  (allocationCost endpoint endpoint_sub discount discount_pos threshold criticalParameter)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
  (physicalDepth transformedCost)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness (legalRatios)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Set

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Σ _ : ℝ, Σ _ : ℝ, ℝ)
    (fun _ => ℝ × (ℝ × ℝ)) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ w a => allocationCost w.1 w.2.1 w.2.2 a.1 a.2)
    (fun e => nomatch e)

private def zeroReadout : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private def arena : Arena where
  signature := signature
  Law R :=
    ∀ {γ η t : ℝ}, 0 < γ → η ∈ Ioc 0 1 → t ∈ Ioc 0 1 →
    let q := γ * η ^ 3
    let readCost := R.readout () ⟨γ, η, t⟩
    let cost := fun r z => readCost (r, z)
    ∀ (opt : ℝ → ℝ × ℝ),
      (∀ r ∈ Ioo 0 1, opt r ∈ legalRatios ∧ IsMinOn (cost r) legalRatios (opt r)) →
      ∀ p ∈ Ioo 0 1,
        let b := 1 - Real.sqrt (1 - t)
        let a := fun r => 1 - Real.sqrt (1 - t * (opt r).1)
        let F := fun r u => t ^ 3 * transformedCost (q * r) (q * (1 - r)) γ (u, b)
        let D := fun u => discount t (physicalDepth u / t)
        let H := deriv (deriv (F p)) (a p)
        let m := fun r => cost r (opt r)
        a p ∈ Ioo 0 b ∧
          m p = F p (a p) ∧ m p = endpoint γ q t p (physicalDepth (a p) / t) ∧
          0 < H ∧ HasDerivAt m (-q * D (a p)) p ∧
          HasDerivAt (deriv m) (-(q ^ 2 * deriv D (a p) ^ 2) / H) p ∧
          (deriv (deriv m) p = 0 ↔ η ^ 3 * threshold (criticalParameter t) = 1)

private def sample : ℝ × ℝ := (1 / 4, 1)

private theorem sample_mem : sample ∈ legalRatios := by
  norm_num [sample, legalRatios]

private theorem unit : (1 : ℝ) ∈ Ioc 0 1 := by norm_num

private theorem zero_rejected : ¬ arena.Law zeroReadout := by
  intro h
  have hm : ∀ r ∈ Ioo (0 : ℝ) 1, sample ∈ legalRatios ∧
      IsMinOn (fun z => zeroReadout.readout () ⟨1, 1, 1⟩ (r, z)) legalRatios sample :=
    fun _ _ => ⟨sample_mem, fun _ _ => by
      change (0 : ℝ) ≤ 0
      exact le_rfl⟩
  have hhalf : (1 / 2 : ℝ) ∈ Ioo 0 1 := by norm_num
  have hd := (h zero_lt_one unit unit (fun _ => sample) hm (1 / 2) hhalf).2.2.2.2.1
  let a := 1 - Real.sqrt (1 - (1 : ℝ) * sample.1)
  change HasDerivAt (fun _ : ℝ => (0 : ℝ))
    (-(1 * (1 : ℝ) ^ 3) * discount 1 (physicalDepth a / 1)) (1 / 2) at hd
  have ha : physicalDepth a / 1 = 1 / 4 := by
    have hr := Real.sq_sqrt (show 0 ≤ (3 / 4 : ℝ) by norm_num)
    simp only [a, sample, one_mul, div_one, physicalDepth,
      show 1 - 1 / 4 = (3 / 4 : ℝ) by norm_num]
    nlinarith only [hr]
  have hpos := discount_pos unit (show (1 / 4 : ℝ) ∈ Ioo 0 1 by norm_num)
  have he := hd.deriv.symm.trans (hasDerivAt_const (1 / 2 : ℝ) (0 : ℝ)).deriv
  rw [ha] at he
  norm_num at he
  linarith only [he, hpos]

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  have hx : (1 / 4 : ℝ) ∈ Ioo 0 1 := by norm_num
  have h := endpoint_sub (γ := 1) (q := 1) (p₁ := 0) (p₂ := 1) unit
    (by norm_num) (by norm_num) zero_le_one zero_le_one hx
  have hlt : endpoint 1 1 1 1 (1 / 4) < endpoint 1 1 1 0 (1 / 4) := by
    apply sub_pos.mp
    rw [h]
    simpa using discount_pos unit hx
  cases i
  refine ⟨⟨1, 1, 1⟩, (1, sample), (0, sample), ?_⟩
  change allocationCost 1 1 1 1 sample ≠ allocationCost 1 1 1 0 sample
  simpa only [allocationCost, endpoint, sample, one_pow, mul_one, one_mul] using hlt.ne

def shareCurvatureFamily : Registration arena (type_of% @weighted_anchor_share_curvature) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@weighted_anchor_share_curvature, zeroReadout, zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual
    zeroReadout zero_rejected
  dependence := dependence

set_option linter.style.longLine false in
def shareCurvatureAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@weighted_anchor_share_curvature) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceShareCurvature.weighted_anchor_share_curvature.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceShareCurvature.shareCurvatureFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨shareCurvatureFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceShareCurvature
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceShareCurvature
