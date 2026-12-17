import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceFirstOrder
import Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceNearSharp

/-! Registration for the two-scale first-order attained gain. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceFirstOrder

open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceFirstOrder (weighted_anchor_share_gain_first_order)
open _root_.Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceNearSharp (signature actual zeroReadout sample sample_mem dependence)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness (legalRatios)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Filter Set
open scoped Topology

private def firstOrderArena : Arena where
  signature := signature
  Law R :=
    ∀ {q γ t p₁ p₂ : ℕ → ℝ}, (∀ n, 0 < q n) → (∀ n, 0 < γ n) →
      (∀ n, t n ∈ Ioc (0 : ℝ) 1) → (∀ n, p₁ n ∈ Icc (0 : ℝ) 1) →
      (∀ n, p₂ n ∈ Icc (0 : ℝ) 1) → (∀ n, p₁ n < p₂ n) →
      let cost := fun (n : ℕ) => R.readout () ⟨q, γ, t, n⟩
      ∀ {z₁ z₂ : ℕ → ℝ × ℝ}, (∀ n, z₁ n ∈ legalRatios) → (∀ n, z₂ n ∈ legalRatios) →
        (∀ n, IsMinOn (cost n (p₁ n)) legalRatios (z₁ n)) →
        (∀ n, IsMinOn (cost n (p₂ n)) legalRatios (z₂ n)) →
        let η := fun n => (q n / γ n) ^ ((1 : ℝ) / 3)
        let d := fun n => (2 : ℝ) ^ ((1 : ℝ) / 3) * η n
        let G := fun n => (cost n (p₁ n) (z₁ n) - cost n (p₂ n) (z₂ n)) /
          (q n * (p₂ n - p₁ n))
        Tendsto η atTop (𝓝 0) → Tendsto t atTop (𝓝 0) →
          Tendsto (fun n => (G n - 8) / (8 * d n + 2 * t n / d n)) atTop (𝓝 1)

private theorem first_order_zero_rejected : ¬ firstOrderArena.Law zeroReadout := by
  intro h
  let q : ℕ → ℝ := fun n => (n + 1 : ℝ)⁻¹
  let γ : ℕ → ℝ := fun _ => 1
  let p₁ : ℕ → ℝ := fun _ => 0
  let p₂ : ℕ → ℝ := fun _ => 1
  let z : ℕ → ℝ × ℝ := fun _ => sample
  have hq : ∀ n, 0 < q n := by intro n; dsimp [q]; positivity
  have ht : ∀ n, q n ∈ Ioc (0 : ℝ) 1 := by
    intro n
    refine ⟨hq n, ?_⟩
    dsimp [q]
    exact (inv_le_one₀ (by positivity : (0 : ℝ) < n + 1)).2
      (le_add_of_nonneg_left (Nat.cast_nonneg n))
  have hγ : ∀ n, 0 < γ n := by intro n; dsimp [γ]; norm_num
  have hp₁ : ∀ n, p₁ n ∈ Icc (0 : ℝ) 1 := by intro n; dsimp [p₁]; norm_num
  have hp₂ : ∀ n, p₂ n ∈ Icc (0 : ℝ) 1 := by intro n; dsimp [p₂]; norm_num
  have hp : ∀ n, p₁ n < p₂ n := by intro n; dsimp [p₁, p₂]; norm_num
  have hz : ∀ n, z n ∈ legalRatios := by intro n; exact sample_mem
  have hmin (p : ℕ → ℝ) (n : ℕ) : IsMinOn
      (fun w => zeroReadout.readout () ⟨q, γ, q, n⟩ (p n) w) legalRatios (z n) := by
    intro w hw
    change (0 : ℝ) ≤ 0
    exact le_rfl
  have hq₀ : Tendsto q atTop (𝓝 0) := by
    dsimp [q]
    exact tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have hη : Tendsto (fun n => (q n / γ n) ^ ((1 : ℝ) / 3)) atTop (𝓝 0) := by
    simpa only [γ, div_one] using hq₀.rpow_const_nhds_zero (by norm_num : 0 < (1 : ℝ) / 3)
  have hlim := h (q := q) (γ := γ) (t := q) (p₁ := p₁) (p₂ := p₂)
    hq hγ ht hp₁ hp₂ hp (z₁ := z) (z₂ := z) hz hz (hmin p₁) (hmin p₂) hη hq₀
  obtain ⟨n, hn⟩ := (hlim.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))).exists
  let d := (2 : ℝ) ^ ((1 : ℝ) / 3) * (q n / γ n) ^ ((1 : ℝ) / 3)
  have hd : 0 < d := by
    dsimp [d]
    exact mul_pos (by positivity) (Real.rpow_pos_of_pos (div_pos (hq n) (hγ n)) _)
  have hden : 0 ≤ 8 * d + 2 * q n / d := by have hpos := hq n; positivity
  have hbad : (-8 : ℝ) / (8 * d + 2 * q n / d) ≤ 0 := div_nonpos_of_nonpos_of_nonneg
    (by norm_num) hden
  exact (not_lt_of_ge hbad) (by simpa [zeroReadout, realize, d] using hn)

def firstOrderFamily :
    Registration firstOrderArena (type_of% @weighted_anchor_share_gain_first_order) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@weighted_anchor_share_gain_first_order, zeroReadout, first_order_zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity firstOrderArena.Law actual
    zeroReadout first_order_zero_rejected
  dependence := dependence

set_option linter.style.longLine false in
def firstOrderAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@weighted_anchor_share_gain_first_order) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceFirstOrder.weighted_anchor_share_gain_first_order.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceFirstOrder.firstOrderFamily
  realizationSource := none
  generated := false
  arena := .source ⟨firstOrderArena⟩
  objectArena := .source ⟨firstOrderArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source firstOrderArena ⟨firstOrderFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceFirstOrder
    definition := none
    coordinates := #[0, 1, 2, 11]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "value", "body"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceFirstOrder
