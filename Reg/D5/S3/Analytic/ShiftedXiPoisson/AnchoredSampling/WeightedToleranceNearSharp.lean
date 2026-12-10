import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceNearSharp
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! One dependent cost readout for the near-sharp sequence gain. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceNearSharp

open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceNearSharp
  (weighted_anchor_share_gain_tendsto_eight_iff)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceCrossover
  (endpoint endpoint_sub discount_pos)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedOuter (weightedCost)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness (legalRatios)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Filter Set
open scoped Topology

attribute [local irreducible] weightedCost

private abbrev Parameters :=
  Σ _ : ℕ → ℝ, Σ _ : ℕ → ℝ, Σ _ : ℕ → ℝ, ℕ

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Parameters (fun _ => ℝ) (fun _ => (ℝ × ℝ) → ℝ)

private def actual : Realization signature :=
  realize signature (fun _ w p z =>
    weightedCost (w.1 w.2.2.2 * p) (w.1 w.2.2.2 * (1 - p))
      (w.2.1 w.2.2.2) (w.2.2.1 w.2.2.2) z.1 z.2) (fun e => nomatch e)

private def zeroReadout : Realization signature :=
  realize signature (fun _ _ _ _ => 0) (fun e => nomatch e)

private def arena : Arena where
  signature := signature
  Law R :=
    ∀ {q γ t p₁ p₂ : ℕ → ℝ}, (∀ n, 0 < q n) → (∀ n, 0 < γ n) →
      (∀ n, t n ∈ Ioc (0 : ℝ) 1) → (∀ n, p₁ n ∈ Icc (0 : ℝ) 1) →
      (∀ n, p₂ n ∈ Icc (0 : ℝ) 1) → (∀ n, p₁ n < p₂ n) →
      let cost := fun (n : ℕ) => R.readout () ⟨q, γ, t, n⟩
      ∀ {z₁ z₂ : ℕ → ℝ × ℝ}, (∀ n, z₁ n ∈ legalRatios) →
        (∀ n, z₂ n ∈ legalRatios) →
        (∀ n, IsMinOn (cost n (p₁ n)) legalRatios (z₁ n)) →
        (∀ n, IsMinOn (cost n (p₂ n)) legalRatios (z₂ n)) →
        let η := fun n => (q n / γ n) ^ ((1 : ℝ) / 3)
        let G := fun n => (cost n (p₁ n) (z₁ n) - cost n (p₂ n) (z₂ n)) /
          (q n * (p₂ n - p₁ n))
        Tendsto G atTop (𝓝 8) ↔
          Tendsto η atTop (𝓝 0) ∧ Tendsto (fun n => t n / η n) atTop (𝓝 0)

private def sample : ℝ × ℝ := (1 / 4, 1)

private theorem sample_mem : sample ∈ legalRatios := by
  norm_num [sample, legalRatios]

private theorem zero_rejected : ¬ arena.Law zeroReadout := by
  intro h
  let η : ℕ → ℝ := fun n => (n + 1 : ℝ)⁻¹
  let q : ℕ → ℝ := fun n => (η n) ^ 3
  let γ : ℕ → ℝ := fun _ => 1
  let t : ℕ → ℝ := fun n => (η n) ^ 2
  let p₁ : ℕ → ℝ := fun _ => 0
  let p₂ : ℕ → ℝ := fun _ => 1
  let z : ℕ → ℝ × ℝ := fun _ => sample
  have hηpos (n : ℕ) : 0 < η n := by
    dsimp [η]
    positivity
  have hηle (n : ℕ) : η n ≤ 1 := by
    dsimp [η]
    apply (inv_le_one₀ (by positivity : (0 : ℝ) < n + 1)).2
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hq : ∀ n, 0 < q n := by
    intro n
    dsimp [q]
    exact pow_pos (hηpos n) 3
  have hγ : ∀ n, 0 < γ n := by intro n; dsimp [γ]; norm_num
  have ht : ∀ n, t n ∈ Ioc (0 : ℝ) 1 := by
    intro n
    exact ⟨sq_pos_of_pos (hηpos n), pow_le_one₀ (hηpos n).le (hηle n)⟩
  have hp₁ : ∀ n, p₁ n ∈ Icc (0 : ℝ) 1 := by intro n; dsimp [p₁]; norm_num
  have hp₂ : ∀ n, p₂ n ∈ Icc (0 : ℝ) 1 := by intro n; dsimp [p₂]; norm_num
  have hp : ∀ n, p₁ n < p₂ n := by intro n; dsimp [p₁, p₂]; norm_num
  have hz : ∀ n, z n ∈ legalRatios := by intro n; exact sample_mem
  have hm₁ : ∀ n, IsMinOn
      (fun w => zeroReadout.readout () ⟨q, γ, t, n⟩ (p₁ n) w)
      legalRatios (z n) := by
    intro n _ _
    change (0 : ℝ) ≤ 0
    exact le_rfl
  have hm₂ : ∀ n, IsMinOn
      (fun w => zeroReadout.readout () ⟨q, γ, t, n⟩ (p₂ n) w)
      legalRatios (z n) := by
    intro n _ _
    change (0 : ℝ) ≤ 0
    exact le_rfl
  have hiff := h (q := q) (γ := γ) (t := t) (p₁ := p₁) (p₂ := p₂)
    hq hγ ht hp₁ hp₂ hp (z₁ := z) (z₂ := z) hz hz hm₁ hm₂
  have hηlim : Tendsto η atTop (𝓝 0) := by
    dsimp [η]
    exact tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have heta (n : ℕ) : (q n / γ n) ^ ((1 : ℝ) / 3) = η n := by
    dsimp [q, γ]
    rw [div_one, ← Real.rpow_natCast, ← Real.rpow_mul (hηpos n).le]
    norm_num
  have hη' : Tendsto (fun n => (q n / γ n) ^ ((1 : ℝ) / 3)) atTop (𝓝 0) :=
    hηlim.congr' (Eventually.of_forall fun n => (heta n).symm)
  have htη : Tendsto (fun n => t n / (q n / γ n) ^ ((1 : ℝ) / 3)) atTop (𝓝 0) := by
    refine hηlim.congr (fun n => ?_)
    rw [heta]
    dsimp [t]
    field_simp [(hηpos n).ne']
  have hG := hiff.mpr ⟨hη', htη⟩
  simp [zeroReadout, realize] at hG

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  have hx : (1 / 4 : ℝ) ∈ Ioo 0 1 := by norm_num
  have ht : (1 : ℝ) ∈ Ioc 0 1 := by norm_num
  have hp₁ : (0 : ℝ) ∈ Icc 0 1 := by norm_num
  have hp₂ : (1 : ℝ) ∈ Icc 0 1 := by norm_num
  have h := endpoint_sub
    (γ := 1) (q := 1) ht hp₁ hp₂ zero_le_one zero_le_one hx
  have hlt : endpoint
      1 1 1 1 (1 / 4) <
      endpoint
      1 1 1 0 (1 / 4) := by
    apply sub_pos.mp
    rw [h]
    simpa using discount_pos ht hx
  cases i
  refine ⟨⟨fun _ => 1, fun _ => 1, fun _ => 1, 0⟩, 1, 0, ?_⟩
  intro he
  exact hlt.ne (congrFun he sample)

def nearSharpFamily :
    Registration arena (type_of% @weighted_anchor_share_gain_tendsto_eight_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@weighted_anchor_share_gain_tendsto_eight_iff, zeroReadout, zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual
    zeroReadout zero_rejected
  dependence := dependence

set_option linter.style.longLine false in
def nearSharpAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@weighted_anchor_share_gain_tendsto_eight_iff) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceNearSharp.weighted_anchor_share_gain_tendsto_eight_iff.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceNearSharp.nearSharpFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨nearSharpFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceNearSharp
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

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceNearSharp
