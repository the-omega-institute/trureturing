import D5.S3.Analytic.ShiftedXiPoisson.NymanTruncatedBalanceDisplacement
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Root existence and displacement detect changes in the truncated balance and
the normalized position difference. -/

set_option autoImplicit false

open Filter LeanInformationAudit Set
open scoped Topology

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanTruncatedBalanceDisplacement

open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanTruncatedBalanceDisplacement
open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanThreeEndpointThresholdScale
  (clusterDepth derivative scaledPole)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanVaryingEndpointThresholdScale
  (eventually_unique_varying_threshold)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

private theorem sample_tendsto : Tendsto (fun e : ℝ => 2 * e) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  simpa using h.const_mul (2 : ℝ)

private theorem sample_order : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < e ∧ e < 2 * e := by
  have h : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < e := self_mem_nhdsWithin
  exact h.mono fun _ he => ⟨he, by linarith⟩

private abbrev balanceSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ)
    (fun _ => ℝ → ℝ → ℝ → ℝ → ℝ)

private def balance : Realization balanceSignature :=
  realize balanceSignature (fun _ _ k => truncatedBalance k) (fun e => nomatch e)

private def constantBalance : Realization balanceSignature :=
  realize balanceSignature (fun _ _ _ _ _ _ _ => 1) (fun e => nomatch e)

private def balanceArena : Arena where
  signature := balanceSignature
  Law R := ∀ (k : ℕ) (p q : ℝ → ℝ), Tendsto q (𝓝[>] 0) (𝓝 0) →
    (∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < p e ∧ p e < q e) →
    let c := limitScale k
    ∀ᶠ e in 𝓝[>] (0 : ℝ), ∃! y, y ∈ Icc (c / 2) (3 * c / 2) ∧
      R.readout () () k (p e) (q e) (gapScale k (p e) (q e)) y = 0

private theorem constantBalance_rejected : ¬ balanceArena.Law constantBalance := by
  intro h
  obtain ⟨e, he⟩ := (h 0 id (fun e => 2 * e) sample_tendsto sample_order).exists
  obtain ⟨y, hy, _⟩ := he
  have hfalse : (1 : ℝ) = 0 := hy.2
  norm_num at hfalse

private theorem balance_dependence : ObservationalDependence balanceSignature balance := by
  rintro ⟨⟩
  refine ⟨(), 0, 1, fun heq => ?_⟩
  have h := congrFun (congrFun (congrFun (congrFun heq 0) 0) 0) 0
  change truncatedBalance 0 0 0 0 0 = truncatedBalance 1 0 0 0 0 at h
  norm_num [truncatedBalance, scaledPole, clusterDepth] at h

def balanceFamily : Registration balanceArena (type_of% @eventually_unique_truncated_root) where
  actual := balance
  bridge := Iff.rfl
  variation := ⟨@eventually_unique_truncated_root, constantBalance, constantBalance_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity balanceArena.Law balance
    constantBalance constantBalance_rejected
  dependence := balance_dependence

private abbrev displacementSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ × ℝ)
    (fun _ => ℝ → ℝ → ℝ → ℝ)

private def positionDifference (k : ℕ) (z p q w : ℝ) : ℝ :=
  (z - gapScale k p q * w) / (gapScale k p q * gapNormalizer p q)

private def displacement : Realization displacementSignature :=
  realize displacementSignature (fun _ _ s => positionDifference s.1 s.2) (fun e => nomatch e)

private def shiftedDisplacement : Realization displacementSignature :=
  realize displacementSignature (fun _ _ s p q w => positionDifference s.1 s.2 p q w + 1)
    (fun e => nomatch e)

private def displacementArena : Arena where
  signature := displacementSignature
  Law R := ∀ (k : ℕ), Odd k → ∀ (p q z w : ℝ → ℝ), Tendsto q (𝓝[>] 0) (𝓝 0) →
    (∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < p e ∧ p e < q e) →
    (∀ᶠ e in 𝓝[>] (0 : ℝ), z e ∈ Ioo 0 (clusterDepth (q e) 1) ∧
      derivative (p e) (q e) k 1 (z e) = 0) →
    (∀ᶠ e in 𝓝[>] (0 : ℝ),
      w e ∈ Icc (limitScale k / 2) (3 * limitScale k / 2) ∧
      truncatedBalance k (p e) (q e) (gapScale k (p e) (q e)) (w e) = 0) →
    let C := 2 * ∑ j ∈ Finset.range (k + 3),
      ((k + 3 : ℕ) - j : ℝ) * ((Nat.centralBinom j : ℝ) / 4 ^ j)
    Tendsto (fun e => R.readout () () (k, z e) (p e) (q e) (w e)) (𝓝[>] 0)
      (𝓝 (-limitScale k * C / (2 * ((k : ℝ) + 2))))

private theorem shiftedDisplacement_rejected : ¬ displacementArena.Law shiftedDisplacement := by
  classical
  intro h
  let E (e z : ℝ) : Prop := z ∈ Ioo 0 (clusterDepth (2 * e) 1) ∧ derivative e (2 * e) 1 1 z = 0
  let W (e w : ℝ) : Prop := w ∈ Icc (limitScale 1 / 2) (3 * limitScale 1 / 2) ∧
    truncatedBalance 1 e (2 * e) (gapScale 1 e (2 * e)) w = 0
  have hodd : Odd (1 : ℕ) := by decide
  have hE : ∀ᶠ e in 𝓝[>] (0 : ℝ), ∃ z, E e z := by
    have hE' := eventually_unique_varying_threshold 1 id (fun e => 2 * e)
      sample_tendsto sample_order hodd
    filter_upwards [hE'] with e he
    simpa [E, clusterDepth, derivative,
      _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanThreeEndpointThresholdScale.cluster]
      using he.exists
  have hW : ∀ᶠ e in 𝓝[>] (0 : ℝ), ∃ w, W e w := by
    have hW' := eventually_unique_truncated_root 1 id (fun e => 2 * e) sample_tendsto sample_order
    exact hW'.mono fun _ he => he.exists
  let z (e : ℝ) : ℝ := if h : ∃ u, E e u then h.choose else 0
  let w (e : ℝ) : ℝ := if h : ∃ u, W e u then h.choose else 0
  have hz : ∀ᶠ e in 𝓝[>] (0 : ℝ), E e (z e) :=
    hE.mono fun _ he => by simpa only [z, dite_eq_left he] using he.choose_spec
  have hw : ∀ᶠ e in 𝓝[>] (0 : ℝ), W e (w e) :=
    hW.mono fun _ he => by simpa only [w, dite_eq_left he] using he.choose_spec
  have ha := moving_depth_root_displacement 1 hodd id (fun e => 2 * e) z w
    sample_tendsto sample_order hz hw
  have hb := h 1 hodd id (fun e => 2 * e) z w sample_tendsto sample_order hz hw
  have heq := tendsto_nhds_unique hb (ha.add_const 1)
  linarith

private theorem displacement_dependence : ObservationalDependence displacementSignature displacement := by
  rintro ⟨⟩
  refine ⟨(), (1, 0), (1, 1), fun heq => ?_⟩
  have he := congrFun (congrFun (congrFun heq 1) 2) 0
  change positionDifference 1 0 1 2 0 = positionDifference 1 1 1 2 0 at he
  have hN : 0 < gapNormalizer 1 2 := by norm_num [gapNormalizer]
  have hL : 0 < gapScale 1 1 2 := Real.rpow_pos_of_pos hN _
  simpa [positionDifference, hL.ne', hN.ne'] using he

def displacementFamily :
    Registration displacementArena (type_of% @moving_depth_root_displacement) where
  actual := displacement
  bridge := Iff.rfl
  variation := ⟨@moving_depth_root_displacement, shiftedDisplacement, shiftedDisplacement_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    displacementArena.Law displacement shiftedDisplacement shiftedDisplacement_rejected
  dependence := displacement_dependence

def balanceAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@eventually_unique_truncated_root) (Realization balanceSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.NymanTruncatedBalanceDisplacement.balanceAudit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanTruncatedBalanceDisplacement.balanceFamily
  realizationSource := none
  generated := false
  arena := .source ⟨balanceArena⟩
  objectArena := .source ⟨balanceArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source balanceArena ⟨balanceFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize balanceSignature balance.readout balance.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.NymanTruncatedBalanceDisplacement
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "value"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def displacementAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@moving_depth_root_displacement) (Realization displacementSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.NymanTruncatedBalanceDisplacement.displacementAudit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanTruncatedBalanceDisplacement.displacementFamily
  realizationSource := none
  generated := false
  arena := .source ⟨displacementArena⟩
  objectArena := .source ⟨displacementArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source displacementArena ⟨displacementFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize displacementSignature displacement.readout displacement.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.NymanTruncatedBalanceDisplacement
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "value"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanTruncatedBalanceDisplacement
