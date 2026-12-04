import D5.S3.Analytic.ShiftedXiPoisson.NymanCubicRootDisplacement
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Readouts for the quadratic truncation and its cubic-scale root displacement. -/

set_option autoImplicit false

open Filter LeanInformationAudit Set
open scoped Topology

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanCubicRootDisplacement

open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanCubicRootDisplacement
open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanTruncatedBalanceDisplacement
  (gapScale gapNormalizer limitScale truncatedIntegral)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanCubicGapDefect (cubicGapMass)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanTwoGapCubicMass (two_le_cubicGapMass_pair)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanFiniteGapMovingDepth
  (depthRemainder depthRemainderMass)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanThreeEndpointThresholdScale
  (clusterDepth derivative scaledPole scaledIntegral)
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
  realize balanceSignature (fun _ _ k => quadraticGapBalance k) (fun e => nomatch e)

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
  change quadraticGapBalance 0 0 0 0 0 = quadraticGapBalance 1 0 0 0 0 at h
  norm_num [quadraticGapBalance, gapNormalizer,
    _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanTruncatedBalanceDisplacement.truncatedBalance,
    scaledPole, clusterDepth] at h

def balanceFamily : Registration balanceArena (type_of% @eventually_unique_quadratic_gap_root) where
  actual := balance
  bridge := Iff.rfl
  variation := ⟨@eventually_unique_quadratic_gap_root, constantBalance, constantBalance_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity balanceArena.Law balance
    constantBalance constantBalance_rejected
  dependence := balance_dependence

private abbrev displacementSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ × ℝ)
    (fun _ => ℝ → ℝ → ℝ → ℝ)

private def positionDifference (k : ℕ) (z p q w : ℝ) : ℝ :=
  (z - gapScale k p q * w) / (gapScale k p q * gapNormalizer p q * cubicGapMass (![p, q] : Fin 2 → ℝ))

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
      quadraticGapBalance k (p e) (q e) (gapScale k (p e) (q e)) (w e) = 0) →
    Tendsto (fun e => R.readout () () (k, z e) (p e) (q e) (w e)) (𝓝[>] 0)
      (𝓝 (limitScale k * depthRemainder (k + 1) 3 1 0 / (2 * ((k : ℝ) + 2))))

private theorem shiftedDisplacement_rejected : ¬ displacementArena.Law shiftedDisplacement := by
  classical
  intro h
  let E (e z : ℝ) : Prop := z ∈ Ioo 0 (clusterDepth (2 * e) 1) ∧ derivative e (2 * e) 1 1 z = 0
  let W (e w : ℝ) : Prop := w ∈ Icc (limitScale 1 / 2) (3 * limitScale 1 / 2) ∧
    quadraticGapBalance 1 e (2 * e) (gapScale 1 e (2 * e)) w = 0
  have hodd : Odd (1 : ℕ) := by decide
  have hE : ∀ᶠ e in 𝓝[>] (0 : ℝ), ∃ z, E e z := by
    have hE' := eventually_unique_varying_threshold 1 id (fun e => 2 * e)
      sample_tendsto sample_order hodd
    filter_upwards [hE'] with e he
    simpa [E, clusterDepth, derivative,
      _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanThreeEndpointThresholdScale.cluster]
      using he.exists
  have hW : ∀ᶠ e in 𝓝[>] (0 : ℝ), ∃ w, W e w := by
    have hW' := eventually_unique_quadratic_gap_root 1 id (fun e => 2 * e) sample_tendsto sample_order
    exact hW'.mono fun _ he => he.exists
  let z (e : ℝ) : ℝ := if h : ∃ u, E e u then h.choose else 0
  let w (e : ℝ) : ℝ := if h : ∃ u, W e u then h.choose else 0
  have hz : ∀ᶠ e in 𝓝[>] (0 : ℝ), E e (z e) :=
    hE.mono fun _ he => by simpa only [z, dite_eq_left he] using he.choose_spec
  have hw : ∀ᶠ e in 𝓝[>] (0 : ℝ), W e (w e) :=
    hW.mono fun _ he => by simpa only [w, dite_eq_left he] using he.choose_spec
  have ha := cubic_gap_root_displacement 1 hodd id (fun e => 2 * e) z w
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
  have hK : 0 < cubicGapMass (![1, 2] : Fin 2 → ℝ) :=
    (by norm_num : (0 : ℝ) < 2 * 2 ^ 3).trans_le
      (two_le_cubicGapMass_pair (by norm_num) (by norm_num))
  simp [positionDifference, hL.ne', hN.ne', hK.ne'] at he

def displacementFamily :
    Registration displacementArena (type_of% @cubic_gap_root_displacement) where
  actual := displacement
  bridge := Iff.rfl
  variation := ⟨@cubic_gap_root_displacement, shiftedDisplacement, shiftedDisplacement_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    displacementArena.Law displacement shiftedDisplacement shiftedDisplacement_rejected
  dependence := displacement_dependence

def balanceAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@eventually_unique_quadratic_gap_root) (Realization balanceSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.NymanCubicRootDisplacement.balanceAudit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanCubicRootDisplacement.balanceFamily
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
    owner := `D5.S3.Analytic.ShiftedXiPoisson.NymanCubicRootDisplacement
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
    (@cubic_gap_root_displacement) (Realization displacementSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.NymanCubicRootDisplacement.displacementAudit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanCubicRootDisplacement.displacementFamily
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
    owner := `D5.S3.Analytic.ShiftedXiPoisson.NymanCubicRootDisplacement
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

private abbrev integralSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ)
    (fun _ => ℝ → ℝ → ℝ → ℝ)

private def integral : Realization integralSignature :=
  realize integralSignature (fun _ _ k => quadraticGapIntegral k) (fun e => nomatch e)

private def pairMass (p q : ℝ) : ℝ := cubicGapMass (![p, q] : Fin 2 → ℝ)

private def excessIntegral : Realization integralSignature :=
  realize integralSignature (fun _ _ k p q x =>
    let N := gapNormalizer p q
    let C := depthRemainder (k + 1) 3 (1 - x) 0
    N * scaledIntegral p q k (1, x) + N * (C * pairMass p q + 1)) (fun e => nomatch e)

private def shiftedIntegral : Realization integralSignature :=
  realize integralSignature (fun _ _ k p q x =>
    quadraticGapIntegral k p q x + gapNormalizer p q * pairMass p q) (fun e => nomatch e)

private def errorArena : Arena where
  signature := integralSignature
  Law U := ∀ (k : ℕ) {p q x : ℝ}, 0 < p → p < q → x ≤ 1 / 2 →
    let a := 1 - x
    let I := scaledIntegral p q k (1, x)
    let N := gapNormalizer p q
    let E := depthRemainder (k + 1) 3 a 0 * pairMass p q - (U.readout () () k p q x - N * I) / N
    0 ≤ E ∧ E ≤ depthRemainderMass (k + 1) 4 a * (p ^ 2 + q ^ 2)^2

private def imbalanceArena : Arena where
  signature := integralSignature
  Law U := ∀ (k : ℕ), Odd k → ∀ (p q z : ℝ → ℝ), Tendsto q (𝓝[>] 0) (𝓝 0) →
    (∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < p t ∧ p t < q t) →
    (∀ᶠ t in 𝓝[>] (0 : ℝ), z t ∈ Ioo 0 (clusterDepth (q t) 1) ∧
      derivative (p t) (q t) k 1 (z t) = 0) →
    let N t := gapNormalizer (p t) (q t)
    let K t := pairMass (p t) (q t)
    Tendsto (fun t => (U.readout () () k (p t) (q t) (z t) -
      N t * (scaledPole (p t) (q t) k (1, z t) / (z t) ^ (k + 2))) / (N t * K t))
      (𝓝[>] 0) (𝓝 (depthRemainder (k + 1) 3 1 0))

private theorem excessIntegral_rejected : ¬ errorArena.Law excessIntegral := by
  intro h
  have he := (h 0 (p := 1) (q := 2) (x := 0) (by norm_num) (by norm_num) (by norm_num)).1
  let N := gapNormalizer 1 2
  let C := depthRemainder (0 + 1) 3 (1 - 0) 0 * pairMass 1 2
  let I := scaledIntegral 1 2 0 (1, 0)
  change 0 ≤ C - (N * I + N * (C + 1) - N * I) / N at he
  have hN : N ≠ 0 := by norm_num [N, gapNormalizer]
  have hquot : (N * I + N * (C + 1) - N * I) / N = C + 1 := by
    apply (div_eq_iff hN).mpr
    ring
  rw [hquot] at he
  linarith

private theorem integral_dependence : ObservationalDependence integralSignature integral := by
  rintro ⟨⟩
  refine ⟨(), 0, 1, fun he => ?_⟩
  have h := congrFun (congrFun (congrFun he 0) 2) (1 / 2)
  change quadraticGapIntegral 0 0 2 (1 / 2) = quadraticGapIntegral 1 0 2 (1 / 2) at h
  have hzero (k : ℕ) : quadraticGapIntegral k 0 2 (1 / 2) =
      2 * ((1 - (1 / 2 : ℝ))⁻¹) ^ (k + 1) := by
    simp only [quadraticGapIntegral, gapNormalizer, zero_mul, add_zero, truncatedIntegral, mul_zero,
      sub_zero]
    rfl
  rw [hzero, hzero] at h
  norm_num at h

private theorem shiftedIntegral_rejected : ¬ imbalanceArena.Law shiftedIntegral := by
  classical
  intro h
  let E (t z : ℝ) : Prop := z ∈ Ioo 0 (clusterDepth (2 * t) 1) ∧ derivative t (2 * t) 1 1 z = 0
  have hodd : Odd (1 : ℕ) := by decide
  have hE : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ z, E t z := by
    have hE' := eventually_unique_varying_threshold 1 id (fun t => 2 * t)
      sample_tendsto sample_order hodd
    filter_upwards [hE'] with t ht
    simpa [E, clusterDepth, derivative,
      _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanThreeEndpointThresholdScale.cluster] using ht.exists
  let z (t : ℝ) : ℝ := if h : ∃ u, E t u then h.choose else 0
  have hz : ∀ᶠ t in 𝓝[>] (0 : ℝ), E t (z t) :=
    hE.mono fun _ ht => by simpa only [z, dite_eq_left ht] using ht.choose_spec
  have ha := (cubic_gap_balance_limit 1 hodd id (fun t => 2 * t) z
    sample_tendsto sample_order hz).add_const 1
  have hb := h 1 hodd id (fun t => 2 * t) z sample_tendsto sample_order hz
  have h' := ha.congr' (show _ =ᶠ[𝓝[>] (0 : ℝ)] _ from by
    filter_upwards [sample_order] with t ht
    let N := gapNormalizer t (2 * t)
    let K := pairMass t (2 * t)
    let D := scaledPole t (2 * t) 1 (1, z t) / z t ^ (1 + 2)
    let Q := quadraticGapIntegral 1 t (2 * t) (z t)
    have hN : 0 < N :=
      mul_pos (mul_pos ht.1 (ht.1.trans ht.2)) (add_pos ht.1 (ht.1.trans ht.2))
    have hqt : 0 < 2 * t := ht.1.trans ht.2
    have hK : 0 < K := (show 0 < 2 * (2 * t) ^ 3 by positivity).trans_le
      (two_le_cubicGapMass_pair ht.1.le ht.2)
    change (Q - N * D) / (N * K) + 1 = (Q + N * K - N * D) / (N * K)
    field_simp [hN.ne', hK.ne']
    ring)
  have he := tendsto_nhds_unique hb h'
  linarith

def errorFamily : Registration errorArena (type_of% @quadratic_gap_integral_error) where
  actual := integral
  bridge := Iff.rfl
  variation := ⟨@quadratic_gap_integral_error, excessIntegral, excessIntegral_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    errorArena.Law integral excessIntegral excessIntegral_rejected
  dependence := integral_dependence

def errorAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@quadratic_gap_integral_error) (Realization integralSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.NymanCubicRootDisplacement.errorAudit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanCubicRootDisplacement.errorFamily
  realizationSource := none
  generated := false
  arena := .source ⟨errorArena⟩
  objectArena := .source ⟨errorArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source errorArena ⟨errorFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize integralSignature integral.readout integral.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.NymanCubicRootDisplacement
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

def imbalanceFamily : Registration imbalanceArena (type_of% @cubic_gap_balance_limit) where
  actual := integral
  bridge := Iff.rfl
  variation := ⟨@cubic_gap_balance_limit, shiftedIntegral, shiftedIntegral_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    imbalanceArena.Law integral shiftedIntegral shiftedIntegral_rejected
  dependence := integral_dependence

def imbalanceAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@cubic_gap_balance_limit) (Realization integralSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.NymanCubicRootDisplacement.imbalanceAudit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanCubicRootDisplacement.imbalanceFamily
  realizationSource := none
  generated := false
  arena := .source ⟨imbalanceArena⟩
  objectArena := .source ⟨imbalanceArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source imbalanceArena ⟨imbalanceFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize integralSignature integral.readout integral.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.NymanCubicRootDisplacement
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

end Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanCubicRootDisplacement
