import D5.S3.Analytic.ShiftedXiPoisson.GapAsymptotics.NymanQuarticRootDisplacement
import Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanFiniteGapMovingDepth
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Source observations for the cubic-truncation root and the fourth-order limit. -/

set_option autoImplicit false

open Filter Set LeanInformationAudit
open scoped BigOperators
open scoped Topology

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.GapAsymptotics.NymanQuarticRootDisplacement

open _root_.D5.S3.Analytic.ShiftedXiPoisson.GapAsymptotics.NymanQuarticRootDisplacement
open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanHigherGapCorrections (higherRemainderMass)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanThreeEndpointThresholdScale
  (cluster clusterDepth derivative scaledPole)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanTruncatedBalanceDisplacement
open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanFiniteGapMovingDepth (depthRemainderMass)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanVaryingEndpointThresholdScale
  (eventually_unique_varying_threshold)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanFiniteGapMovingDepth
  renaming boundFamily → quadraticBoundFamily

private def halfGap (t : ℝ) : ℝ := t / 2

private theorem linearGap_tendsto : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  tendsto_id.mono_left nhdsWithin_le_nhds

private theorem halfGap_ordered : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < halfGap t ∧ halfGap t < id t := by
  have ht : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  filter_upwards [ht] with t ht
  simp only [halfGap, id_eq]
  constructor <;> linarith

private abbrev balanceSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ)
    (fun _ => ℝ → ℝ → ℝ → ℝ → ℝ)

private def actualBalance : Realization balanceSignature :=
  realize balanceSignature (fun _ _ k => cubicGapBalance k) (fun e => nomatch e)

private def constantBalance : Realization balanceSignature :=
  realize balanceSignature (fun _ _ _ _ _ _ _ => 1) (fun e => nomatch e)

private def balanceArena : Arena where
  signature := balanceSignature
  Law R := ∀ (k : ℕ) (p q : ℝ → ℝ), Tendsto q (𝓝[>] 0) (𝓝 0) →
    (∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < p t ∧ p t < q t) →
    let c := limitScale k
    let f t := R.readout () () k (p t) (q t) (gapScale k (p t) (q t))
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ y ∈ Ioo (c / 2) (3 * c / 2), f t y = 0 ∧
      ∀ z ∈ Icc (c / 2) (3 * c / 2), f t z = 0 → z = y

private theorem constantBalanceRejected : ¬ balanceArena.Law constantBalance := by
  intro h
  obtain ⟨t, y, _, hy, _⟩ := (h 0 halfGap id linearGap_tendsto halfGap_ordered).exists
  norm_num [constantBalance, realize] at hy

private theorem balanceDependence : ObservationalDependence balanceSignature actualBalance := by
  intro i
  have hi : i = () := Subsingleton.elim _ _
  subst i
  refine ⟨(), 0, 1, ?_⟩
  intro he
  have hh := congrFun (congrFun (congrFun (congrFun he 0) 0) 0) 0
  norm_num [actualBalance, realize, cubicGapBalance, truncatedBalance, gapNormalizer,
    scaledPole, clusterDepth] at hh

def balanceFamily : Registration balanceArena (type_of% @eventually_unique_cubic_gap_root) where
  actual := actualBalance
  bridge := Iff.rfl
  variation := ⟨@eventually_unique_cubic_gap_root, constantBalance, constantBalanceRejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity balanceArena.Law
    actualBalance constantBalance constantBalanceRejected
  dependence := balanceDependence

def balanceAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@eventually_unique_cubic_gap_root) (Realization balanceSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.GapAsymptotics.NymanQuarticRootDisplacement.balanceAudit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.GapAsymptotics.NymanQuarticRootDisplacement.balanceFamily
  realizationSource := none
  generated := false
  arena := .source ⟨balanceArena⟩
  objectArena := .source ⟨balanceArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source balanceArena ⟨balanceFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize balanceSignature actualBalance.readout actualBalance.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.GapAsymptotics.NymanQuarticRootDisplacement
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "value", "body",
        "fn", "fn", "fn"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev limitSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ)
    (fun _ => ℕ → ℝ → ℝ)

private def actualLimitMass : Realization limitSignature :=
  realize limitSignature (fun _ _ m => depthRemainderMass m) (fun e => nomatch e)

private def shiftedLimitMass : Realization limitSignature :=
  realize limitSignature (fun _ _ m j a => depthRemainderMass m j a + 1) (fun e => nomatch e)

private def displacementArena : Arena where
  signature := limitSignature
  Law R := ∀ (k : ℕ) (p q z w : ℝ → ℝ), Tendsto q (𝓝[>] 0) (𝓝 0) →
    (∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < p t ∧ p t < q t) →
    (∀ᶠ t in 𝓝[>] (0 : ℝ), z t ∈ Ioo 0 (clusterDepth (q t) 1) ∧
      derivative (p t) (q t) k 1 (z t) = 0) →
    (∀ᶠ t in 𝓝[>] (0 : ℝ), w t ∈ Icc (limitScale k / 2) (3 * limitScale k / 2) ∧
      cubicGapBalance k (p t) (q t) (gapScale k (p t) (q t)) (w t) = 0) →
    let l t := gapScale k (p t) (q t)
    let N t := gapNormalizer (p t) (q t)
    let H t := (p t) ^ 4 + (p t) ^ 2 * (q t) ^ 2 + (q t) ^ 4
    Tendsto (fun t => (z t - l t * w t) / (l t * N t * H t)) (𝓝[>] 0)
      (𝓝 (limitScale k * (-R.readout () () (k + 1) 4 1) / (2 * ((k : ℝ) + 2))))

private theorem chooseEventualRoot {P : ℝ → ℝ → Prop}
    (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ x, P t x) :
    ∃ f : ℝ → ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), P t (f t) := by
  classical
  refine ⟨fun t => if ht : ∃ x, P t x then ht.choose else 0, ?_⟩
  filter_upwards [h] with t ht
  simpa only [dite_eq_left ht] using ht.choose_spec

private theorem shiftedLimitRejected : ¬ displacementArena.Law shiftedLimitMass := by
  intro h
  have ha := eventually_unique_varying_threshold 1 halfGap id linearGap_tendsto
    halfGap_ordered (by decide)
  have ha' : ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ x, x ∈ Ioo 0 (clusterDepth (id t) 1) ∧
      derivative (halfGap t) (id t) 1 1 x = 0 :=
    ha.mono fun t ht => ht.exists.imp fun x hx => by
      simpa [cluster, clusterDepth, derivative] using hx
  obtain ⟨z, hz⟩ := chooseEventualRoot ha'
  have hb := eventually_unique_cubic_gap_root 1 halfGap id linearGap_tendsto halfGap_ordered
  have hb' : ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ x, x ∈ Icc (limitScale 1 / 2) (3 * limitScale 1 / 2) ∧
      cubicGapBalance 1 (halfGap t) (id t) (gapScale 1 (halfGap t) (id t)) x = 0 :=
    hb.mono fun _ ⟨x, hx, hzero, _⟩ => ⟨x, ⟨hx.1.le, hx.2.le⟩, hzero⟩
  obtain ⟨w, hw⟩ := chooseEventualRoot hb'
  have h₁ := quartic_gap_root_displacement 1 halfGap id z w linearGap_tendsto halfGap_ordered hz hw
  have h₂ := h 1 halfGap id z w linearGap_tendsto halfGap_ordered hz hw
  have he := tendsto_nhds_unique h₁ h₂
  norm_num [shiftedLimitMass, realize] at he
  linarith [limitScale_pos 1]

def displacementFamily : Registration displacementArena
    (type_of% @quartic_gap_root_displacement) where
  actual := actualLimitMass
  bridge := Iff.rfl
  variation := ⟨@quartic_gap_root_displacement, shiftedLimitMass, shiftedLimitRejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity displacementArena.Law
    actualLimitMass shiftedLimitMass shiftedLimitRejected
  dependence := quadraticBoundFamily.dependence

def displacementAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@quartic_gap_root_displacement) (Realization limitSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.GapAsymptotics.NymanQuarticRootDisplacement.displacementAudit
  realizationName :=
    `Reg.D5.S3.Analytic.ShiftedXiPoisson.GapAsymptotics.NymanQuarticRootDisplacement.displacementFamily
  realizationSource := none
  generated := false
  arena := .source ⟨displacementArena⟩
  objectArena := .source ⟨displacementArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source displacementArena ⟨displacementFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize limitSignature actualLimitMass.readout actualLimitMass.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.GapAsymptotics.NymanQuarticRootDisplacement
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "arg", "arg", "fn", "arg", "arg", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

universe u

private def fourthResidualArena : Arena where
  signature := limitSignature
  Law R := ∀ {ι : Type u} {l : Filter ι} (m : ℕ) (p q a : ι → ℝ) {a₀ : ℝ},
    0 < a₀ → Tendsto a l (𝓝 a₀) → Tendsto q l (𝓝 0) →
    (∀ᶠ t in l, 0 ≤ p t ∧ p t < q t) →
    Tendsto (fun t => higherRemainderMass m 2 1 (a t) (![p t, q t] : Fin 2 → ℝ) /
      ((p t) ^ 4 + (p t) ^ 2 * (q t) ^ 2 + (q t) ^ 4)) l
      (𝓝 (R.readout () () m 4 a₀))

private theorem fourthResidualShiftRejected :
    ¬ (fourthResidualArena.{u}).Law shiftedLimitMass := by
  intro h
  let l := Filter.map (ULift.up : ℝ → ULift.{u} ℝ) (𝓝[>] (0 : ℝ))
  have hq : Tendsto ULift.down l (𝓝 (0 : ℝ)) := by
    rw [tendsto_map'_iff]
    exact tendsto_id.mono_left nhdsWithin_le_nhds
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have hpq : ∀ᶠ t in l, 0 ≤ (0 : ℝ) ∧ 0 < t.down :=
    eventually_map.mpr (hpos.mono fun _ ht => ⟨le_rfl, ht⟩)
  have h₁ := pairFourthResidual_tendsto (l := l) 0 (fun _ => 0) ULift.down
    (fun _ => 1) zero_lt_one tendsto_const_nhds hq hpq
  have h₂ := h (l := l) 0 (fun _ => 0) ULift.down (fun _ => 1)
    zero_lt_one tendsto_const_nhds hq hpq
  have he := tendsto_nhds_unique h₁ h₂
  change depthRemainderMass 0 4 1 = depthRemainderMass 0 4 1 + 1 at he
  linarith

def fourthResidualFamily : Registration fourthResidualArena.{u}
    (type_of% @pairFourthResidual_tendsto.{u}) where
  actual := actualLimitMass
  bridge := Iff.rfl
  variation :=
    ⟨@pairFourthResidual_tendsto.{u}, shiftedLimitMass, fourthResidualShiftRejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    fourthResidualArena.{u}.Law actualLimitMass shiftedLimitMass fourthResidualShiftRejected
  dependence := quadraticBoundFamily.dependence

def fourthResidualAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@pairFourthResidual_tendsto.{u}) (Realization limitSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.GapAsymptotics.NymanQuarticRootDisplacement.fourthResidualAudit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.GapAsymptotics.NymanQuarticRootDisplacement.fourthResidualFamily
  realizationSource := none
  generated := false
  arena := .source ⟨fourthResidualArena.{u}⟩
  objectArena := .source ⟨fourthResidualArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source fourthResidualArena.{u} ⟨fourthResidualFamily.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize limitSignature actualLimitMass.readout actualLimitMass.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.GapAsymptotics.NymanQuarticRootDisplacement
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "arg", "arg", "fn", "fn"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.GapAsymptotics.NymanQuarticRootDisplacement
