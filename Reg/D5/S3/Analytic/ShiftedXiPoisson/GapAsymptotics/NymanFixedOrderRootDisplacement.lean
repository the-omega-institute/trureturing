import D5.S3.Analytic.ShiftedXiPoisson.GapAsymptotics.NymanFixedOrderRootDisplacement
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanFiniteGapMovingDepth

/-! Source observations for fixed-order two-gap moments, residuals and roots. -/

set_option autoImplicit false

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.GapAsymptotics.NymanFixedOrderRootDisplacement

open _root_.D5.S3.Analytic.ShiftedXiPoisson.GapAsymptotics.NymanFixedOrderRootDisplacement
open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanHigherGapCorrections
  (gapMoment gapHalfIntegerMass higherRemainderMass higher_gap_recurrence)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanThreeEndpointThresholdScale
  (cluster clusterDepth derivative scaledPole)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanTruncatedBalanceDisplacement
open _root_.D5.S3.Analytic.ShiftedXiPoisson.GapAsymptotics.NymanCorrectedBalance
  (correctedGapBalance)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanVaryingEndpointThresholdScale
  (eventually_unique_varying_threshold)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanFiniteGapMovingDepth
  (depthRemainder depthRemainderMass)
open _root_.Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanFiniteGapMovingDepth
  renaming boundFamily → quadraticBoundFamily
open Filter Set LeanInformationAudit
open scoped Topology
open _root_.Reg.Support.SingleDependentReadout (sensitivity)

private abbrev momentSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ)
    (fun _ => (Fin 2 → ℝ) → ℝ)

private def constantZero : Realization momentSignature :=
  realize momentSignature (fun _ _ _ _ => 0) (fun e => nomatch e)

private def actualInteger : Realization momentSignature :=
  realize momentSignature (fun _ _ r => gapMoment r 1) (fun e => nomatch e)

private def integerArena : Arena where
  signature := momentSignature
  Law R := ∀ {p q : ℝ}, 0 ≤ p → p < q → ∀ r : ℕ,
    R.readout () () r (![p,q] : Fin 2 → ℝ) = (q^(2*r+2) - p^(2*r+2)) / (q^2-p^2)

private theorem integerZeroRejected : ¬ integerArena.Law constantZero := by
  intro h
  have he := h (p := 0) (q := 1) le_rfl zero_lt_one 0
  norm_num [constantZero, realize] at he

private theorem integerDependence : ObservationalDependence momentSignature actualInteger := by
  intro i
  have hi : i = () := Subsingleton.elim _ _
  subst i
  refine ⟨(), 0, 1, ?_⟩
  intro h
  have he := congrFun h (![0,2] : Fin 2 → ℝ)
  change gapMoment 0 1 (![0,2] : Fin 2 → ℝ) = gapMoment 1 1 (![0,2] : Fin 2 → ℝ) at he
  rw [pairMoment_formula le_rfl (by norm_num : (0 : ℝ) < 2) 0,
    pairMoment_formula le_rfl (by norm_num : (0 : ℝ) < 2) 1] at he
  norm_num at he

def integerFamily : Registration integerArena (type_of% @pairMoment_formula) where
  actual := actualInteger
  bridge := Iff.rfl
  variation := ⟨@pairMoment_formula, constantZero, integerZeroRejected⟩
  sensitivity := sensitivity integerArena.Law actualInteger constantZero integerZeroRejected
  dependence := integerDependence

def integerAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@pairMoment_formula) (Realization momentSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.GapAsymptotics.NymanFixedOrderRootDisplacement.integerAudit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.GapAsymptotics.NymanFixedOrderRootDisplacement.integerFamily
  realizationSource := none
  generated := false
  arena := .source ⟨integerArena⟩
  objectArena := .source ⟨integerArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source integerArena ⟨integerFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize momentSignature actualInteger.readout actualInteger.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.GapAsymptotics.NymanFixedOrderRootDisplacement
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private def actualHalfInteger : Realization momentSignature :=
  realize momentSignature (fun _ _ r => gapHalfIntegerMass r 1) (fun e => nomatch e)

private def halfIntegerArena : Arena where
  signature := momentSignature
  Law R := ∀ {p q : ℝ}, 0 ≤ p → p < q → ∀ r : ℕ,
    R.readout () () r (![p,q] : Fin 2 → ℝ) = 2 * (q^(2*r+3) - p^(2*r+3)) / (q^2-p^2)

private theorem halfIntegerZeroRejected : ¬ halfIntegerArena.Law constantZero := by
  intro h
  have he := h (p := 0) (q := 1) le_rfl zero_lt_one 0
  norm_num [constantZero, realize] at he

private theorem halfIntegerDependence : ObservationalDependence momentSignature actualHalfInteger := by
  intro i
  have hi : i = () := Subsingleton.elim _ _
  subst i
  refine ⟨(), 0, 1, ?_⟩
  intro h
  have he := congrFun h (![0,2] : Fin 2 → ℝ)
  change gapHalfIntegerMass 0 1 (![0,2] : Fin 2 → ℝ) = gapHalfIntegerMass 1 1 (![0,2] : Fin 2 → ℝ) at he
  rw [pairHalfIntegerMass_formula le_rfl (by norm_num : (0 : ℝ) < 2) 0,
    pairHalfIntegerMass_formula le_rfl (by norm_num : (0 : ℝ) < 2) 1] at he
  norm_num at he

def halfIntegerFamily : Registration halfIntegerArena (type_of% @pairHalfIntegerMass_formula) where
  actual := actualHalfInteger
  bridge := Iff.rfl
  variation := ⟨@pairHalfIntegerMass_formula, constantZero, halfIntegerZeroRejected⟩
  sensitivity := sensitivity halfIntegerArena.Law actualHalfInteger constantZero halfIntegerZeroRejected
  dependence := halfIntegerDependence

def halfIntegerAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@pairHalfIntegerMass_formula) (Realization momentSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.GapAsymptotics.NymanFixedOrderRootDisplacement.halfIntegerAudit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.GapAsymptotics.NymanFixedOrderRootDisplacement.halfIntegerFamily
  realizationSource := none
  generated := false
  arena := .source ⟨halfIntegerArena⟩
  objectArena := .source ⟨halfIntegerArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source halfIntegerArena ⟨halfIntegerFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize momentSignature actualHalfInteger.readout actualHalfInteger.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.GapAsymptotics.NymanFixedOrderRootDisplacement
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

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
    (fun _ => ℕ → ℝ → ℝ → ℝ → ℝ → ℝ)

private def actualBalance : Realization balanceSignature :=
  realize balanceSignature (fun _ _ k => higherTruncatedBalance k) (fun e => nomatch e)

private def constantBalance : Realization balanceSignature :=
  realize balanceSignature (fun _ _ _ _ _ _ _ _ => 1) (fun e => nomatch e)

private def balanceArena : Arena where
  signature := balanceSignature
  Law R := ∀ (k r : ℕ) (p q : ℝ → ℝ), Tendsto q (𝓝[>] 0) (𝓝 0) →
    (∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < p t ∧ p t < q t) →
    let c := limitScale k
    let f t := R.readout () () k r (p t) (q t) (gapScale k (p t) (q t))
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ y ∈ Ioo (c / 2) (3 * c / 2), f t y = 0 ∧
      ∀ z ∈ Icc (c / 2) (3 * c / 2), f t z = 0 → z = y

private theorem constantBalanceRejected : ¬ balanceArena.Law constantBalance := by
  intro h
  obtain ⟨t, y, _, hy, _⟩ := (h 0 0 halfGap id linearGap_tendsto halfGap_ordered).exists
  norm_num [constantBalance, realize] at hy

private theorem balanceDependence : ObservationalDependence balanceSignature actualBalance := by
  intro i
  have hi : i = () := Subsingleton.elim _ _
  subst i
  refine ⟨(), 0, 1, ?_⟩
  intro he
  have hh := congrFun (congrFun (congrFun (congrFun (congrFun he 0) 0) 0) 0) 0
  norm_num [actualBalance, realize, higherTruncatedBalance, correctedGapBalance, truncatedBalance, gapNormalizer,
    scaledPole, clusterDepth] at hh

def balanceFamily : Registration balanceArena (type_of% @eventually_unique_higher_truncated_gap_root) where
  actual := actualBalance
  bridge := Iff.rfl
  variation := ⟨@eventually_unique_higher_truncated_gap_root, constantBalance, constantBalanceRejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity balanceArena.Law
    actualBalance constantBalance constantBalanceRejected
  dependence := balanceDependence

def balanceAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@eventually_unique_higher_truncated_gap_root) (Realization balanceSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.GapAsymptotics.NymanFixedOrderRootDisplacement.balanceAudit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.GapAsymptotics.NymanFixedOrderRootDisplacement.balanceFamily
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
    owner := `D5.S3.Analytic.ShiftedXiPoisson.GapAsymptotics.NymanFixedOrderRootDisplacement
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "value", "body",
        "fn", "fn", "fn", "fn"]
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
  Law R := ∀ (k r : ℕ), 0 < r → ∀ (p q z w : ℝ → ℝ), Tendsto q (𝓝[>] 0) (𝓝 0) →
    (∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < p t ∧ p t < q t) →
    (∀ᶠ t in 𝓝[>] (0 : ℝ), z t ∈ Ioo 0 (clusterDepth (q t) 1) ∧
      derivative (p t) (q t) k 1 (z t) = 0) →
    (∀ᶠ t in 𝓝[>] (0 : ℝ), w t ∈ Icc (limitScale k / 2) (3 * limitScale k / 2) ∧
      higherTruncatedBalance k r (p t) (q t) (gapScale k (p t) (q t)) (w t) = 0) →
    let l t := gapScale k (p t) (q t)
    let N t := gapNormalizer (p t) (q t)
    let H t := gapMoment r 1 (![p t,q t] : Fin 2 → ℝ)
    Tendsto (fun t => (z t - l t * w t) / (l t * N t * H t)) (𝓝[>] 0)
      (𝓝 (limitScale k * (-R.readout () () (k + 1) (r + 2) 1) / (2 * ((k : ℝ) + 2))))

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
  have hb := eventually_unique_higher_truncated_gap_root 1 2 halfGap id linearGap_tendsto halfGap_ordered
  have hb' : ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ x, x ∈ Icc (limitScale 1 / 2) (3 * limitScale 1 / 2) ∧
      higherTruncatedBalance 1 2 (halfGap t) (id t) (gapScale 1 (halfGap t) (id t)) x = 0 :=
    hb.mono fun _ ⟨x, hx, hzero, _⟩ => ⟨x, ⟨hx.1.le, hx.2.le⟩, hzero⟩
  obtain ⟨w, hw⟩ := chooseEventualRoot hb'
  have h₁ := higher_gap_root_displacement 1 2 (by decide) halfGap id z w linearGap_tendsto halfGap_ordered hz hw
  have h₂ := h 1 2 (by decide) halfGap id z w linearGap_tendsto halfGap_ordered hz hw
  have he := tendsto_nhds_unique h₁ h₂
  norm_num [shiftedLimitMass, realize] at he
  linarith [limitScale_pos 1]

def displacementFamily : Registration displacementArena
    (type_of% @higher_gap_root_displacement) where
  actual := actualLimitMass
  bridge := Iff.rfl
  variation := ⟨@higher_gap_root_displacement, shiftedLimitMass, shiftedLimitRejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity displacementArena.Law
    actualLimitMass shiftedLimitMass shiftedLimitRejected
  dependence := quadraticBoundFamily.dependence

def displacementAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@higher_gap_root_displacement) (Realization limitSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.GapAsymptotics.NymanFixedOrderRootDisplacement.displacementAudit
  realizationName :=
    `Reg.D5.S3.Analytic.ShiftedXiPoisson.GapAsymptotics.NymanFixedOrderRootDisplacement.displacementFamily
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
    owner := `D5.S3.Analytic.ShiftedXiPoisson.GapAsymptotics.NymanFixedOrderRootDisplacement
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "arg", "arg", "fn", "arg", "arg", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private def negativeMass : Realization limitSignature :=
  realize limitSignature (fun _ _ _ _ _ => -1) (fun e => nomatch e)

private def residualArena : Arena where
  signature := limitSignature
  Law R := ∀ (m r : ℕ), 0 < r → ∀ {p q a : ℝ}, 0 < a → 0 ≤ p → p < q →
    let gaps : Fin 2 → ℝ := ![p, q]
    let h := gapMoment r 1 gaps
    let A := higherRemainderMass m r 1 a gaps
    let C := depthRemainder m (r + 2) a 0
    let J := R.readout () () m (r + 2) a
    0 ≤ J - A / h ∧ J - A / h ≤ C * (2 * ((2 * r + 3 : ℕ) : ℝ) / (2 * r + 2 : ℕ) * q)

private theorem negativeMassRejected : ¬ residualArena.Law negativeMass := by
  intro h
  let gaps : Fin 2 → ℝ := ![0, 1]
  have hA : 0 ≤ higherRemainderMass 0 1 1 1 gaps :=
    ((higher_gap_recurrence 0 1 zero_lt_one gaps).2 0).2.1
  have hh : gapMoment 1 1 gaps = 1 := by
    dsimp only [gaps]
    rw [pairMoment_formula le_rfl zero_lt_one 1]
    norm_num
  have he := (h 0 1 (by decide) (p := 0) (q := 1) (a := 1) zero_lt_one le_rfl zero_lt_one).1
  change 0 ≤ -1 - higherRemainderMass 0 1 1 1 gaps / gapMoment 1 1 gaps at he
  rw [hh, div_one] at he
  linarith

def residualFamily : Registration residualArena (type_of% @pairResidual_bound) where
  actual := actualLimitMass
  bridge := Iff.rfl
  variation := ⟨@pairResidual_bound, negativeMass, negativeMassRejected⟩
  sensitivity := sensitivity residualArena.Law actualLimitMass negativeMass negativeMassRejected
  dependence := quadraticBoundFamily.dependence

def residualAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@pairResidual_bound) (Realization limitSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.GapAsymptotics.NymanFixedOrderRootDisplacement.residualAudit
  realizationName :=
    `Reg.D5.S3.Analytic.ShiftedXiPoisson.GapAsymptotics.NymanFixedOrderRootDisplacement.residualFamily
  realizationSource := none
  generated := false
  arena := .source ⟨residualArena⟩
  objectArena := .source ⟨residualArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source residualArena ⟨residualFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize limitSignature actualLimitMass.readout actualLimitMass.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.GapAsymptotics.NymanFixedOrderRootDisplacement
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "value", "fn", "fn"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.GapAsymptotics.NymanFixedOrderRootDisplacement
