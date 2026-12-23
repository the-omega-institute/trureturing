import D5.S3.Analytic.ShiftedXiPoisson.NymanTwoGapFixedTail
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The integrated remainder as a readout at varying gap dimension. -/

set_option autoImplicit false

open LeanInformationAudit Filter MeasureTheory Set
open scoped Topology

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanTwoGapFixedTail

open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanTwoGapFixedTail
open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanFiniteGapMovingDepth
  (depthRates depthRemainder positiveRemainder reciprocalProduct)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanHigherGapCorrections
  (gapRemainder higherRemainderMass)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanCriticalPairing
  (gapRemainder_eq_positiveRemainder)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

private abbrev Parameters := Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℝ, ℕ

private abbrev splitSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Parameters
    (fun p => Fin (p.2.1 + 1 + 1) → ℝ) (fun _ => ℝ)

private def massReadout : Realization splitSignature :=
  realize splitSignature
    (fun _ p gaps => higherRemainderMass p.1 p.2.2.2 (p.2.1 + 1) p.2.2.1 gaps)
    (fun e => nomatch e)

private def zeroReadout : Realization splitSignature :=
  realize splitSignature (fun _ _ _ => 0) (fun e => nomatch e)

private def limitArena : Arena where
  signature := splitSignature
  Law R := ∀ (m N : ℕ) {a b v : ℝ}, 0 < a → b * v = 1 →
    ∀ (d : ℕ) {depthTail : List ℝ},
    (depthRates m a).Perm (List.replicate (d + 1) b ++ depthTail) →
    (∀ r ∈ depthTail, r < b) → ∀ (α β : ℝ) (q : Fin N → ℝ),
    (∀ j, (q j) ^ 2 < v) →
    let C := (a ^ m)⁻¹ * b ^ (N + 2) * reciprocalProduct (depthTail.map (· / b)) (-1) *
      reciprocalProduct ((List.ofFn fun j => (q j) ^ 2).map (· / v)) (-1) /
      (Real.sqrt b * (d.factorial : ℝ))
    Tendsto (fun k : ℕ => R.readout () ⟨m, N, a, k⟩ (splitTailGapVector v α β q k) /
      (k : ℝ) ^ (d + 1)) atTop
      (𝓝 (C * ∫ x in (0 : ℝ)..1, Real.exp (x * α + (1 - x) * β)))

private theorem unitDepthRates :
    (depthRates 0 1).Perm (List.replicate (1 + 1) 1 ++ []) := by
  simp [depthRates]

private theorem zeroLimitRejected : ¬ limitArena.Law zeroReadout := by
  intro h
  have hlim := h 0 0 (a := 1) (b := 1) (v := 1) one_pos (by norm_num)
    1 unitDepthRates (by simp) 0 0 (fun _ => 0) (by simp)
  have hlim' : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 1) := by
    simp [zeroReadout, realize, reciprocalProduct] at hlim
  have hz := tendsto_nhds_unique hlim' (tendsto_const_nhds (x := (0 : ℝ)))
  norm_num at hz

private theorem exists_nonzero_unit_mass :
    ∃ k : ℕ, 0 < k ∧ higherRemainderMass 0 k 1 1 (fun _ => 1) ≠ 0 := by
  have hlim := twoGapSplitting_fixedTail_critical_limit 0 0 (a := 1) (b := 1) (v := 1)
    one_pos (by norm_num) 1 unitDepthRates (by simp) 0 0 (fun _ => 0) (by simp)
  have heq (k : ℕ) : splitTailGapVector 1 0 0 (fun _ : Fin 0 => 0) k = (fun _ => 1) := by
    funext i
    fin_cases i <;> simp [splitTailGapVector]
  have hlim' : Tendsto (fun k : ℕ => higherRemainderMass 0 k 1 1 (fun _ => 1) / (k : ℝ) ^ 2)
      atTop (𝓝 1) := by
    simpa [heq, reciprocalProduct] using hlim
  have hpos := hlim'.eventually_const_lt (show (0 : ℝ) < 1 by norm_num)
  exact ((eventually_gt_atTop (0 : ℕ)).and hpos).exists.imp fun k hk =>
    ⟨hk.1, fun h => by simpa [h] using hk.2⟩

private theorem zero_gap_mass (k : ℕ) (hk : 0 < k) :
    higherRemainderMass 0 k 1 1 (fun _ => 0) = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  unfold higherRemainderMass
  suffices
      (∫ u in Ioi (0 : ℝ), gapRemainder (j + 1) 1 (fun _ => 0) u *
        depthRemainder 0 (1 + (j + 1) + 1) 1 (u ^ 2)) = ∫ _ in Ioi (0 : ℝ), (0 : ℝ) by
    rw [this]
    simp
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  dsimp only
  rw [gapRemainder_eq_positiveRemainder (j + 1) 1 _ _ (mem_Ioi.mp hu)]
  simp [List.ofFn_succ, positiveRemainder.eq_3, positiveRemainder.eq_2]

def limitFamily :
    Registration limitArena (type_of% @twoGapSplitting_fixedTail_critical_limit) where
  actual := massReadout
  bridge := Iff.rfl
  variation := ⟨@twoGapSplitting_fixedTail_critical_limit, zeroReadout, zeroLimitRejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity limitArena.Law
    massReadout zeroReadout zeroLimitRejected
  dependence := by
    intro _
    obtain ⟨k, hk, hne⟩ := exists_nonzero_unit_mass
    refine ⟨⟨0, 0, 1, k⟩, (fun _ => 0), (fun _ => 1), fun h => hne ?_⟩
    exact h.symm.trans (zero_gap_mass k hk)

def limitAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@twoGapSplitting_fixedTail_critical_limit) (Realization splitSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.NymanTwoGapFixedTail.limitAudit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanTwoGapFixedTail.limitFamily
  realizationSource := none
  generated := false
  arena := .source ⟨limitArena⟩
  objectArena := .source ⟨limitArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source limitArena ⟨limitFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize splitSignature massReadout.readout massReadout.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.NymanTwoGapFixedTail
    definition := none
    coordinates := #[0, 1, 2, 16]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "fn", "arg", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev TransferParameters := Σ _ : ℝ, Σ _ : ℕ, ℕ

private abbrev transferSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature TransferParameters
    (fun _ => List ℝ) (fun _ => ℝ)

private def transferReadout : Realization transferSignature :=
  realize transferSignature (fun _ p rates => positiveRemainder rates (p.2.2 - p.2.1) p.1)
    (fun e => nomatch e)

private def transferIntervention : Realization transferSignature :=
  realize transferSignature (fun _ p _ => (p.2.2 : ℝ) + 1) (fun e => nomatch e)

private def transferArena : Arena where
  signature := transferSignature
  Law R := ∀ {r s M C : ℝ}, 0 ≤ r → r < 1 → 0 ≤ s →
    ∀ (rates : ℕ → List ℝ), 0 ≤ M →
    ∀ (W : ℕ → ℝ), (∀ k, 0 < W k) →
    Tendsto (fun k => (W k)⁻¹) atTop (𝓝 0) →
    (∀ k x, x ∈ rates k → 0 ≤ x) →
    (∀ k j, j ≤ k → positiveRemainder (rates k) j s ≤ M * W k) →
    (∀ i : ℕ, Tendsto (fun k : ℕ =>
      positiveRemainder (rates k) (k - i) s / W k) atTop (𝓝 C)) →
    ∀ i : ℕ, Tendsto (fun k : ℕ =>
      R.readout () ⟨s, i, k⟩ (r :: rates k) / W k) atTop (𝓝 (C / (1 - r)))

private theorem transferInterventionRejected : ¬ transferArena.Law transferIntervention := by
  intro h
  have hbound (k j : ℕ) (_ : j ≤ k) :
      positiveRemainder [] j 0 ≤ (1 : ℝ) * ((k : ℝ) + 1) := by
    cases j
    · simp [positiveRemainder.eq_1, reciprocalProduct]
    · rw [positiveRemainder.eq_2]
      positivity
  have hlim (i : ℕ) : Tendsto (fun k : ℕ =>
      positiveRemainder [] (k - i) 0 / ((k : ℝ) + 1)) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop i] with k hk
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (show k - i ≠ 0 by omega)
    simp [hj, positiveRemainder.eq_2]
  have hbad := h (r := 0) (s := 0) (M := 1) (C := 0) le_rfl zero_lt_one le_rfl
    (fun _ => []) zero_le_one (fun k => (k : ℝ) + 1) (fun _ => by positivity)
    (tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop))
    (by simp) hbound hlim 0
  have hbad' : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 0) := by
    have hquot (k : ℕ) : ((k : ℝ) + 1) / ((k : ℝ) + 1) = 1 :=
      div_self (by positivity)
    simpa only [transferIntervention, realize, zero_div, hquot] using hbad
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hbad')

def transferFamily :
    Registration transferArena (type_of% @remainder_cons_weighted_limit) where
  actual := transferReadout
  bridge := Iff.rfl
  variation := ⟨@remainder_cons_weighted_limit, transferIntervention, transferInterventionRejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity transferArena.Law
    transferReadout transferIntervention transferInterventionRejected
  dependence := by
    intro _
    refine ⟨⟨0, 0, 1⟩, [0], [1], ?_⟩
    change positiveRemainder [0] 1 0 ≠ positiveRemainder [1] 1 0
    simpa only [_root_.D5.S3.Analytic.ShiftedXiPoisson.NymanTwoGapSplitting.singleton,
      zero_mul, add_zero, inv_one, mul_one, pow_one] using (zero_ne_one : (0 : ℝ) ≠ 1)

def transferAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@remainder_cons_weighted_limit) (Realization transferSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.NymanTwoGapFixedTail.transferAudit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanTwoGapFixedTail.transferFamily
  realizationSource := none
  generated := false
  arena := .source ⟨transferArena⟩
  objectArena := .source ⟨transferArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source transferArena ⟨transferFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize transferSignature transferReadout.readout transferReadout.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.NymanTwoGapFixedTail
    definition := none
    coordinates := #[1, 15, 16]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "fn", "arg", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanTwoGapFixedTail
