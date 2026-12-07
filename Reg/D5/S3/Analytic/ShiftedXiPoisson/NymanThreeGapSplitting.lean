import D5.S3.Analytic.ShiftedXiPoisson.NymanThreeGapSplitting
import D5.S3.Quantum.Measurement.ConditionalSubentropyGuessingBound
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The integrated remainder as a readout at varying gap dimension. -/

set_option autoImplicit false

open LeanInformationAudit Filter MeasureTheory Set
open scoped BigOperators Topology ENNReal

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanThreeGapSplitting

open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanThreeGapSplitting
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
    (fun p => Fin (p.2.1 + 2 + 1) → ℝ) (fun _ => ℝ)

private def massReadout : Realization splitSignature :=
  realize splitSignature
    (fun _ p gaps => higherRemainderMass p.1 p.2.2.2 (p.2.1 + 2) p.2.2.1 gaps)
    (fun e => nomatch e)

private def zeroReadout : Realization splitSignature :=
  realize splitSignature (fun _ _ _ => 0) (fun e => nomatch e)

private def limitArena : Arena where
  signature := splitSignature
  Law R := ∀ (m N : ℕ) {a b v : ℝ}, 0 < a → b * v = 1 →
    ∀ (d : ℕ) {depthTail : List ℝ},
    (depthRates m a).Perm (List.replicate (d + 1) b ++ depthTail) →
    (∀ r ∈ depthTail, r < b) → ∀ (α β γ : ℝ) (q : Fin N → ℝ),
    (∀ j, (q j) ^ 2 < v) →
    let C := (a ^ m)⁻¹ * b ^ (N + 3) * reciprocalProduct (depthTail.map (· / b)) (-1) *
      reciprocalProduct ((List.ofFn fun j => (q j) ^ 2).map (· / v)) (-1) /
      (Real.sqrt b * (d.factorial : ℝ) * 2)
    Tendsto (fun k : ℕ => R.readout () ⟨m, N, a, k⟩ (splitTripleGapVector v α β γ q k) /
      (k : ℝ) ^ (d + 2)) atTop
      (𝓝 (C * (2 * ∫ x in triangle, simplexExp α β γ x)))

private theorem unitDepthRates :
    (depthRates 0 1).Perm (List.replicate (1 + 1) 1 ++ []) := by
  simp [depthRates]

theorem unitSimplexIntegral : (∫ x in triangle, simplexExp 0 0 0 x) = 1 / 2 := by
  open _root_.D5.S3.Quantum.Measurement.ConditionalSubentropyGuessingBound in
  have htriangle : triangle = simplexCoords (2 + 1) := by
    ext x
    change (0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1) ↔
      (∀ i : Fin 2, 0 ≤ x i) ∧ ∑ i : Fin 2, x i ≤ 1
    simp [Fin.forall_fin_two, Fin.sum_univ_two, and_assoc]
  have hvol : volume triangle = ((2 : ℝ≥0∞)⁻¹) := by
    rw [htriangle]
    simpa [Nat.factorial_succ] using simplex_volume 2
  simp [simplexExp, measureReal_def, hvol, div_eq_inv_mul]

private theorem zeroLimitRejected : ¬ limitArena.Law zeroReadout := by
  intro h
  have hlim := h 0 0 (a := 1) (b := 1) (v := 1) one_pos (by norm_num)
    1 unitDepthRates (by simp) 0 0 0 (fun _ => 0) (by simp)
  have hlim' : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 (1 / 2)) := by
    simp [zeroReadout, realize, reciprocalProduct, unitSimplexIntegral] at hlim
  have hz := tendsto_nhds_unique hlim' (tendsto_const_nhds (x := (0 : ℝ)))
  norm_num at hz

private theorem exists_nonzero_unit_mass :
    ∃ k : ℕ, 0 < k ∧ higherRemainderMass 0 k 2 1 (fun _ => 1) ≠ 0 := by
  have hlim := threeGapSplitting_fixedTail_critical_limit 0 0 (a := 1) (b := 1) (v := 1)
    one_pos (by norm_num) 1 unitDepthRates (by simp) 0 0 0 (fun _ => 0) (by simp)
  have heq (k : ℕ) : splitTripleGapVector 1 0 0 0 (fun _ : Fin 0 => 0) k = (fun _ => 1) := by
    funext i
    have hz : splitTripleGapVector 1 0 0 0 (fun _ : Fin 0 => 0) k 0 = 1 := by
      simp [splitTripleGapVector]
    have ho : splitTripleGapVector 1 0 0 0 (fun _ : Fin 0 => 0) k (Fin.succ 0) = 1 := by
      simp only [splitTripleGapVector, zero_div, Real.exp_zero, mul_one, Real.sqrt_one,
        Fin.cons_succ, Fin.cons_zero]
    have ht : splitTripleGapVector 1 0 0 0 (fun _ : Fin 0 => 0) k (Fin.succ (Fin.succ 0)) = 1 := by
      simp only [splitTripleGapVector, zero_div, Real.exp_zero, mul_one, Real.sqrt_one,
        Fin.cons_succ, Fin.cons_zero]
    fin_cases i
    · exact hz
    · exact ho
    · exact ht
  have hlim' : Tendsto (fun k : ℕ => higherRemainderMass 0 k 2 1 (fun _ => 1) / (k : ℝ) ^ 3)
      atTop (𝓝 (1 / 2)) := by
    simpa [heq, reciprocalProduct, unitSimplexIntegral] using hlim
  have hpos := hlim'.eventually_const_lt (show (0 : ℝ) < 1 / 2 by norm_num)
  exact ((eventually_gt_atTop (0 : ℕ)).and hpos).exists.imp fun k hk =>
    ⟨hk.1, fun h => by simpa [h] using hk.2⟩

private theorem zero_gap_mass (k : ℕ) (hk : 0 < k) :
    higherRemainderMass 0 k 2 1 (fun _ => 0) = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  unfold higherRemainderMass
  suffices
      (∫ u in Ioi (0 : ℝ), gapRemainder (j + 1) 2 (fun _ => 0) u *
        depthRemainder 0 (2 + (j + 1) + 1) 1 (u ^ 2)) = ∫ _ in Ioi (0 : ℝ), (0 : ℝ) by
    rw [this]
    simp
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  dsimp only
  rw [gapRemainder_eq_positiveRemainder (j + 1) 2 _ _ (mem_Ioi.mp hu)]
  simp [List.ofFn_succ, positiveRemainder.eq_3, positiveRemainder.eq_2]

def limitFamily :
    Registration limitArena (type_of% @threeGapSplitting_fixedTail_critical_limit) where
  actual := massReadout
  bridge := Iff.rfl
  variation := ⟨@threeGapSplitting_fixedTail_critical_limit, zeroReadout, zeroLimitRejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity limitArena.Law
    massReadout zeroReadout zeroLimitRejected
  dependence := by
    intro _
    obtain ⟨k, hk, hne⟩ := exists_nonzero_unit_mass
    refine ⟨⟨0, 0, 1, k⟩, (fun _ => 0), (fun _ => 1), fun h => hne ?_⟩
    exact h.symm.trans (zero_gap_mass k hk)

def limitAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@threeGapSplitting_fixedTail_critical_limit) (Realization splitSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.NymanThreeGapSplitting.limitAudit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanThreeGapSplitting.limitFamily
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
    owner := `D5.S3.Analytic.ShiftedXiPoisson.NymanThreeGapSplitting
    definition := none
    coordinates := #[0, 1, 2, 17]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "fn", "fn", "arg", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev convolutionSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℕ
    (fun _ => List ℝ) (fun _ => ℝ)

private def convolutionReadout : Realization convolutionSignature :=
  realize convolutionSignature (fun _ n rates => positiveRemainder rates n 0) (fun e => nomatch e)

private def convolutionIntervention : Realization convolutionSignature :=
  realize convolutionSignature (fun _ _ _ => 0) (fun e => nomatch e)

private def convolutionArena : Arena where
  signature := convolutionSignature
  Law R := ∀ (r : ℝ) (rates : List ℝ) (n : ℕ),
    R.readout () n (r :: rates) =
      ∑ i ∈ Finset.range (n + 1), r ^ i * positiveRemainder rates (n - i) 0

private theorem convolutionInterventionRejected :
    ¬ convolutionArena.Law convolutionIntervention := by
  intro h
  have hzero := h 0 [] 0
  norm_num [convolutionIntervention, realize, positiveRemainder.eq_1, reciprocalProduct] at hzero

def convolutionFamily : Registration convolutionArena (type_of% @homogeneous_cons) where
  actual := convolutionReadout
  bridge := Iff.rfl
  variation := ⟨homogeneous_cons, convolutionIntervention, convolutionInterventionRejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity convolutionArena.Law
    convolutionReadout convolutionIntervention convolutionInterventionRejected
  dependence := by
    intro _
    refine ⟨(1 : ℕ), [0], [1], ?_⟩
    change positiveRemainder [0] 1 0 ≠ positiveRemainder [1] 1 0
    simpa only [_root_.D5.S3.Analytic.ShiftedXiPoisson.NymanTwoGapSplitting.singleton,
      zero_mul, add_zero, inv_one, mul_one, pow_one] using (zero_ne_one : (0 : ℝ) ≠ 1)

def convolutionAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@homogeneous_cons) (Realization convolutionSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.NymanThreeGapSplitting.convolutionAudit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanThreeGapSplitting.convolutionFamily
  realizationSource := none
  generated := false
  arena := .source ⟨convolutionArena⟩
  objectArena := .source ⟨convolutionArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source convolutionArena ⟨convolutionFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some
    (realize convolutionSignature convolutionReadout.readout convolutionReadout.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.NymanThreeGapSplitting
    definition := none
    coordinates := #[2]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanThreeGapSplitting
