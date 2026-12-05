import D5.S3.Analytic.ShiftedXiPoisson.NymanFiniteScaleTail
import D5.S3.Quantum.Measurement.ConditionalSubentropyGuessingBound
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The integrated remainder as a readout at varying gap dimension. -/

set_option autoImplicit false

open LeanInformationAudit Filter MeasureTheory Set
open scoped Topology ENNReal

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanFiniteScaleTail

open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanFiniteScaleTail
open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanApproachingTail (approachingTripleGapVector)
open _root_.D5.S3.Quantum.Measurement.ConditionalSubentropyGuessingBound
  (simplexCoords simplex_volume)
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
    (fun p => Fin (p.2.1 + 3 + 1) → ℝ) (fun _ => ℝ)

private def massReadout : Realization splitSignature :=
  realize splitSignature
    (fun _ p gaps => higherRemainderMass p.1 p.2.2.2 (p.2.1 + 3) p.2.2.1 gaps)
    (fun e => nomatch e)

private def zeroReadout : Realization splitSignature :=
  realize splitSignature (fun _ _ _ => 0) (fun e => nomatch e)

private def limitArena : Arena where
  signature := splitSignature
  Law R := ∀ (m N : ℕ) {a b v : ℝ}, 0 < a → b * v = 1 →
    ∀ (d : ℕ) {depthTail : List ℝ},
    (depthRates m a).Perm (List.replicate (d + 1) b ++ depthTail) →
    (∀ r ∈ depthTail, r < b) → ∀ (α β γ : ℝ) (q : Fin N → ℝ),
    (∀ j, (q j) ^ 2 < v) → ∀ r : ℕ → ℝ,
    (∀ k, 0 ≤ r k) → (∀ k, r k ≤ 1) → ∀ {lam : ℝ}, 0 ≤ lam →
    Tendsto (fun k : ℕ => (k : ℝ) * (1 - r k)) atTop (𝓝 lam) →
    let C := (a ^ m)⁻¹ * b ^ (N + 3) * reciprocalProduct (depthTail.map (· / b)) (-1) *
      reciprocalProduct ((List.ofFn fun j => (q j) ^ 2).map (· / v)) (-1) /
      (Real.sqrt b * (d.factorial : ℝ) * 2)
    Tendsto (fun k : ℕ => R.readout () ⟨m, N, a, k⟩ (approachingTripleGapVector v α β γ r q k) /
      (k : ℝ) ^ (d + 3)) atTop
      (𝓝 (b * C / 3 * tetrahedronAverage α β γ (-lam)))

private theorem unitDepthRates :
    (depthRates 0 1).Perm (List.replicate (1 + 1) 1 ++ []) := by
  simp [depthRates]

private def unitGaps (k : ℕ) : Fin 4 → ℝ :=
  approachingTripleGapVector 1 0 0 0 (fun _ => 1) (fun _ : Fin 0 => 0) k

private theorem unitAverage : tetrahedronAverage 0 0 0 0 = 1 := by
  have hvol : volume tetrahedron = (6 : ℝ≥0∞)⁻¹ := by
    change volume (simplexCoords (3 + 1)) = _
    simpa [Nat.factorial_succ] using simplex_volume 3
  simp [tetrahedronAverage, tetrahedronExp, measureReal_def, hvol]

private theorem unit_tail_scale :
    Tendsto (fun k : ℕ => (k : ℝ) * (1 - (1 : ℝ))) atTop (𝓝 0) := by
  simp

private theorem zeroLimitRejected : ¬ limitArena.Law zeroReadout := by
  intro h
  have hlim := h 0 0 (a := 1) (b := 1) (v := 1) one_pos (by norm_num)
    1 unitDepthRates (by simp) 0 0 0 (fun _ => 0) (by simp)
    (fun _ => 1) (by simp) (by simp) (lam := 0) le_rfl unit_tail_scale
  have hlim' : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 (1 / 6)) := by
    norm_num [zeroReadout, realize, reciprocalProduct, unitAverage] at hlim
    exact hlim
  have hz := tendsto_nhds_unique hlim' (tendsto_const_nhds (x := (0 : ℝ)))
  norm_num at hz

private theorem exists_nonzero_unit_mass :
    ∃ k : ℕ, 0 < k ∧ higherRemainderMass 0 k 3 1 (unitGaps k) ≠ 0 := by
  have hlim := threeGapSplitting_finiteScaleTail_critical_limit 0 0 (a := 1) (b := 1) (v := 1)
    one_pos (by norm_num) 1 unitDepthRates (by simp) 0 0 0 (fun _ => 0) (by simp)
    (fun _ => 1) (by simp) (by simp) (lam := 0) le_rfl unit_tail_scale
  have hlim' : Tendsto (fun k : ℕ => higherRemainderMass 0 k 3 1 (unitGaps k) / (k : ℝ) ^ 4)
      atTop (𝓝 (1 / 6)) := by
    norm_num [unitGaps, reciprocalProduct, unitAverage] at hlim ⊢
    exact hlim
  have hpos := hlim'.eventually_const_lt (show (0 : ℝ) < 1 / 6 by norm_num)
  exact ((eventually_gt_atTop (0 : ℕ)).and hpos).exists.imp fun k hk =>
    ⟨hk.1, fun h => by simpa [h] using hk.2⟩

private theorem zero_gap_mass (k : ℕ) (hk : 0 < k) :
    higherRemainderMass 0 k 3 1 (fun _ => 0) = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  unfold higherRemainderMass
  suffices
      (∫ u in Ioi (0 : ℝ), gapRemainder (j + 1) 3 (fun _ => 0) u *
        depthRemainder 0 (3 + (j + 1) + 1) 1 (u ^ 2)) = ∫ _ in Ioi (0 : ℝ), (0 : ℝ) by
    rw [this]
    simp
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  dsimp only
  rw [gapRemainder_eq_positiveRemainder (j + 1) 3 _ _ (mem_Ioi.mp hu)]
  simp [List.ofFn_succ, positiveRemainder.eq_3, positiveRemainder.eq_2]

def limitFamily :
    Registration limitArena (type_of% @threeGapSplitting_finiteScaleTail_critical_limit) where
  actual := massReadout
  bridge := Iff.rfl
  variation := ⟨@threeGapSplitting_finiteScaleTail_critical_limit, zeroReadout, zeroLimitRejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity limitArena.Law
    massReadout zeroReadout zeroLimitRejected
  dependence := by
    intro _
    obtain ⟨k, hk, hne⟩ := exists_nonzero_unit_mass
    refine ⟨⟨0, 0, 1, k⟩, (fun _ => 0), unitGaps k, fun h => hne ?_⟩
    exact h.symm.trans (zero_gap_mass k hk)

def limitAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@threeGapSplitting_finiteScaleTail_critical_limit) (Realization splitSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.NymanFiniteScaleTail.limitAudit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanFiniteScaleTail.limitFamily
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
    owner := `D5.S3.Analytic.ShiftedXiPoisson.NymanFiniteScaleTail
    definition := none
    coordinates := #[0, 1, 2, 23]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body",
        "fn", "fn", "arg", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanFiniteScaleTail
