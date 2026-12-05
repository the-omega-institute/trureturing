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

end Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanTwoGapFixedTail
