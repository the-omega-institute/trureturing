import D5.S3.Analytic.ShiftedXiPoisson.NymanMovingRadius
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Dependent readouts of the integrated remainder before and after dilation. -/

set_option autoImplicit false

open LeanInformationAudit Filter MeasureTheory Set
open scoped Topology

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanMovingRadius

open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanMovingRadius
open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanFiniteGapMovingDepth
  (depthRates depthRemainder positiveRemainder reciprocalProduct)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanHigherGapCorrections
  (gapRemainder higherRemainderMass higher_gap_recurrence)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanCriticalPairing
  (finite_gap_series_critical_pairing gapRemainder_eq_positiveRemainder)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

private abbrev RemainderParameters := Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, ℝ

private abbrev remainderSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature RemainderParameters
    (fun inputs => Fin (inputs.2.2.1 + 1) → ℝ) (fun _ => ℝ)

private def massReadout : Realization remainderSignature :=
  realize remainderSignature
    (fun _ inputs p => higherRemainderMass inputs.1 inputs.2.1 inputs.2.2.1 inputs.2.2.2 p)
    (fun e => nomatch e)

private def negativeReadout : Realization remainderSignature :=
  realize remainderSignature (fun _ _ _ => -1) (fun e => nomatch e)

private theorem unitDepthRates :
    (depthRates 0 1).Perm (List.replicate (1 + 1) 1 ++ []) := by
  simp [depthRates]

private theorem unitGapRates :
    (List.ofFn (fun _ : Fin 1 => (1 : ℝ) ^ 2)).Perm (List.replicate (0 + 1) 1 ++ []) := by
  simp [List.ofFn_succ]

private theorem exists_nonzero_unit_mass :
    ∃ k : ℕ, 0 < k ∧ higherRemainderMass 0 k 0 1 (fun _ => 1) ≠ 0 := by
  have hlim := (finite_gap_series_critical_pairing 0 0 (a := 1) one_pos (fun _ => 1)
    (b := 1) (v := 1) one_pos (by norm_num) 1 0 unitDepthRates unitGapRates
    (by simp) (by simp)).2.1
  have hlim' : Tendsto (fun k : ℕ => higherRemainderMass 0 k 0 1 (fun _ => 1) / (k : ℝ))
      atTop (𝓝 1) := by
    simpa [reciprocalProduct] using hlim
  have hpos := hlim'.eventually_const_lt (show (0 : ℝ) < 1 by norm_num)
  exact ((eventually_gt_atTop (0 : ℕ)).and hpos).exists.imp fun k hk =>
    ⟨hk.1, fun h => by simpa [h] using hk.2⟩

private theorem zero_gap_mass (k : ℕ) (hk : 0 < k) :
    higherRemainderMass 0 k 0 1 (fun _ => 0) = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  unfold higherRemainderMass
  have hzero : (∫ u in Ioi (0 : ℝ), gapRemainder (j + 1) 0 (fun _ => 0) u *
      depthRemainder 0 (0 + (j + 1) + 1) 1 (u ^ 2)) = ∫ _ in Ioi (0 : ℝ), (0 : ℝ) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    change gapRemainder (j + 1) 0 (fun _ => 0) u * _ = 0
    rw [gapRemainder_eq_positiveRemainder _ _ _ _ (mem_Ioi.mp hu)]
    simp [List.ofFn_succ, positiveRemainder]
  rw [hzero]
  simp

private def boundsArena : Arena where
  signature := remainderSignature
  Law R := ∀ (m k n : ℕ) {a c : ℝ}, 0 < a → 0 < c → ∀ p : Fin (n + 1) → ℝ,
    min c c⁻¹ * (c ^ 2) ^ k * higherRemainderMass m k n a p ≤
      R.readout () ⟨m, k, n, a⟩ (fun i => c * p i) ∧
    higherRemainderMass m k n a (fun i => c * p i) ≤
      max c c⁻¹ * (c ^ 2) ^ k * higherRemainderMass m k n a p

private theorem negativeBoundsRejected : ¬ boundsArena.Law negativeReadout := by
  intro h
  have hl := (h 0 1 0 (a := 1) (c := 1) one_pos one_pos (fun _ => 1)).1
  change min (1 : ℝ) 1⁻¹ * (1 ^ 2) ^ (1 : ℕ) *
    higherRemainderMass 0 1 0 1 (fun _ => 1) ≤ -1 at hl
  simp only [inv_one, min_self, one_pow, one_mul] at hl
  have hn := ((higher_gap_recurrence 0 0 (a := 1) one_pos (fun _ => 1)).2 0).2.1
  linarith only [hl, hn]

def boundsFamily : Registration boundsArena (type_of% @higherRemainderMass_dilate_bounds) where
  actual := massReadout
  bridge := Iff.rfl
  variation := ⟨@higherRemainderMass_dilate_bounds, negativeReadout, negativeBoundsRejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity boundsArena.Law
    massReadout negativeReadout negativeBoundsRejected
  dependence := by
    intro _
    obtain ⟨k, hk, hne⟩ := exists_nonzero_unit_mass
    refine ⟨⟨0, k, 0, 1⟩, (fun _ => 0), (fun _ => 1), fun h => hne ?_⟩
    exact h.symm.trans (zero_gap_mass k hk)

private abbrev LimitParameters := Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℝ, ℕ

private abbrev limitSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature LimitParameters
    (fun inputs => Fin (inputs.2.1 + 1) → ℝ) (fun _ => ℝ)

private def limitReadout : Realization limitSignature :=
  realize limitSignature
    (fun _ inputs p => higherRemainderMass inputs.1 inputs.2.2.2 inputs.2.1 inputs.2.2.1 p)
    (fun e => nomatch e)

private def zeroReadout : Realization limitSignature :=
  realize limitSignature (fun _ _ _ => 0) (fun e => nomatch e)

private def limitArena : Arena where
  signature := limitSignature
  Law R := ∀ (m n : ℕ) {a : ℝ}, 0 < a → ∀ (p : Fin (n + 1) → ℝ) {b v : ℝ},
    b * v = 1 → ∀ (d g : ℕ) {depthTail gapTail : List ℝ},
    (depthRates m a).Perm (List.replicate (d + 1) b ++ depthTail) →
    (List.ofFn fun i => (p i) ^ 2).Perm (List.replicate (g + 1) v ++ gapTail) →
    (∀ r ∈ depthTail, r < b) → (∀ r ∈ gapTail, r < v) →
    ∀ (u : ℕ → ℝ), (∀ k, 0 < u k) → Tendsto u atTop (𝓝 1) →
    let C := (a ^ m)⁻¹ * b ^ (n + 1) *
      reciprocalProduct (depthTail.map (· / b)) (-1) *
      reciprocalProduct (gapTail.map (· / v)) (-1) /
      (Real.sqrt b * (d.factorial : ℝ) * (g.factorial : ℝ))
    Tendsto (fun k : ℕ => R.readout () ⟨m, n, a, k⟩ (fun i => u k * p i) /
      (((u k) ^ 2) ^ k * (k : ℝ) ^ (d + g))) atTop (𝓝 C)

private theorem zeroLimitRejected : ¬ limitArena.Law zeroReadout := by
  intro h
  have hlim := h 0 0 (a := 1) one_pos (fun _ => 1) (b := 1) (v := 1)
    (by norm_num) 1 0 unitDepthRates unitGapRates (by simp) (by simp)
    (fun _ => 1) (fun _ => one_pos) tendsto_const_nhds
  have hlim' : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 1) := by
    simp [zeroReadout, realize, reciprocalProduct] at hlim
  have hz := tendsto_nhds_unique hlim' (tendsto_const_nhds (x := (0 : ℝ)))
  norm_num at hz

def limitFamily :
    Registration limitArena (type_of% @higherRemainderMass_moving_critical_limit) where
  actual := limitReadout
  bridge := Iff.rfl
  variation := ⟨@higherRemainderMass_moving_critical_limit, zeroReadout, zeroLimitRejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity limitArena.Law
    limitReadout zeroReadout zeroLimitRejected
  dependence := by
    intro _
    obtain ⟨k, hk, hne⟩ := exists_nonzero_unit_mass
    refine ⟨⟨0, 0, 1, k⟩, (fun _ => 0), (fun _ => 1), fun h => hne ?_⟩
    exact h.symm.trans (zero_gap_mass k hk)

def boundsAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@higherRemainderMass_dilate_bounds) (Realization remainderSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.NymanMovingRadius.boundsAudit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanMovingRadius.boundsFamily
  realizationSource := none
  generated := false
  arena := .source ⟨boundsArena⟩
  objectArena := .source ⟨boundsArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source boundsArena ⟨boundsFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize remainderSignature massReadout.readout massReadout.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.NymanMovingRadius
    definition := none
    coordinates := #[0, 1, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def limitAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@higherRemainderMass_moving_critical_limit) (Realization limitSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.NymanMovingRadius.limitAudit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanMovingRadius.limitFamily
  realizationSource := none
  generated := false
  arena := .source ⟨limitArena⟩
  objectArena := .source ⟨limitArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source limitArena ⟨limitFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize limitSignature limitReadout.readout limitReadout.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.NymanMovingRadius
    definition := none
    coordinates := #[0, 1, 2, 20]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "fn", "arg", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanMovingRadius
