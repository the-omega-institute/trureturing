/- GID: D5/S3/Geometry/ProbabilityTransport/AdaptiveOffsetBudget
   generality: G
   mirror-B: D5/B/S3/Geometry/ProbabilityTransport/AdaptiveOffsetBudget
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Local ambiguity from fewer adaptive readings than cells. -/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Topology.MetricSpace.Basic
import all D5.S3.Geometry.ProbabilityTransport.ThreeClockDelay
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.Linarith

/-! A square matrix on a fixed adaptive history gives a local lower bound for joint recovery. -/

set_option autoImplicit false

public section

namespace D5.S3.Geometry.ProbabilityTransport.AdaptiveOffsetBudget

open scoped Matrix Topology

noncomputable section

variable {n : ℕ}

/-- Exact adaptive history for an offset-dependent coefficient row at each command. -/
def transcript (coefficient : ℝ → ℝ → Fin n → ℝ) (step : List ℝ → ℝ)
    (p : Fin n → ℝ) (offset : ℝ) : ℕ → List ℝ
  | 0 => []
  | m + 1 =>
      let history := transcript coefficient step p offset m
      history ++ [coefficient (step history) offset ⬝ᵥ p]

private def fixedRows (coefficient : ℝ → ℝ → Fin n → ℝ) (step : List ℝ → ℝ)
    (p : Fin n → ℝ) (offset : ℝ) (budget : ℕ) (y : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i.val < budget then
    coefficient (step (transcript coefficient step p offset i.val)) y j
    else if i.val = budget then 1 else 0

private theorem continuousAt_fixedRows (coefficient : ℝ → ℝ → Fin n → ℝ)
    (step : List ℝ → ℝ) (p : Fin n → ℝ) (x : ℝ) (budget : ℕ)
    (h : ∀ i < budget, ∀ j, ContinuousAt (fun y =>
      coefficient (step (transcript coefficient step p x i)) y j) x) :
    ContinuousAt (fixedRows coefficient step p x budget) x := by
  refine continuousAt_pi' fun i => continuousAt_pi' fun j => ?_
  by_cases hi : i.val < budget
  · simpa only [fixedRows, ite_eq_left hi] using h i.val hi j
  · simpa only [fixedRows, ite_eq_right hi] using
      (continuousAt_const : ContinuousAt (fun _ : ℝ => if i.val = budget then (1 : ℝ) else 0) x)

private theorem eventually_close_positive {f : ℝ → Fin n → ℝ} {x : ℝ}
    {p : Fin n → ℝ} (hf : ContinuousAt f x) (hfp : f x = p) (hp : ∀ j, 0 < p j)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x, ∀ j, 0 < f y j ∧ |f y j - p j| < ε := by
  apply Filter.eventually_all.mpr
  intro j
  have hvalue : ContinuousAt (fun y => f y j) x := (continuous_apply j).continuousAt.comp hf
  have hp' : 0 < f x j := by simpa only [hfp] using hp j
  have hclose : |f x j - p j| < ε := by simpa only [hfp, sub_self, abs_zero] using hε
  exact (hvalue.eventually (eventually_gt_nhds hp')).and
    ((hvalue.sub continuousAt_const).abs.eventually (eventually_lt_nhds hclose))

private theorem nearby_same_product (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    {bound offset ε : ℝ} (hA : IsUnit ((A offset).det) → ContinuousAt A offset)
    (p : Fin n → ℝ) (hp : ∀ j, 0 < p j)
    (hb : 0 < bound) (ho : |offset| ≤ bound) (hε : 0 < ε) :
    ∃ (q : Fin n → ℝ) (offset' : ℝ), |offset'| ≤ bound ∧ |offset' - offset| < ε ∧
      (∀ j, 0 < q j ∧ |q j - p j| < ε) ∧ (q ≠ p ∨ offset' ≠ offset) ∧
      A offset' *ᵥ q = A offset *ᵥ p := by
  classical
  by_cases hdet : IsUnit ((A offset).det)
  · have hContinuous := hA hdet
    let readings := A offset *ᵥ p
    let fit (z : ℝ) := (A z)⁻¹ *ᵥ readings
    have hFitOffset : fit offset = p := by
      dsimp [fit, readings]
      rw [Matrix.mulVec_mulVec, (A offset).nonsing_inv_mul hdet, Matrix.one_mulVec]
    have hInv : ContinuousAt (fun z => (A z)⁻¹) offset :=
      (continuousAt_matrix_inv (A offset)
        (by simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ hdet.ne_zero)).comp
          hContinuous
    have hMap : Continuous fun B : Matrix (Fin n) (Fin n) ℝ => B *ᵥ readings :=
      continuous_id.matrix_mulVec continuous_const
    have hFit : ContinuousAt fit offset := hMap.continuousAt.comp hInv
    have hNear := eventually_close_positive hFit hFitOffset hp hε
    have hDetNear : ∀ᶠ z in 𝓝 offset, (A z).det ≠ 0 :=
      (continuous_id.matrix_det.continuousAt.comp hContinuous).eventually_ne hdet.ne_zero
    obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp (hNear.and hDetNear)
    obtain ⟨z, hz, hdist, hne⟩ := ThreeClockDelay.interval_has_nearby_point hb ho (lt_min hε hr)
    have hMem : z ∈ Metric.ball offset r := by
      rw [Metric.mem_ball, Real.dist_eq]
      exact hdist.trans_le (min_le_right ε r)
    have hGood := hBall hMem
    refine ⟨fit z, z, hz, hdist.trans_le (min_le_left ε r), hGood.1, Or.inr hne, ?_⟩
    dsimp [fit, readings]
    rw [Matrix.mulVec_mulVec, (A z).mul_nonsing_inv (isUnit_iff_ne_zero.mpr hGood.2),
      Matrix.one_mulVec]
  · have hnoninj : ¬Function.Injective (A offset).mulVec :=
      fun h => hdet ((A offset).isUnit_iff_isUnit_det.mp (Matrix.mulVec_injective_iff_isUnit.mp h))
    obtain ⟨x, y, heq, hxy⟩ := Function.not_injective_iff.mp hnoninj
    let d := x - y
    have hd : d ≠ 0 := fun hz => hxy (sub_eq_zero.mp hz)
    have hker : A offset *ᵥ d = 0 := by simp only [d, Matrix.mulVec_sub, heq, sub_self]
    let fit (t : ℝ) (j : Fin n) := p j + t * d j
    have hFitZero : fit 0 = p := by funext j; simp [fit]
    have hFit : Continuous fit :=
      continuous_pi fun j => continuous_const.add (continuous_id.mul continuous_const)
    obtain ⟨r, hr, hBall⟩ :=
      Metric.mem_nhds_iff.mp (eventually_close_positive hFit.continuousAt hFitZero hp hε)
    have hHalf : r / 2 ∈ Metric.ball (0 : ℝ) r := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
      linarith
    refine ⟨fit (r / 2), offset, ho, by simpa, hBall hHalf, Or.inl ?_, ?_⟩
    · intro hEq
      apply hd
      funext j
      have h := congrFun hEq j
      change p j + r / 2 * d j = p j at h
      exact (mul_eq_zero.mp (add_left_cancel (h.trans (add_zero _).symm))).resolve_left
        (by linarith)
    · change A offset *ᵥ (p + (r / 2) • d) = _
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, hker, smul_zero, add_zero]

/-- Fewer than one reading per cell leaves an arbitrarily close distinct positive table and offset
pair on the same exact transcript. Continuity is only assumed at the one-reading deficit. -/
theorem adaptive_transcript_collision (coefficient : ℝ → ℝ → Fin n → ℝ)
    (step : List ℝ → ℝ) (budget : ℕ) (hbudget : budget < n)
    (p : Fin n → ℝ) (hp : ∀ j, 0 < p j) (hp1 : ∑ j, p j = 1)
    {b x ε : ℝ} (hb : 0 < b) (hx : |x| ≤ b) (hε : 0 < ε)
    (hcontinuous : budget + 1 = n → ∀ i < budget, ∀ j, ContinuousAt (fun y =>
      coefficient (step (transcript coefficient step p x i)) y j) x) :
    ∃ (q : Fin n → ℝ) (y : ℝ), (∑ j, q j) = 1 ∧
      |y| ≤ b ∧ |y - x| < ε ∧ (∀ j, 0 < q j ∧ |q j - p j| < ε) ∧
      (q ≠ p ∨ y ≠ x) ∧
      transcript coefficient step p x budget = transcript coefficient step q y budget := by
  have hRegular (hdet : IsUnit ((fixedRows coefficient step p x budget x).det)) :
      ContinuousAt (fixedRows coefficient step p x budget) x := by
    apply continuousAt_fixedRows coefficient step p x budget
    apply hcontinuous
    by_contra h
    let i : Fin n := ⟨budget + 1, by omega⟩
    apply hdet.ne_zero
    apply Matrix.det_eq_zero_of_row_eq_zero i
    intro j
    simp [fixedRows, i]
  obtain ⟨q, y, hy, hclose, htable, hdiff, hrows⟩ :=
    nearby_same_product (fixedRows coefficient step p x budget) hRegular p hp hb hx hε
  have hmass := congrFun hrows (⟨budget, hbudget⟩ : Fin n)
  have hq1 : ∑ j, q j = 1 := by
    simpa [Matrix.mulVec, dotProduct, fixedRows, hp1] using hmass
  refine ⟨q, y, hq1, hy, hclose, htable, hdiff, ?_⟩
  have replay (k : ℕ) (hk : k ≤ budget) :
      transcript coefficient step p x k = transcript coefficient step q y k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hhist := ih (by omega)
      have hrow := congrFun hrows (⟨k, by omega⟩ : Fin n)
      have hmean : coefficient (step (transcript coefficient step p x k)) y ⬝ᵥ q =
          coefficient (step (transcript coefficient step p x k)) x ⬝ᵥ p := by
        simpa [Matrix.mulVec, fixedRows, show k < budget by omega] using hrow
      rw [transcript, transcript, ← hhist, hmean]
  exact replay budget le_rfl

end

end D5.S3.Geometry.ProbabilityTransport.AdaptiveOffsetBudget
