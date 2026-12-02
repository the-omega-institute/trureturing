/- GID: D5/S3/Geometry/ProbabilityTransport/ThreeClockDelay
   generality: G
   mirror-B: D5/B/S3/Geometry/ProbabilityTransport/ThreeClockDelay
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Three-clock reconstruction with an unknown shared delay offset. -/

module

public import D5.S3.Geometry.ProbabilityTransport.ThreeClockDecoder
import all D5.S3.Geometry.ProbabilityTransport.ThreeClockDecoder
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! Exact population means at commanded delays with an unknown common offset. -/

set_option autoImplicit false

public section

namespace D5.S3.Geometry.ProbabilityTransport.ThreeClockDelay

open scoped Matrix Matrix.Norms.Operator
open Filter Set Topology

open ThreeClockDecoder (cellRate margins readings selectedTime selectedCell)

noncomputable section

private def responseRow (command offset : ℝ) (cell : Fin 64) : ℝ :=
  Real.log 2 / Real.sqrt 2 *
    Real.sinh (max 0 ((command + offset) * (cellRate cell : ℝ) - Real.log 2))

/-- The exact first-prime mean at a commanded delay after a common signed offset. -/
def mean (p : Fin 64 → ℝ) (offset command : ℝ) : ℝ := responseRow command offset ⬝ᵥ p

/-- Each commanded delay may depend on the preceding exact means. -/
def transcript (step : List ℝ → ℝ) (p : Fin 64 → ℝ) (offset : ℝ) : ℕ → List ℝ
  | 0 => []
  | n + 1 =>
      let history := transcript step p offset n
      history ++ [mean p offset (step history)]

private def fixedRows (step : List ℝ → ℝ) (p : Fin 64 → ℝ) (offset : ℝ)
    (offset' : ℝ) : Matrix (Fin 64) (Fin 64) ℝ := fun i j =>
  if hi : i.val < 54 then responseRow (step (transcript step p offset i.val)) offset' j
  else margins ⟨i.val - 54, by omega⟩ j

private theorem continuous_fixedRows (step : List ℝ → ℝ) (p : Fin 64 → ℝ) (offset : ℝ) :
    Continuous (fixedRows step p offset) := by
  apply continuous_matrix
  intro i j
  by_cases hi : i.val < 54
  · simp only [fixedRows, dite_eq_left hi, responseRow]
    exact continuous_const.mul
      (Real.continuous_sinh.comp
        (continuous_const.max
          (((continuous_const.add continuous_id).mul continuous_const).sub continuous_const)))
  · simp only [fixedRows, dite_eq_right hi]
    exact continuous_const

private theorem eventually_close_positive {f : ℝ → Fin 64 → ℝ} {x : ℝ}
    {p : Fin 64 → ℝ} (hf : ContinuousAt f x) (hfp : f x = p) (hp : ∀ j, 0 < p j)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x, ∀ j, 0 < f y j ∧ |f y j - p j| < ε := by
  apply Filter.eventually_all.mpr
  intro j
  have hvalue : ContinuousAt (fun y => f y j) x := (continuous_apply j).continuousAt.comp hf
  have hp' : 0 < f x j := by simpa only [hfp] using hp j
  have hclose : |f x j - p j| < ε := by simpa only [hfp, sub_self, abs_zero] using hε
  exact (hvalue.eventually (eventually_gt_nhds hp')).and
    ((hvalue.sub continuousAt_const).abs.eventually (eventually_lt_nhds hclose))

private theorem interval_has_nearby_point {bound x ε : ℝ} (hb : 0 < bound)
    (hx : |x| ≤ bound) (hε : 0 < ε) :
    ∃ y, |y| ≤ bound ∧ |y - x| < ε ∧ y ≠ x := by
  obtain ⟨hl, hu⟩ := abs_le.mp hx
  by_cases hlt : x < bound
  · let r := min ε (bound - x) / 2
    have hr : 0 < r := div_pos (lt_min hε (sub_pos.mpr hlt)) (by norm_num)
    have hr₁ : 2 * r ≤ ε := by dsimp [r]; linarith [min_le_left ε (bound - x)]
    have hr₂ : 2 * r ≤ bound - x := by dsimp [r]; linarith [min_le_right ε (bound - x)]
    refine ⟨x + r, abs_le.mpr ⟨by linarith, by linarith⟩, ?_, by linarith⟩
    rw [add_sub_cancel_left, abs_of_pos hr]
    linarith
  · have heq : x = bound := le_antisymm hu (le_of_not_gt hlt)
    let r := min ε (2 * bound) / 2
    have hr : 0 < r := div_pos (lt_min hε (by linarith)) (by norm_num)
    have hr₁ : 2 * r ≤ ε := by dsimp [r]; linarith [min_le_left ε (2 * bound)]
    have hr₂ : 2 * r ≤ 2 * bound := by dsimp [r]; linarith [min_le_right ε (2 * bound)]
    refine ⟨x - r, abs_le.mpr ⟨by linarith, by linarith⟩, ?_, by linarith⟩
    rw [sub_sub_cancel_left, abs_neg, abs_of_pos hr]
    linarith

private theorem nearby_same_product (A : ℝ → Matrix (Fin 64) (Fin 64) ℝ) (hA : Continuous A)
    (p : Fin 64 → ℝ) (hp : ∀ j, 0 < p j) {bound offset ε : ℝ}
    (hb : 0 < bound) (ho : |offset| ≤ bound) (hε : 0 < ε) :
    ∃ (q : Fin 64 → ℝ) (offset' : ℝ), |offset'| ≤ bound ∧ |offset' - offset| < ε ∧
      (∀ j, 0 < q j ∧ |q j - p j| < ε) ∧ (q ≠ p ∨ offset' ≠ offset) ∧
      A offset' *ᵥ q = A offset *ᵥ p := by
  classical
  by_cases hdet : IsUnit ((A offset).det)
  · let readings := A offset *ᵥ p
    let fit (z : ℝ) := (A z)⁻¹ *ᵥ readings
    have hFitOffset : fit offset = p := by
      dsimp [fit, readings]
      rw [Matrix.mulVec_mulVec, (A offset).nonsing_inv_mul hdet, Matrix.one_mulVec]
    have hInv : ContinuousAt (fun z => (A z)⁻¹) offset :=
      (continuousAt_matrix_inv (A offset)
        (by simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ hdet.ne_zero)).comp
          hA.continuousAt
    have hMap : Continuous fun B : Matrix (Fin 64) (Fin 64) ℝ => B *ᵥ readings :=
      continuous_id.matrix_mulVec continuous_const
    have hFit : ContinuousAt fit offset := hMap.continuousAt.comp hInv
    have hNear := eventually_close_positive hFit hFitOffset hp hε
    have hDetNear : ∀ᶠ z in 𝓝 offset, (A z).det ≠ 0 :=
      hA.matrix_det.continuousAt.eventually_ne hdet.ne_zero
    obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp (hNear.and hDetNear)
    obtain ⟨z, hz, hdist, hne⟩ := interval_has_nearby_point hb ho (lt_min hε hr)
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
    let fit (t : ℝ) (j : Fin 64) := p j + t * d j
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

/-- With a common unknown delay in a nondegenerate interval, at most 54 exact adaptive
means fail to determine a strictly positive table and its delay offset even locally. -/
theorem adaptive_readings_with_delay_not_injective (step : List ℝ → ℝ) (n : ℕ) (hn : n ≤ 54)
    (p : Fin 64 → ℝ) (hp : ∀ j, 0 < p j) {bound offset ε : ℝ}
    (hb : 0 < bound) (ho : |offset| ≤ bound) (hε : 0 < ε) :
    ∃ (q : Fin 64 → ℝ) (offset' : ℝ), margins *ᵥ q = margins *ᵥ p ∧
      |offset'| ≤ bound ∧ |offset' - offset| < ε ∧
      (∀ j, 0 < q j ∧ |q j - p j| < ε) ∧ (q ≠ p ∨ offset' ≠ offset) ∧
      transcript step p offset n = transcript step q offset' n := by
  obtain ⟨q, offset', hbound, hclose, htable, hdiff, hrows⟩ :=
    nearby_same_product (fixedRows step p offset) (continuous_fixedRows step p offset)
      p hp hb ho hε
  refine ⟨q, offset', ?_, hbound, hclose, htable, hdiff, ?_⟩
  · funext i
    have h := congrFun hrows (⟨54 + i.val, by omega⟩ : Fin 64)
    simpa [Matrix.mulVec, fixedRows, show ¬54 + i.val < 54 by omega] using h
  · induction n with
    | zero => rfl
    | succ n ih =>
      have hhist := ih (by omega)
      have h := congrFun hrows (⟨n, by omega⟩ : Fin 64)
      have hmean : mean q offset' (step (transcript step p offset n)) =
          mean p offset (step (transcript step p offset n)) := by
        simpa [Matrix.mulVec, fixedRows, mean, show n < 54 by omega] using h
      rw [transcript, transcript, ← hhist, hmean]

/-- Allowed magnitude of the shared calibration offset in the explicit design. -/
def offsetBound : ℝ := 1 / 10 ^ 10

private abbrev topCell : Fin 64 := 63

private def firstJump : ℝ := Real.log 2 / (cellRate topCell : ℝ)

private def secondJump : ℝ := selectedTime 0

/-- Move the first of the 54 fixed commands just below the second jump. -/
def mainCommand (i : Fin 54) : ℝ :=
  selectedTime i - if i = 0 then 2 * offsetBound else 0

/-- An additional command midway between the first two jumps. -/
def extraCommand : ℝ := (firstJump + secondJump) / 2

private theorem rate_bounds_rat : ∀ c : Fin 64, (37 / 50 : ℚ) ≤ cellRate c ∧ cellRate c ≤ 1 := by
  decide +kernel

private theorem rate_bounds (c : Fin 64) : (37 / 50 : ℝ) ≤ (cellRate c : ℝ) ∧
    (cellRate c : ℝ) ≤ 1 := by
  have h := rate_bounds_rat c
  have hlo : ((37 / 50 : ℚ) : ℝ) ≤ (cellRate c : ℝ) := Rat.cast_le.mpr h.1
  exact ⟨by simpa only [Rat.cast_div, Rat.cast_ofNat] using hlo, by exact_mod_cast h.2⟩

private theorem rate_positive (c : Fin 64) : 0 < (cellRate c : ℝ) := by
  linarith [(rate_bounds c).1]

private theorem first_rate : (cellRate topCell : ℝ) = 387 / 512 := by
  rw [show cellRate topCell = 387 / 512 by decide +kernel]
  norm_num

private theorem second_rate : (cellRate (selectedCell 0) : ℝ) = 1837 / 2432 := by
  rw [show cellRate (selectedCell 0) = 1837 / 2432 by decide +kernel]
  norm_num

private theorem second_rate_upper_rat : ∀ c : Fin 64, c ≠ topCell →
    cellRate c ≤ cellRate (selectedCell 0) := by decide +kernel

private theorem second_rate_upper {c : Fin 64} (hc : c ≠ topCell) :
    (cellRate c : ℝ) ≤ (cellRate (selectedCell 0) : ℝ) := by
  exact_mod_cast second_rate_upper_rat c hc

private theorem log_pos : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]

private theorem selectedTime_bounds (i : Fin 54) :
    0 ≤ selectedTime i ∧ selectedTime i ≤ 19 / 20 := by
  unfold selectedTime
  refine ⟨div_nonneg log_pos.le (rate_positive _).le, (div_le_iff₀ (rate_positive _)).2 ?_⟩
  linarith [Real.log_two_lt_d9, (rate_bounds (selectedCell i)).1]

private theorem firstJump_positive : 0 < firstJump := div_pos log_pos (rate_positive _)

private theorem jump_gap : 4 * offsetBound < secondJump - firstJump := by
  unfold secondJump selectedTime firstJump offsetBound
  rw [first_rate, second_rate]
  linarith [Real.log_two_gt_d9]

private theorem command_order : extraCommand < mainCommand 0 := by
  change (firstJump + secondJump) / 2 < secondJump - 2 * offsetBound
  linarith [jump_gap]

private theorem early_windows {offset : ℝ} (hoff : |offset| ≤ offsetBound) :
    firstJump < extraCommand + offset ∧
      extraCommand + offset < mainCommand 0 + offset ∧ mainCommand 0 + offset < secondJump := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp hoff
  refine ⟨?_, add_lt_add_left command_order _, ?_⟩
  · unfold extraCommand
    linarith [jump_gap]
  · change secondJump - 2 * offsetBound + offset < secondJump
    linarith [show 0 < offsetBound by norm_num [offsetBound]]

private theorem mean_in_first_window (p : Fin 64 → ℝ) (offset command : ℝ)
    (hlo : firstJump < command + offset) (hhi : command + offset < secondJump) :
    mean p offset command = (Real.log 2 / Real.sqrt 2) *
      Real.sinh ((command + offset) * (cellRate topCell : ℝ) - Real.log 2) * p topCell := by
  have hlo' : Real.log 2 < (command + offset) * (cellRate topCell : ℝ) :=
    (div_lt_iff₀ (rate_positive _)).mp hlo
  have hhi' : (command + offset) * (cellRate (selectedCell 0) : ℝ) < Real.log 2 :=
    (lt_div_iff₀ (rate_positive _)).mp hhi
  have htime : 0 ≤ command + offset := firstJump_positive.le.trans hlo.le
  unfold mean dotProduct
  rw [Finset.sum_eq_single topCell]
  · simp [responseRow, max_eq_right (sub_nonneg.mpr hlo'.le)]
  · intro c _ hc
    have hp : (command + offset) * (cellRate c : ℝ) ≤ Real.log 2 :=
      (mul_le_mul_of_nonneg_left (second_rate_upper hc) htime).trans hhi'.le
    simp [responseRow, max_eq_left (sub_nonpos.mpr hp)]
  · simp


private theorem sinh_two_points {a b u v p q : ℝ} (hab : a < b) (hp : 0 < p) (hq : 0 < q)
    (hfirst : p * Real.sinh (a + u) = q * Real.sinh (a + v))
    (hsecond : p * Real.sinh (b + u) = q * Real.sinh (b + v)) : u = v := by
  let X := p * Real.exp u - q * Real.exp v
  let Y := p * Real.exp (-u) - q * Real.exp (-v)
  have hlinear (t : ℝ) (ht : p * Real.sinh (t + u) = q * Real.sinh (t + v)) :
      Real.exp t * X - Real.exp (-t) * Y = 0 := by
    simp only [Real.sinh_eq, neg_add_rev, Real.exp_add] at ht
    dsimp [X, Y]
    linear_combination 2 * ht
  have ha := hlinear a hfirst
  have hb := hlinear b hsecond
  have hdet : 0 < Real.exp (-a) * Real.exp b - Real.exp (-b) * Real.exp a := by
    rw [← Real.exp_add, ← Real.exp_add, sub_pos, Real.exp_lt_exp]
    linarith
  have hX : X = 0 := by
    refine (mul_eq_zero.mp ?_).resolve_left hdet.ne'
    linear_combination Real.exp (-a) * hb - Real.exp (-b) * ha
  have hY : Y = 0 := by
    rw [hX, mul_zero, zero_sub, neg_eq_zero] at ha
    exact (mul_eq_zero.mp ha).resolve_left (Real.exp_ne_zero _)
  have hPlus := sub_eq_zero.mp hX
  have hMinus := sub_eq_zero.mp hY
  have hMass : p * p = q * q := calc
    p * p = (p * Real.exp u) * (p * Real.exp (-u)) := by
      rw [mul_mul_mul_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    _ = (q * Real.exp v) * (q * Real.exp (-v)) := by rw [hPlus, hMinus]
    _ = q * q := by rw [mul_mul_mul_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hpq : p = q := by
    rcases le_total p q with hpq | hqp
    · exact le_antisymm hpq (le_of_not_gt fun h =>
        (mul_self_lt_mul_self hp.le h).ne hMass)
    · exact le_antisymm (le_of_not_gt fun h =>
        (mul_self_lt_mul_self hq.le h).ne hMass.symm) hqp
  rw [hpq] at hPlus
  exact Real.exp_injective (mul_left_cancel₀ hq.ne' hPlus)

private theorem offset_eq_of_two_means {p q : Fin 64 → ℝ} {x y : ℝ}
    (hp : 0 < p topCell) (hq : 0 < q topCell) (hx : |x| ≤ offsetBound) (hy : |y| ≤ offsetBound)
    (hfirst : mean p x extraCommand = mean q y extraCommand)
    (hsecond : mean p x (mainCommand 0) = mean q y (mainCommand 0)) : x = y := by
  let s := (cellRate topCell : ℝ)
  let L := Real.log 2
  have hs : 0 < s := rate_positive _
  have hJ : Real.log 2 / Real.sqrt 2 ≠ 0 :=
    div_ne_zero log_pos.ne' (Real.sqrt_pos.2 (by norm_num)).ne'
  have unscaled (t : ℝ) (px : firstJump < t + x) (px' : t + x < secondJump)
      (qy : firstJump < t + y) (qy' : t + y < secondJump) (h : mean p x t = mean q y t) :
      p topCell * Real.sinh (t * s - L + x * s) =
        q topCell * Real.sinh (t * s - L + y * s) := by
    rw [mean_in_first_window p x t px px', mean_in_first_window q y t qy qy'] at h
    apply mul_left_cancel₀ hJ
    rw [show t * s - L + x * s = (t + x) * s - L by ring,
      show t * s - L + y * s = (t + y) * s - L by ring]
    simpa only [mul_assoc, mul_comm (p topCell), mul_comm (q topCell)] using h
  obtain ⟨hx₁, hxOrder, hx₂⟩ := early_windows hx
  obtain ⟨hy₁, hyOrder, hy₂⟩ := early_windows hy
  have ha := unscaled extraCommand hx₁ (hxOrder.trans hx₂) hy₁ (hyOrder.trans hy₂) hfirst
  have hb := unscaled (mainCommand 0) (hx₁.trans hxOrder) hx₂ (hy₁.trans hyOrder) hy₂ hsecond
  have ht : extraCommand * s - L < mainCommand 0 * s - L :=
    sub_lt_sub_right (mul_lt_mul_of_pos_right command_order hs) _
  exact mul_right_cancel₀ hs.ne' (sinh_two_points ht hp hq ha hb)


private theorem command_perturbation (i : Fin 54) {offset : ℝ} (hoff : |offset| ≤ offsetBound) :
    |mainCommand i + offset - selectedTime i| ≤ 3 * offsetBound := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp hoff
  have hb : 0 < offsetBound := by norm_num [offsetBound]
  apply abs_le.mpr
  by_cases hi : i = 0
  · simp only [mainCommand, ite_eq_left hi]
    constructor <;> linarith
  · simp only [mainCommand, ite_eq_right hi]
    constructor <;> linarith

private theorem sinh_lipschitz_on_unit {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ Icc (0 : ℝ) 1) : |Real.sinh y - Real.sinh x| ≤ 2 * |y - x| := by
  have hc (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) : ‖Real.cosh z‖ ≤ 2 := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.cosh_pos _), Real.cosh_eq]
    have hp := Real.exp_le_exp.mpr hz.2
    have hn : Real.exp (-z) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (neg_nonpos.mpr hz.1)
    linarith [Real.exp_one_lt_three]
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (Real.hasDerivAt_sinh z).hasDerivWithinAt) hc (convex_Icc (0 : ℝ) 1) hx hy
  simpa only [Real.norm_eq_abs] using h

private theorem clip_mem_unit (c : Fin 64) {t : ℝ} (ht : t ≤ 1) :
    max 0 (t * (cellRate c : ℝ) - Real.log 2) ∈ Icc (0 : ℝ) 1 := by
  have h := mul_le_mul_of_nonneg_right ht (rate_positive c).le
  exact ⟨le_max_left _ _, max_le zero_le_one (by linarith [log_pos, (rate_bounds c).2])⟩

private def shiftedReadings (offset : ℝ) : Matrix (Fin 54) (Fin 64) ℝ :=
  fun i c => responseRow (mainCommand i) offset c

private theorem response_perturbation (i : Fin 54) (c : Fin 64)
    {offset : ℝ} (hoff : |offset| ≤ offsetBound) :
    |(readings - shiftedReadings offset) i c| ≤ 6 * offsetBound := by
  let s := (cellRate c : ℝ)
  let L := Real.log 2
  let a := selectedTime i
  let b := mainCommand i + offset
  let u := max 0 (a * s - L)
  let v := max 0 (b * s - L)
  have hdist : |b - a| ≤ 3 * offsetBound := command_perturbation i hoff
  have ha : a ≤ 19 / 20 := (selectedTime_bounds i).2
  have hb : b ≤ 1 := by
    have h := (abs_le.mp hdist).2
    norm_num [offsetBound] at h
    linarith
  have huv : |u - v| ≤ 3 * offsetBound := calc
    |u - v| ≤ |(a * s - L) - (b * s - L)| := by
      simpa only [u, v, max_comm] using abs_max_sub_max_le_abs (a * s - L) (b * s - L) 0
    _ = |(a - b) * s| := by
      congr 1
      ring
    _ = |b - a| * s := by rw [abs_mul, abs_sub_comm a b, abs_of_pos (rate_positive c)]
    _ ≤ |b - a| := mul_le_of_le_one_right (abs_nonneg _) (rate_bounds c).2
    _ ≤ _ := hdist
  have hsinh := sinh_lipschitz_on_unit (clip_mem_unit c hb)
    (clip_mem_unit c (ha.trans (by norm_num)))
  have hJ : 0 ≤ L / Real.sqrt 2 ∧ L / Real.sqrt 2 ≤ 1 := by
    refine ⟨div_nonneg log_pos.le (Real.sqrt_nonneg _),
      (div_le_iff₀ (Real.sqrt_pos.2 (by norm_num))).2 ?_⟩
    have hsqrt : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
    linarith [Real.log_two_lt_d9]
  change |(L / Real.sqrt 2) * Real.sinh u - (L / Real.sqrt 2) * Real.sinh v| ≤ _
  rw [← mul_sub, abs_mul, abs_of_nonneg hJ.1]
  calc
    _ ≤ |Real.sinh u - Real.sinh v| := mul_le_of_le_one_left (abs_nonneg _) hJ.2
    _ ≤ 2 * |u - v| := hsinh
    _ ≤ 6 * offsetBound := by linarith

private theorem matrix_perturbation {offset : ℝ} (hoff : |offset| ≤ offsetBound) :
    ‖readings - shiftedReadings offset‖ ≤ 384 * offsetBound := by
  refine ThreeClockDecoder.norm_of_rows _ (by norm_num [offsetBound]) fun i => ?_
  calc
    _ ≤ ∑ _ : Fin 64, 6 * offsetBound := Finset.sum_le_sum fun c _ =>
      response_perturbation i c hoff
    _ ≤ _ := by norm_num [offsetBound]

private theorem table_eq_of_shifted_means {p q : Fin 64 → ℝ} {offset : ℝ}
    (hoff : |offset| ≤ offsetBound) (hm : margins *ᵥ p = margins *ᵥ q)
    (hread : ∀ i, mean p offset (mainCommand i) = mean q offset (mainCommand i)) : p = q := by
  have hzero : shiftedReadings offset *ᵥ (p - q) = 0 := by
    rw [Matrix.mulVec_sub]
    apply sub_eq_zero.mpr
    exact funext hread
  have heq : readings *ᵥ (p - q) = (readings - shiftedReadings offset) *ᵥ (p - q) := by
    rw [Matrix.sub_mulVec, hzero, sub_zero]
  have hstab := ThreeClockDecoder.stable_pair p q hm
  rw [← Matrix.mulVec_sub, heq] at hstab
  have hpert := (Matrix.linfty_opNorm_mulVec (readings - shiftedReadings offset) (p - q)).trans
    (mul_le_mul_of_nonneg_right (matrix_perturbation hoff) (norm_nonneg _))
  have h := hstab.trans (mul_le_mul_of_nonneg_left hpert (by norm_num))
  norm_num [offsetBound] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by linarith) (norm_nonneg _)))

/-- Fifty-five fixed commands identify the delay offset and the table with fixed margins. -/
theorem fixed_schedule_identifies {p q : Fin 64 → ℝ} {x y : ℝ}
    (hp : 0 < p 63) (hq : 0 < q 63) (hx : |x| ≤ offsetBound) (hy : |y| ≤ offsetBound)
    (hm : margins *ᵥ p = margins *ᵥ q)
    (hmain : ∀ i, mean p x (mainCommand i) = mean q y (mainCommand i))
    (hextra : mean p x extraCommand = mean q y extraCommand) : p = q ∧ x = y := by
  have heq := offset_eq_of_two_means hp hq hx hy hextra (hmain 0)
  subst y
  exact ⟨table_eq_of_shifted_means hx hm hmain, rfl⟩


end

end D5.S3.Geometry.ProbabilityTransport.ThreeClockDelay
