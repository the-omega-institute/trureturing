/- GID: D5/S3/Observer/Hilbert/BalazardFiniteGram
   generality: G
   mirror-B: D5/B/S3/Observer/Hilbert/BalazardFiniteGram
   mirror-E: none(waiver:universal-quadratic-inequality)
   anchors: []
   utility: none
   digest: The concrete logarithmic Balazard dual Gram is uniformly bounded by five. -/

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FunProp

/-! A uniform estimate for the finite logarithmic Balazard dual Gram form. -/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace D5.S3.Observer.Hilbert.BalazardFiniteGram

open Set MeasureTheory Finset intervalIntegral
open scoped BigOperators

/-- The common-slope correction; its value at one is `2 * log 2`. -/
@[expose] def eta (m : ℝ) : ℝ :=
  (m + 1) * Real.log (m + 1) - 2 * m * Real.log m +
    (m - 1) * Real.log (m - 1)

private def kernel (m t : ℝ) : ℝ :=
  if m = 1 then 2 / (1 + t) else 2 * (1 - t) * m / (m ^ 2 - t ^ 2)

theorem eta_one : eta 1 = 2 * Real.log 2 := by norm_num [eta]

private theorem kernel_continuous (m : ℝ) (hm : 1 ≤ m) :
    ContinuousOn (kernel m) (Set.Icc 0 1) := by
  by_cases h : m = 1
  · rw [show kernel m = (fun t : ℝ => 2 / (1 + t)) by
      funext t
      simp [kernel, h]]
    apply continuousOn_const.div (continuousOn_const.add continuousOn_id)
    intro t ht
    change 1 + t ≠ 0
    linarith [ht.1]
  · have hm' : 1 < m := lt_of_le_of_ne hm (Ne.symm h)
    rw [show kernel m =
      (fun t : ℝ => 2 * (1 - t) * m / (m ^ 2 - t ^ 2)) by
      funext t
      simp [kernel, h]]
    apply (continuousOn_const.mul (continuousOn_const.sub continuousOn_id) |>.mul
      continuousOn_const).div (continuousOn_const.sub (continuousOn_id.pow 2))
    intro t ht
    change m ^ 2 - t ^ 2 ≠ 0
    have : 0 < m ^ 2 - t ^ 2 := by
      nlinarith [mul_pos (show 0 < m - t by linarith [ht.2])
        (show 0 < m + t by linarith [ht.1])]
    exact ne_of_gt this

private theorem kernel_rational (m t : ℝ) (ht : t ∈ Set.Ioo 0 1) :
    kernel m t = 2 * (1 - t) * m / (m ^ 2 - t ^ 2) := by
  by_cases h : m = 1
  · subst m
    rw [show kernel 1 t = 2 / (1 + t) by simp [kernel]]
    have hd : (1 : ℝ) - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
    have ht' : (1 : ℝ) + t ≠ 0 := by linarith [ht.1]
    norm_num only [one_mul, one_pow]
    field_simp [hd, ht']
    ring
  · simp [kernel, h]

private theorem eta_integral (m : ℝ) (hm : 1 ≤ m) :
    eta m = ∫ t in (0 : ℝ)..1, kernel m t := by
  by_cases h : m = 1
  · subst m
    rw [eta_one]
    have hi : (∫ t in (0 : ℝ)..1, (1 + t)⁻¹) = Real.log 2 := by
      calc
        _ = ∫ t in (1 : ℝ)..2, t⁻¹ := by
          simpa only [add_zero, one_add_one_eq_two] using
            (intervalIntegral.integral_comp_add_left
              (fun t : ℝ => t⁻¹) (a := 0) (b := 1) 1)
        _ = Real.log 2 := by
          rw [integral_inv_of_pos (by norm_num) (by norm_num)]
          norm_num
    calc
      _ = 2 * (∫ t in (0 : ℝ)..1, (1 + t)⁻¹) := by rw [hi]
      _ = ∫ t in (0 : ℝ)..1, 2 * (1 + t)⁻¹ :=
        (intervalIntegral.integral_const_mul _ _).symm
      _ = _ := by
        apply intervalIntegral.integral_congr
        intro t _
        simp [kernel, div_eq_mul_inv]
  · have hm' : 1 < m := lt_of_le_of_ne hm (Ne.symm h)
    have hp : ContinuousOn (fun t : ℝ => (m + t)⁻¹) (Set.Icc 0 1) := by
      apply (continuousOn_const.add continuousOn_id).inv₀
      intro t ht
      change m + t ≠ 0
      linarith [ht.1]
    have hq : ContinuousOn (fun t : ℝ => (m - t)⁻¹) (Set.Icc 0 1) := by
      apply (continuousOn_const.sub continuousOn_id).inv₀
      intro t ht
      change m - t ≠ 0
      linarith [ht.2]
    have hpi : (∫ t in (0 : ℝ)..1, (m + t)⁻¹) =
        Real.log ((m + 1) / m) := by
      calc
        _ = ∫ t in m..m + 1, t⁻¹ := by
          simpa only [add_zero] using
            (intervalIntegral.integral_comp_add_left
              (fun t : ℝ => t⁻¹) (a := 0) (b := 1) m)
        _ = _ := integral_inv_of_pos (by linarith) (by linarith)
    have hqi : (∫ t in (0 : ℝ)..1, (m - t)⁻¹) =
        Real.log (m / (m - 1)) := by
      calc
        _ = ∫ t in m - 1..m, t⁻¹ := by
          simpa only [sub_zero] using
            (intervalIntegral.integral_comp_sub_left
              (fun t : ℝ => t⁻¹) (a := 0) (b := 1) m)
        _ = _ := integral_inv_of_pos (by linarith) (by linarith)
    have he : (∫ t in (0 : ℝ)..1, kernel m t) =
        (m + 1) * Real.log ((m + 1) / m) -
          (m - 1) * Real.log (m / (m - 1)) := by
      calc
        _ = ∫ t in (0 : ℝ)..1, ((m + 1) * (m + t)⁻¹ -
            (m - 1) * (m - t)⁻¹) := by
          apply intervalIntegral.integral_congr
          intro t ht
          rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
          change kernel m t = (m + 1) * (m + t)⁻¹ - (m - 1) * (m - t)⁻¹
          rw [show kernel m t = 2 * (1 - t) * m / (m ^ 2 - t ^ 2) by
            simp [kernel, h]]
          have ha : m + t ≠ 0 := by linarith [ht.1]
          have hb : m - t ≠ 0 := by linarith [ht.2]
          have hc : m ^ 2 - t ^ 2 ≠ 0 := by
            have hp := mul_pos (show 0 < m - t by linarith [ht.2])
              (show 0 < m + t by linarith [ht.1])
            nlinarith
          field_simp [ha, hb, hc]
          ring
        _ = (∫ t in (0 : ℝ)..1, (m + 1) * (m + t)⁻¹) -
            ∫ t in (0 : ℝ)..1, (m - 1) * (m - t)⁻¹ :=
          intervalIntegral.integral_sub
            ((hp.const_mul _).intervalIntegrable_of_Icc (by norm_num))
            ((hq.const_mul _).intervalIntegrable_of_Icc (by norm_num))
        _ = _ := by
          rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
            hpi, hqi]
    rw [he, Real.log_div (by linarith) (by linarith),
      Real.log_div (by linarith) (by linarith)]
    unfold eta
    ring

theorem eta_nonneg (m : ℝ) (hm : 1 ≤ m) : 0 ≤ eta m := by
  rw [eta_integral m hm]
  apply intervalIntegral.integral_nonneg (by norm_num)
  intro t ht
  have ht0 : 0 ≤ t := ht.1
  by_cases h : m = 1
  · rw [show kernel m t = 2 / (1 + t) by simp [kernel, h]]
    positivity
  · rw [show kernel m t = 2 * (1 - t) * m / (m ^ 2 - t ^ 2) by
      simp [kernel, h]]
    have : 0 ≤ m ^ 2 - t ^ 2 := by
      nlinarith [mul_nonneg (show 0 ≤ m - t by linarith [ht.2])
        (show 0 ≤ m + t by linarith [ht.1])]
    exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      (by linarith [ht.2])) (by linarith)) this

theorem eta_antitone_step (m : ℝ) (hm : 1 ≤ m) : eta (m + 1) ≤ eta m := by
  rw [eta_integral (m + 1) (by linarith), eta_integral m hm]
  apply intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num)
    ((kernel_continuous _ (by linarith)).intervalIntegrable_of_Icc (by norm_num))
    ((kernel_continuous _ hm).intervalIntegrable_of_Icc (by norm_num))
  intro t ht
  rw [kernel_rational _ _ ht, kernel_rational _ _ ht]
  have hd : 0 < m ^ 2 - t ^ 2 := by
    nlinarith [mul_pos (show 0 < m - t by linarith [ht.2])
      (show 0 < m + t by linarith [ht.1])]
  have he : 0 < (m + 1) ^ 2 - t ^ 2 := by
    nlinarith [mul_pos (show 0 < m + 1 - t by linarith [ht.2])
      (show 0 < m + 1 + t by linarith [ht.1])]
  apply (div_le_div_iff₀ he hd).2
  have hp := mul_nonneg (show 0 ≤ 1 - t by linarith [ht.2])
    (show 0 ≤ m ^ 2 + m + t ^ 2 by positivity)
  nlinarith

private theorem eta_upper (m : ℝ) (hm : 2 ≤ m) :
    eta m ≤ m / (m ^ 2 - 1) := by
  have hm0 : 0 < m := by linarith
  have hu : 0 < m ^ 2 - 1 := by nlinarith [sq_nonneg (m - 1)]
  have hc := kernel_continuous m (by linarith)
  let p : ℝ → ℝ := fun t => 2 * (1 - t) * (m / (m ^ 2 - 1))
  have hp : Continuous p := by unfold p; fun_prop
  have hle : eta m ≤ ∫ t in (0 : ℝ)..1, p t := by
    rw [eta_integral m (by linarith)]
    apply intervalIntegral.integral_mono_on (by norm_num)
      (hc.intervalIntegrable_of_Icc (by norm_num)) (hp.intervalIntegrable 0 1)
    intro t ht
    have hd : 0 < m ^ 2 - t ^ 2 := by
      nlinarith [mul_pos (show 0 < m - t by linarith [ht.2])
        (show 0 < m + t by linarith [ht.1])]
    have hm1 : m ≠ 1 := by linarith
    rw [show kernel m t = 2 * (1 - t) * m / (m ^ 2 - t ^ 2) by
      simp [kernel, hm1]]
    have hpoint : m / (m ^ 2 - t ^ 2) ≤ m / (m ^ 2 - 1) := by
      apply (div_le_div_iff₀ hd hu).2
      have ht2 : t ^ 2 ≤ 1 := by
        nlinarith [mul_nonneg ht.1 (show 0 ≤ 1 - t by linarith [ht.2])]
      nlinarith [mul_nonneg hm0.le (sub_nonneg.mpr ht2)]
    have hpoint' := mul_le_mul_of_nonneg_left hpoint
      (show 0 ≤ 2 * (1 - t) by linarith [ht.2])
    dsimp [p]
    convert hpoint' using 1 <;> ring
  have hpint : (∫ t in (0 : ℝ)..1, p t) = m / (m ^ 2 - 1) := by
    calc
      _ = ∫ t in (0 : ℝ)..1, 2 * (m / (m ^ 2 - 1)) -
          (2 * (m / (m ^ 2 - 1))) * t := by
        apply intervalIntegral.integral_congr
        intro t _
        dsimp [p]
        ring
      _ = (∫ _ in (0 : ℝ)..1, 2 * (m / (m ^ 2 - 1))) -
          ∫ t in (0 : ℝ)..1, (2 * (m / (m ^ 2 - 1))) * t :=
        intervalIntegral.integral_sub intervalIntegrable_const
          ((continuous_const.mul continuous_id).intervalIntegrable 0 1)
      _ = _ := by
        rw [intervalIntegral.integral_const_mul (2 * (m / (m ^ 2 - 1)))
          (fun t : ℝ => t)]
        norm_num [intervalIntegral.integral_const, integral_id]
        ring
  exact hle.trans_eq hpint

private theorem eta_sq_upper (m : ℝ) (hm : 2 ≤ m) :
    eta m ^ 2 ≤ 1 / (m * (m - 1)) := by
  have he := eta_upper m hm
  have hn := eta_nonneg m (by linarith)
  have hm0 : 0 < m := by linarith
  have hu : 0 < m ^ 2 - 1 := by nlinarith [sq_nonneg (m - 1)]
  have hb : (m / (m ^ 2 - 1)) ^ 2 ≤ 1 / (m * (m - 1)) := by
    rw [div_pow]
    apply (div_le_div_iff₀ (sq_pos_of_pos hu) (mul_pos hm0 (by linarith))).2
    nlinarith [mul_nonneg (show 0 ≤ m - 1 by linarith)
      (show 0 ≤ m ^ 2 - m - 1 by nlinarith [sq_nonneg (m - 1)])]
  exact (sq_le_sq₀ hn (by positivity)).2 he |>.trans hb

private theorem eta_head_bounds :
    eta 1 ≤ 7 / 5 ∧ 1 / 2 ≤ eta 2 ∧ eta 2 ≤ 3 / 5 := by
  have htwo := Real.log_two_lt_d9
  have htwo' := Real.log_two_gt_d9
  obtain ⟨hthree, hthree'⟩ := abs_sub_le_iff.mp Real.log_three_near_10
  norm_num [eta] at *
  constructor
  · linarith
  constructor <;> linarith

private theorem reciprocal_tail (M : ℕ) :
    (∑ j ∈ range M, 1 / (((j : ℝ) + 3) * ((j : ℝ) + 2))) =
      1 / 2 - 1 / ((M : ℝ) + 2) := by
  induction M with
  | zero => norm_num
  | succ M ih =>
    rw [sum_range_succ, ih]
    push_cast
    have h2 : (M : ℝ) + 2 ≠ 0 := by positivity
    have h3 : (M : ℝ) + 3 ≠ 0 := by positivity
    field_simp [h2, h3]
    ring

private theorem eta_square_sum (M : ℕ) :
    (∑ j ∈ range M, eta ((j : ℝ) + 1) ^ 2) ≤ 141 / 50 := by
  obtain ⟨ha, hb, hc⟩ := eta_head_bounds
  have ha0 := eta_nonneg 1 (by norm_num)
  have hb0 := eta_nonneg 2 (by norm_num)
  have ha2 : eta 1 ^ 2 ≤ 49 / 25 := by
    have hh := (sq_le_sq₀ ha0 (by norm_num : (0 : ℝ) ≤ 7 / 5)).2 ha
    norm_num at hh
    exact hh
  have hb2 : eta 2 ^ 2 ≤ 9 / 25 := by
    have hh := (sq_le_sq₀ hb0 (by norm_num : (0 : ℝ) ≤ 3 / 5)).2 hc
    norm_num at hh
    exact hh
  rcases M with _ | M
  · norm_num
  rcases M with _ | M
  · simpa using ha2.trans (by norm_num : (49 : ℝ) / 25 ≤ 141 / 50)
  have htail : (∑ j ∈ range M, eta ((j : ℝ) + 3) ^ 2) ≤ 1 / 2 := by
    calc
      _ ≤ ∑ j ∈ range M, 1 / (((j : ℝ) + 3) * ((j : ℝ) + 2)) := by
        apply sum_le_sum
        intro j _
        have he := eta_sq_upper ((j : ℝ) + 3)
          (by
            have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
            linarith)
        have harg : (j : ℝ) + 3 - 1 = (j : ℝ) + 2 := by ring
        simpa only [harg] using he
      _ ≤ 1 / 2 := by
        rw [reciprocal_tail]
        exact sub_le_self _ (by positivity)
  rw [sum_range_succ', sum_range_succ']
  norm_num only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_add, add_assoc]
  nlinarith

private theorem eta_difference_sum (M : ℕ) :
    (∑ j ∈ range M, (eta ((j : ℝ) + 1) - eta ((j : ℝ) + 2)) ^ 2) ≤
      117 / 100 := by
  rcases M with _ | M
  · norm_num
  obtain ⟨ha, hb, hc⟩ := eta_head_bounds
  have hfirst : (eta 1 - eta 2) ^ 2 ≤ 81 / 100 := by
    have hnonneg := eta_antitone_step 1 (by norm_num)
    norm_num at hnonneg
    have hd0 : 0 ≤ eta 1 - eta 2 := sub_nonneg.mpr hnonneg
    have hd1 : eta 1 - eta 2 ≤ 9 / 10 := by linarith
    have hh := (sq_le_sq₀ hd0 (by norm_num : (0 : ℝ) ≤ 9 / 10)).2 hd1
    norm_num at hh
    exact hh
  let d : ℕ → ℝ := fun j => eta ((j : ℝ) + 2) - eta ((j : ℝ) + 3)
  have hd : ∀ j, 0 ≤ d j := by
    intro j
    dsimp [d]
    have h := eta_antitone_step ((j : ℝ) + 2) (by
      have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      linarith)
    have harg : (j : ℝ) + 2 + 1 = (j : ℝ) + 3 := by ring
    simpa only [harg] using sub_nonneg.mpr h
  have htel : (∑ j ∈ range M, d j) = eta 2 - eta ((M : ℝ) + 2) := by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [sum_range_succ, ih]
      dsimp [d]
      norm_num only [Nat.cast_add, Nat.cast_one, add_assoc]
      ring
  have hsum0 : 0 ≤ ∑ j ∈ range M, d j := sum_nonneg (fun j _ => hd j)
  have hsum : (∑ j ∈ range M, d j) ≤ 3 / 5 := by
    rw [htel]
    have := eta_nonneg ((M : ℝ) + 2) (by
      have hM : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
      linarith)
    linarith
  have htail : (∑ j ∈ range M, d j ^ 2) ≤ 9 / 25 := by
    have hsq := sum_sq_le_sq_sum_of_nonneg (s := range M) (fun j _ => hd j)
    have hh := (sq_le_sq₀ hsum0 (by norm_num : (0 : ℝ) ≤ 3 / 5)).2 hsum
    norm_num at hh
    exact hsq.trans hh
  rw [sum_range_succ']
  norm_num only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_add, add_assoc]
  have hd' : (∑ j ∈ range M, (eta ((j : ℝ) + 2) - eta ((j : ℝ) + 3)) ^ 2) ≤ 9 / 25 := htail
  nlinarith

private theorem two_block_identity (M : ℕ) (z : ℕ → ℝ) (hzero : z 0 = 0)
    (hend : z (M + 1) = 0) :
    2 * (∑ j ∈ range M, eta ((j : ℝ) + 1) * z (j + 1)) =
      (∑ j ∈ range M, (eta ((j : ℝ) + 1) - eta ((j : ℝ) + 2)) * z (j + 1)) +
      ∑ j ∈ range (M + 1), eta ((j : ℝ) + 1) * (z (j + 1) + z j) := by
  have hshift : (∑ j ∈ range (M + 1), eta ((j : ℝ) + 1) * z j) =
      ∑ j ∈ range M, eta ((j : ℝ) + 2) * z (j + 1) := by
    rw [sum_range_succ']
    simp only [hzero, mul_zero, add_zero, Nat.cast_add, Nat.cast_one]
    congr 1
    funext j
    congr 2
    ring
  have hend' : (∑ j ∈ range (M + 1), eta ((j : ℝ) + 1) * z (j + 1)) =
      ∑ j ∈ range M, eta ((j : ℝ) + 1) * z (j + 1) := by
    rw [sum_range_succ, hend, mul_zero, add_zero]
  simp_rw [sub_mul, sum_sub_distrib, mul_add, sum_add_distrib]
  rw [hshift, hend']
  ring

private theorem real_eta_bound (M : ℕ) (z : ℕ → ℝ) (hzero : z 0 = 0)
    (hend : z (M + 1) = 0) :
    (∑ j ∈ range M, eta ((j : ℝ) + 1) * z (j + 1)) ^ 2 ≤
      (∑ j ∈ range M, z (j + 1) ^ 2) +
        ∑ j ∈ range (M + 1), (z (j + 1) + z j) ^ 2 := by
  let a : ℕ ⊕ ℕ → ℝ := Sum.elim
    (fun j => eta ((j : ℝ) + 1) - eta ((j : ℝ) + 2))
    (fun j => eta ((j : ℝ) + 1))
  let b : ℕ ⊕ ℕ → ℝ := Sum.elim
    (fun j => z (j + 1)) (fun j => z (j + 1) + z j)
  have hcs := sum_mul_sq_le_sq_mul_sq ((range M).disjSum (range (M + 1))) a b
  simp only [sum_disjSum, a, b, Sum.elim_inl, Sum.elim_inr] at hcs
  have hi := two_block_identity M z hzero hend
  have hcoeff : (∑ j ∈ range M,
      (eta ((j : ℝ) + 1) - eta ((j : ℝ) + 2)) ^ 2) +
      (∑ j ∈ range (M + 1), eta ((j : ℝ) + 1) ^ 2) ≤ 4 :=
    (add_le_add (eta_difference_sum M) (eta_square_sum (M + 1))).trans (by norm_num)
  have he0 : 0 ≤ (∑ j ∈ range M, z (j + 1) ^ 2) +
      ∑ j ∈ range (M + 1), (z (j + 1) + z j) ^ 2 := by positivity
  have hp := mul_le_mul_of_nonneg_right hcoeff he0
  rw [← hi] at hcs
  nlinarith [hcs.trans hp]

private theorem real_gram_bound (M : ℕ) (z : ℕ → ℝ) (hzero : z 0 = 0)
    (hend : z (M + 1) = 0) :
    (∑ j ∈ range (M + 1), (z (j + 1) - z j) ^ 2) +
        (∑ j ∈ range M, eta ((j : ℝ) + 1) * z (j + 1)) ^ 2 ≤
      5 * ∑ j ∈ range M, z (j + 1) ^ 2 := by
  have hs := real_eta_bound M z hzero hend
  have hnext : (∑ j ∈ range (M + 1), z (j + 1) ^ 2) =
      ∑ j ∈ range M, z (j + 1) ^ 2 := by simp [sum_range_succ, hend]
  have hprev : (∑ j ∈ range (M + 1), z j ^ 2) =
      ∑ j ∈ range M, z (j + 1) ^ 2 := by simp [sum_range_succ', hzero]
  have hpar : (∑ j ∈ range (M + 1), (z (j + 1) - z j) ^ 2) +
      (∑ j ∈ range (M + 1), (z (j + 1) + z j) ^ 2) =
      4 * ∑ j ∈ range M, z (j + 1) ^ 2 := by
    calc
      _ = 2 * (∑ j ∈ range (M + 1), z (j + 1) ^ 2) +
          2 * (∑ j ∈ range (M + 1), z j ^ 2) := by
        rw [← sum_add_distrib, mul_sum, mul_sum, ← sum_add_distrib]
        apply sum_congr rfl
        intro j _
        ring
      _ = _ := by rw [hnext, hprev]; ring
  linarith

/-- The tridiagonal Dirichlet energy plus the actual logarithmic rank-one
correction is at most five times the coefficient energy. The terminal difference
is part of the quadratic form, including when `M = 1`. -/
theorem balazard_gram_le_five (M : ℕ) (z : ℕ → ℂ) (hzero : z 0 = 0)
    (hend : z (M + 1) = 0) :
    (∑ j ∈ range (M + 1), ‖z (j + 1) - z j‖ ^ 2) +
        ‖∑ j ∈ range M, (eta ((j : ℝ) + 1) : ℂ) * z (j + 1)‖ ^ 2 ≤
      5 * ∑ j ∈ range M, ‖z (j + 1)‖ ^ 2 := by
  have hre := real_gram_bound M (fun j => (z j).re)
    (by simp [hzero]) (by simp [hend])
  have him := real_gram_bound M (fun j => (z j).im)
    (by simp [hzero]) (by simp [hend])
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, add_zero, ← sq, sum_add_distrib]
  linarith

@[expose] def lowerFour (n : ℝ) : ℝ :=
  1 / n + 1 / (6 * n ^ 3) + 1 / (15 * n ^ 5) + 1 / (28 * n ^ 7)

@[expose] def upperFour (n : ℝ) : ℝ :=
  lowerFour n + 1 / (45 * n ^ 7 * (n ^ 2 - 1))

/-- The exact finite geometric expansion, valid at both integration endpoints. -/
private theorem four_term_kernel_identity (n t : ℝ) (hn : 2 ≤ n)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    2 * (1 - t) * n / (n ^ 2 - t ^ 2) =
      2 * (1 - t) *
        (1 / n + t ^ 2 / n ^ 3 + t ^ 4 / n ^ 5 + t ^ 6 / n ^ 7) +
          2 * (1 - t) * t ^ 8 / (n ^ 7 * (n ^ 2 - t ^ 2)) := by
  have hn0 : n ≠ 0 := by linarith
  have hden : n ^ 2 - t ^ 2 ≠ 0 := by
    have hnt : 0 < n - t := by linarith
    have hplus : 0 < n + t := by linarith
    nlinarith [mul_pos hnt hplus]
  field_simp [hn0, hden]
  ring

/-- The full geometric remainder is nonnegative and has a fixed positive
denominator majorant whose integral is the omitted moment 1/45. -/
private theorem four_term_remainder_bounds (n t : ℝ) (hn : 2 ≤ n)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ 2 * (1 - t) * t ^ 8 / (n ^ 7 * (n ^ 2 - t ^ 2)) ∧
      2 * (1 - t) * t ^ 8 / (n ^ 7 * (n ^ 2 - t ^ 2)) ≤
        2 * (1 - t) * t ^ 8 / (n ^ 7 * (n ^ 2 - 1)) := by
  have hn0 : 0 < n := by linarith
  have hsmall : 0 < n ^ 2 - 1 := by nlinarith
  have ht2 : t ^ 2 ≤ 1 := by nlinarith [mul_nonneg ht0 (sub_nonneg.mpr ht1)]
  have hlarge : 0 < n ^ 2 - t ^ 2 := by linarith
  have htleft : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hnum : 0 ≤ 2 * (1 - t) * t ^ 8 := by positivity
  constructor
  · exact div_nonneg hnum (le_of_lt (mul_pos (pow_pos hn0 7) hlarge))
  · apply div_le_div_of_nonneg_left hnum (mul_pos (pow_pos hn0 7) hsmall)
    exact mul_le_mul_of_nonneg_left (by linarith) (le_of_lt (pow_pos hn0 7))



private theorem weighted_polynomial_moment (k : ℕ) :
    (∫ t in (0 : ℝ)..1, 2 * (1 - t) * t ^ k) =
      2 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
  have hid : (fun t : ℝ => 2 * (1 - t) * t ^ k) =
      (fun t : ℝ => 2 * t ^ k - 2 * t ^ (k + 1)) := by
    funext t
    rw [pow_succ]
    ring
  have hleft : IntervalIntegrable (fun t : ℝ => 2 * t ^ k) volume 0 1 :=
    (by fun_prop : Continuous (fun t : ℝ => 2 * t ^ k)).intervalIntegrable 0 1
  have hright : IntervalIntegrable (fun t : ℝ => 2 * t ^ (k + 1)) volume 0 1 :=
    (by fun_prop : Continuous (fun t : ℝ => 2 * t ^ (k + 1))).intervalIntegrable 0 1
  rw [hid, intervalIntegral.integral_sub hleft hright,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_pow, integral_pow]
  simp only [one_pow, zero_pow (Nat.succ_ne_zero k),
    zero_pow (Nat.succ_ne_zero (k + 1)), sub_zero]
  push_cast
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
  field_simp [hk1, hk2]
  ring

theorem eta_four_term_bounds (n : ℝ) (hn : 2 ≤ n) :
    lowerFour n ≤ eta n ∧
      eta n ≤ upperFour n := by
  have hn0 : 0 < n := by linarith
  have hnne : n ≠ 1 := by linarith
  have hn2 : 0 < n ^ 2 - 1 := by nlinarith
  let p : ℝ → ℝ := fun t =>
    ∑ k ∈ range 4, 2 * (1 - t) * t ^ (2 * k) / n ^ (2 * k + 1)
  let q : ℝ → ℝ := fun t =>
    2 * (1 - t) * t ^ 8 / (n ^ 7 * (n ^ 2 - 1))
  have hp : Continuous p := by dsimp [p]; fun_prop
  have hq : Continuous q := by dsimp [q]; fun_prop
  have hpval (t : ℝ) : p t =
      2 * (1 - t) *
        (1 / n + t ^ 2 / n ^ 3 + t ^ 4 / n ^ 5 + t ^ 6 / n ^ 7) := by
    dsimp [p]
    norm_num [sum_range_succ]
    ring
  have hpi : (∫ t in (0 : ℝ)..1, p t) =
      lowerFour n := by
    have hint (k : ℕ) : IntervalIntegrable
        (fun t : ℝ => 2 * (1 - t) * t ^ (2 * k) / n ^ (2 * k + 1))
        volume 0 1 := by
      exact (by fun_prop : Continuous
        (fun t : ℝ => 2 * (1 - t) * t ^ (2 * k) / n ^ (2 * k + 1))).intervalIntegrable 0 1
    dsimp [p]
    rw [intervalIntegral.integral_finsetSum (fun k _ => hint k)]
    simp_rw [intervalIntegral.integral_div, weighted_polynomial_moment]
    norm_num [sum_range_succ, lowerFour] <;>
      field_simp [ne_of_gt hn0] <;> ring
  have hqi : (∫ t in (0 : ℝ)..1, q t) =
      1 / (45 * n ^ 7 * (n ^ 2 - 1)) := by
    dsimp [q]
    rw [intervalIntegral.integral_div, weighted_polynomial_moment]
    norm_num <;> field_simp [ne_of_gt hn0, ne_of_gt hn2] <;> ring
  have hpoint (t : ℝ) (ht : t ∈ Set.Icc 0 1) :
      p t ≤ kernel n t ∧ kernel n t ≤ p t + q t := by
    have hid := four_term_kernel_identity n t hn ht.1 ht.2
    have hrem := four_term_remainder_bounds n t hn ht.1 ht.2
    rw [show kernel n t = 2 * (1 - t) * n / (n ^ 2 - t ^ 2) by
      simp [kernel, hnne], hpval]
    dsimp [q]
    constructor <;> linarith [hrem.1, hrem.2]
  have hki : IntervalIntegrable (kernel n) volume 0 1 :=
    (kernel_continuous n (by linarith)).intervalIntegrable_of_Icc
    (by norm_num : (0 : ℝ) ≤ 1)
  have hlo := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
    (hp.intervalIntegrable 0 1) hki (fun t ht => (hpoint t ht).1)
  have hup := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
    hki ((hp.add hq).intervalIntegrable 0 1) (fun t ht => (hpoint t ht).2)
  rw [hpi, ← eta_integral n (by linarith)] at hlo
  rw [← eta_integral n (by linarith)] at hup
  change eta n ≤ ∫ t in (0 : ℝ)..1, p t + q t at hup
  rw [intervalIntegral.integral_add (hp.intervalIntegrable 0 1)
      (hq.intervalIntegrable 0 1), hpi, hqi] at hup
  exact ⟨hlo, by simpa only [upperFour] using hup⟩




end D5.S3.Observer.Hilbert.BalazardFiniteGram
