/- GID: D5/S3/Weil/Analytic/Parity/MoebiusOddFloor
   generality: G
   mirror-B: D5/B/S3/Weil/Analytic/Parity/MoebiusOddFloor
   mirror-E: none(waiver:analytic-finite-identity)
   anchors: []
   utility: none
   digest: Averaging the odd-floor Möbius convolution gives an exact piecewise linear function. -/

import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import D5.S3.Arith.MoebiusLogarithmic.ReciprocalBound
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic
import OmegaBuild.Commands

/-! The finite arithmetic cancellation underlying the causal parity kernel. -/

compile_only_with_mathlib

namespace D5.S3.Weil.Analytic.Parity

open Finset ArithmeticFunction MeasureTheory Set
open scoped BigOperators

noncomputable section

private theorem moebius_floor_sum (N B : ℕ) (hNB : N ≤ B) :
    (∑ n ∈ Ioc 0 B, moebius n * (↑(N / n) : ℤ)) = if 0 < N then 1 else 0 := by
  calc
    _ = ∑ n ∈ Ioc 0 N, moebius n * (↑(N / n) : ℤ) := by
      symm
      apply sum_subset
      · intro n hn
        exact mem_Ioc.mpr ⟨(mem_Ioc.mp hn).1, (mem_Ioc.mp hn).2.trans hNB⟩
      · intro n hn hnot
        have hlt : N < n := by
          have := (mem_Ioc.mp hn).1
          by_contra! hn'
          exact hnot (mem_Ioc.mpr ⟨this, hn'⟩)
        simp [Nat.div_eq_of_lt hlt]
    _ = _ := by
      by_cases hN : 0 < N
      · have h1 : (1 : ℝ) ≤ N := by exact_mod_cast (Nat.succ_le_of_lt hN)
        have h := D5.S3.Arith.MoebiusLogarithmic.floor_cancellation h1
        rw [if_pos hN]
        simp only [Nat.floor_natCast, Nat.floor_div_natCast] at h
        apply (Int.cast_injective (α := ℝ))
        push_cast
        exact h
      · have hzero : N = 0 := by omega
        simp [hzero]

private theorem div_parity_as_floor_difference (N n : ℕ) :
    (↑((N / n) % 2) : ℤ) = ↑(N / n) - 2 * ↑((N / 2) / n) := by
  have hdivision : N / n / 2 = N / 2 / n := by
    simp only [Nat.div_div_eq_div_mul, Nat.mul_comm n 2]
  have hcast : (↑((N / n) % 2) : ℤ) + 2 * ↑(N / n / 2) = ↑(N / n) := by
    exact_mod_cast Nat.mod_add_div (N / n) 2
  rw [hdivision] at hcast
  omega

private theorem sum_moebius_odd_floor (x : ℝ) :
    (∑ n ∈ Ioc 0 ⌊x⌋₊, moebius n * (↑(⌊x / (n : ℝ)⌋₊ % 2) : ℤ)) =
      (if 1 ≤ x then 1 else 0) - 2 * (if 2 ≤ x then 1 else 0) := by
  let N := ⌊x⌋₊
  have h_one : 0 < N ↔ (1 : ℝ) ≤ x := by
    change 1 ≤ ⌊x⌋₊ ↔ (1 : ℝ) ≤ x
    simpa only [Nat.cast_one] using Nat.le_floor_iff' (a := x) (n := 1) (by decide)
  have h_two : 0 < N / 2 ↔ (2 : ℝ) ≤ x := by
    change 1 ≤ N / 2 ↔ (2 : ℝ) ≤ x
    rw [Nat.le_div_iff_mul_le (by decide : 0 < (2 : ℕ)), one_mul]
    simpa [N] using Nat.le_floor_iff' (a := x) (n := 2) (by decide)
  simp_rw [Nat.floor_div_natCast, div_parity_as_floor_difference, mul_sub,
    show ∀ a b : ℤ, a * (2 * b) = 2 * (a * b) from fun a b ↦ by ring, sum_sub_distrib, ← mul_sum]
  change (∑ n ∈ Ioc 0 N, moebius n * (↑(N / n) : ℤ)) -
    2 * (∑ n ∈ Ioc 0 N, moebius n * (↑((N / 2) / n) : ℤ)) = _
  simp only [moebius_floor_sum N N le_rfl, moebius_floor_sum (N / 2) N (Nat.div_le_self _ _),
    h_one, h_two]

private theorem integral_cutoff (width threshold : ℝ) (hw : 0 ≤ width) :
    (∫ u in Ioc 0 width, if u ≤ threshold then (1 : ℝ) else 0) =
      min width (max 0 threshold) := by
  rw [← integral_indicator measurableSet_Ioc]
  have he :
      (Ioc 0 width).indicator (fun u ↦ if u ≤ threshold then (1 : ℝ) else 0) =
        (Ioc 0 (min width threshold)).indicator (fun _ ↦ (1 : ℝ)) := by
    funext u
    by_cases hu : u ∈ Ioc (0 : ℝ) width
    · simp only [indicator_of_mem hu]
      by_cases h : u ≤ threshold <;> simp [indicator_apply, h, (Set.mem_Ioc.mp hu).1,
        (Set.mem_Ioc.mp hu).2]
    · have hnot : u ∉ Ioc (0 : ℝ) (min width threshold) := fun h ↦
        hu ⟨h.1, h.2.trans (min_le_left _ _)⟩
      simp [indicator_of_notMem hu, indicator_of_notMem hnot]
  rw [he, integral_indicator measurableSet_Ioc, setIntegral_const, measureReal_def, Real.volume_Ioc]
  simp only [sub_zero, smul_eq_mul, mul_one]
  rcases le_or_gt 0 threshold with h | h
  · rw [max_eq_right h, ENNReal.toReal_ofReal (le_min hw h)]
  · rw [max_eq_left h.le, min_eq_right hw,
      ENNReal.ofReal_eq_zero.mpr ((min_le_right _ _).trans h.le), ENNReal.toReal_zero]

private theorem parity_integrable (height width : ℝ) (n : ℕ) :
    IntegrableOn (fun u : ℝ ↦ (↑(⌊Real.exp (height - u) / (n : ℝ)⌋₊ % 2) : ℝ))
      (Ioc 0 width) := by
  have hm : Measurable (fun u : ℝ ↦ (↑(⌊Real.exp (height - u) / (n : ℝ)⌋₊ % 2) : ℝ)) :=
    (measurable_of_countable (fun k : ℕ ↦ ((k % 2 : ℕ) : ℝ))).comp
      (((measurable_const.sub measurable_id).exp).div_const (n : ℝ)).nat_floor
  refine Measure.integrableOn_of_bounded (M := 1) measure_Ioc_lt_top.ne hm.aestronglyMeasurable ?_
  filter_upwards with u
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast (Nat.lt_succ_iff.mp (Nat.mod_lt _ (by decide : 0 < (2 : ℕ))))

/-- Integration over a nonnegative width turns the actual finite Möbius sum against the
odd-floor kernel into the difference of two clipped ramps. Both activation heights are exact. -/
theorem sum_moebius_integrated_odd_floor (height width : ℝ) (hw : 0 ≤ width) :
    (∑ n ∈ Ioc 0 ⌊Real.exp height⌋₊, (moebius n : ℝ) *
      ∫ u in Ioc 0 width, (↑(⌊Real.exp (height - u) / (n : ℝ)⌋₊ % 2) : ℝ)) =
      min width (max 0 height) - 2 * min width (max 0 (height - Real.log 2)) := by
  let S := Finset.Ioc 0 ⌊Real.exp height⌋₊
  let parity (u : ℝ) (n : ℕ) : ℝ := ↑(⌊Real.exp (height - u) / (n : ℝ)⌋₊ % 2)
  have hterm (n : ℕ) : IntegrableOn (fun u ↦ (moebius n : ℝ) * parity u n) (Ioc 0 width) :=
    (parity_integrable height width n).const_mul _
  have hstep (c : ℝ) : IntegrableOn (fun u : ℝ ↦ if u ≤ c then (1 : ℝ) else 0)
      (Ioc 0 width) := by
    have hm : Measurable fun u : ℝ ↦ if u ≤ c then (1 : ℝ) else 0 :=
      measurable_const.piecewise measurableSet_Iic measurable_const
    refine Measure.integrableOn_of_bounded (M := 1) measure_Ioc_lt_top.ne hm.aestronglyMeasurable ?_
    filter_upwards with u
    split_ifs <;> norm_num
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ fun n _ ↦ hterm n]
  calc
    _ = ∫ u in Ioc 0 width,
        (if u ≤ height then (1 : ℝ) else 0) -
          2 * (if u ≤ height - Real.log 2 then 1 else 0) := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro u hu
      let y := Real.exp (height - u)
      have hy : y ≤ Real.exp height :=
        Real.exp_le_exp.mpr (sub_le_self _ (Set.mem_Ioc.mp hu).1.le)
      have hcut : Finset.Ioc 0 ⌊y⌋₊ ⊆ S := by
        intro n hn
        exact Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hn).1,
          (Finset.mem_Ioc.mp hn).2.trans (Nat.floor_mono hy)⟩
      have hshrink : (∑ n ∈ Ioc 0 ⌊y⌋₊, (moebius n : ℝ) * parity u n) =
          ∑ n ∈ S, (moebius n : ℝ) * parity u n := by
        apply sum_subset hcut
        intro n hn hnot
        have hpos := (Finset.mem_Ioc.mp hn).1
        have hlt : ⌊y⌋₊ < n := by
          by_contra! h
          exact hnot (Finset.mem_Ioc.mpr ⟨hpos, h⟩)
        change (moebius n : ℝ) * (↑(⌊y / (n : ℝ)⌋₊ % 2) : ℝ) = 0
        rw [Nat.floor_div_natCast, Nat.div_eq_of_lt hlt]
        simp
      change (∑ n ∈ S, (moebius n : ℝ) * parity u n) = _
      rw [← hshrink]
      have hk1 : 1 ≤ y ↔ u ≤ height := by
        dsimp only [y]
        rw [← Real.exp_zero, Real.exp_le_exp]
        constructor <;> intro h <;> linarith
      have hk2 : 2 ≤ y ↔ u ≤ height - Real.log 2 := by
        have he : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
        calc
          2 ≤ y ↔ Real.exp (Real.log 2) ≤ Real.exp (height - u) := by rw [he]
          _ ↔ u ≤ height - Real.log 2 := by rw [Real.exp_le_exp]; constructor <;> intro h <;> linarith
      have h := congrArg (fun z : ℤ ↦ (z : ℝ)) (sum_moebius_odd_floor y)
      simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, Int.cast_sub, Int.cast_ofNat] at h
      by_cases p1 : u ≤ height <;> by_cases p2 : u ≤ height - Real.log 2 <;>
        simpa [parity, y, hk1, hk2, p1, p2] using h
    _ = _ := by
      rw [integral_sub (hstep height) ((hstep (height - Real.log 2)).const_mul 2),
        integral_const_mul, integral_cutoff _ _ hw, integral_cutoff _ _ hw]

#print axioms sum_moebius_integrated_odd_floor

end
end D5.S3.Weil.Analytic.Parity
