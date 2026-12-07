/- GID: D5/S3/Observer/Hilbert/BalazardReciprocalCells
   generality: G
   mirror-B: D5/B/S3/Observer/Hilbert/BalazardReciprocalCells
   mirror-E: none(waiver:universal-hilbert-theorem)
   anchors: []
   utility: none
   digest: The actual Nyman synthesis controls the complete divisor-jump energy. -/


import D5.S3.Constants.InnerProducts.FractionalReciprocalInnerProduct
import D5.S3.Observer.Hilbert.BalazardFiniteGram
import D5.S3.Observer.Hilbert.BalazardFilteredGram
import D5.S3.Observer.Hilbert.NymanFiniteSynthesisInjective
import D5.S3.Observer.Hilbert.NymanHalflineMellinKernel

/-! The actual half-line Nyman norm controls the complete divisor-jump energy. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace D5.S3.Observer.Hilbert.BalazardReciprocalCells

open Set MeasureTheory Finset
open scoped BigOperators InnerProductSpace
open D5.S3.Constants.InnerProducts.FractionalReciprocalInnerProduct
open D5.S3.Observer.Hilbert.BalazardFiniteGram
open D5.S3.Observer.Hilbert.BalazardFilteredGram

abbrev Carrier := Lp ℂ 2 positiveMeasure

private theorem cell_subset (j : ℕ) :
    Ioc (1 / ((j : ℝ) + 2)) (1 / ((j : ℝ) + 1)) ⊆ Ioi 0 := by
  intro x hx
  exact lt_trans (by positivity) hx.1

private theorem cell_finite (j : ℕ) :
    positiveMeasure (Ioc (1 / ((j : ℝ) + 2)) (1 / ((j : ℝ) + 1))) ≠ ⊤ := by
  rw [positiveMeasure, Measure.restrict_apply measurableSet_Ioc,
    inter_eq_left.mpr (cell_subset j)]
  exact measure_Ioc_lt_top.ne

/-- The indicator of the reciprocal interval `(1/(j+2), 1/(j+1)]`. -/
def reciprocalCell (j : ℕ) : Carrier :=
  indicatorConstLp 2 measurableSet_Ioc (cell_finite j) (1 : ℂ)

private theorem tail_memLp :
    MemLp ((Ioi (1 : ℝ)).indicator (fun x => (x : ℂ)⁻¹)) 2 positiveMeasure := by
  rw [memLp_indicator_iff_restrict (μ := positiveMeasure) measurableSet_Ioi.nullMeasurableSet,
    positiveMeasure, Measure.restrict_restrict measurableSet_Ioi,
    inter_eq_left.mpr (Ioi_subset_Ioi (show (0 : ℝ) ≤ 1 by norm_num))]
  have hm : Measurable (fun x : ℝ => (x : ℂ)⁻¹) := by fun_prop
  apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).2
  have hp : IntegrableOn (fun x : ℝ => x ^ (-2 : ℝ)) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
  refine hp.congr_fun ?_ measurableSet_Ioi
  intro x hx
  change x ^ (-2 : ℝ) = ‖(x : ℂ)⁻¹‖ ^ 2
  have hx0 : (0 : ℝ) < x := lt_trans zero_lt_one (show (1 : ℝ) < x from hx)
  rw [norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hx0, Real.rpow_neg hx0.le,
    Real.rpow_two]
  simp [inv_pow]

/-- The common reciprocal tail `1_(1,∞)(x)/x` in the source Hilbert carrier. -/
def commonTail : Carrier := tail_memLp.toLp _

private theorem commonTail_coe_ae :
    (commonTail : ℝ → ℂ) =ᵐ[positiveMeasure]
      (Ioi (1 : ℝ)).indicator (fun x => (x : ℂ)⁻¹) :=
  MemLp.coeFn_toLp _

private theorem commonTail_norm_sq : ‖commonTail‖ ^ 2 = 1 := by
  have hnorm : ‖commonTail‖ ^ 2 =
      ∫ x, ‖commonTail x‖ ^ 2 ∂positiveMeasure := by
    rw [@norm_sq_eq_re_inner ℂ, L2.inner_def,
      ← integral_re (L2.integrable_inner commonTail commonTail)]
    congr 1
    funext x
    exact inner_self_eq_norm_sq (𝕜 := ℂ) (commonTail x)
  rw [hnorm]
  have heq : (fun x => ‖commonTail x‖ ^ 2) =ᵐ[positiveMeasure]
      (Ioi (1 : ℝ)).indicator (fun x => x ^ (-2 : ℝ)) := by
    filter_upwards [commonTail_coe_ae] with x hx
    rw [hx]
    by_cases h : x ∈ Ioi (1 : ℝ)
    · have hx0 : (0 : ℝ) < x := lt_trans zero_lt_one (show (1 : ℝ) < x from h)
      simp only [indicator_of_mem h, norm_inv, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hx0]
      rw [Real.rpow_neg hx0.le, Real.rpow_two]
      simp [inv_pow]
    · simp [h]
  rw [integral_congr_ae heq, integral_indicator measurableSet_Ioi,
    positiveMeasure, Measure.restrict_restrict measurableSet_Ioi,
    inter_eq_left.mpr (Ioi_subset_Ioi (show (0 : ℝ) ≤ 1 by norm_num)),
    integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one]
  norm_num

private theorem cell_measure (j : ℕ) :
    positiveMeasure.real (Ioc (1 / ((j : ℝ) + 2)) (1 / ((j : ℝ) + 1))) =
      1 / (((j : ℝ) + 1) * ((j : ℝ) + 2)) := by
  have hj1 : 0 < (j : ℝ) + 1 := by positivity
  have hj2 : 0 < (j : ℝ) + 2 := by positivity
  have hle : 1 / ((j : ℝ) + 2) ≤ 1 / ((j : ℝ) + 1) :=
    one_div_le_one_div_of_le hj1 (by linarith)
  rw [measureReal_def, positiveMeasure, Measure.restrict_apply measurableSet_Ioc,
    inter_eq_left.mpr (cell_subset j), Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hle)]
  field_simp [ne_of_gt hj1, ne_of_gt hj2]
  ring

theorem reciprocalCell_norm_sq (j : ℕ) :
    ‖reciprocalCell j‖ ^ 2 = 1 / (((j : ℝ) + 1) * ((j : ℝ) + 2)) := by
  rw [@norm_sq_eq_re_inner ℂ]
  simp only [reciprocalCell,
    L2.inner_indicatorConstLp_one_indicatorConstLp_one, inter_self,
    RCLike.ofReal_re]
  exact cell_measure j

theorem reciprocalCell_inner (i j : ℕ) (hij : i ≠ j) :
    inner ℂ (reciprocalCell i) (reciprocalCell j) = 0 := by
  have hd : Disjoint
      (Ioc (1 / ((i : ℝ) + 2)) (1 / ((i : ℝ) + 1)))
      (Ioc (1 / ((j : ℝ) + 2)) (1 / ((j : ℝ) + 1))) := by
    rcases lt_or_gt_of_ne hij with h | h
    · apply Disjoint.symm
      apply Set.Ioc_disjoint_Ioc_of_le
      apply one_div_le_one_div_of_le (by positivity)
      have hh : (i : ℝ) + 2 ≤ (j : ℝ) + 1 := by
        have hn : i + 2 ≤ j + 1 := by omega
        exact_mod_cast hn
      exact hh
    · apply Set.Ioc_disjoint_Ioc_of_le
      apply one_div_le_one_div_of_le (by positivity)
      have hh : (j : ℝ) + 2 ≤ (i : ℝ) + 1 := by
        have hn : j + 2 ≤ i + 1 := by omega
        exact_mod_cast hn
      exact hh
  simp only [reciprocalCell, L2.inner_indicatorConstLp_one_indicatorConstLp_one,
    Set.disjoint_iff_inter_eq_empty.mp hd, measureReal_empty, RCLike.ofReal_zero]

theorem reciprocalCell_commonTail_inner (j : ℕ) :
    inner ℂ (reciprocalCell j) commonTail = 0 := by
  rw [reciprocalCell, L2.inner_indicatorConstLp_one]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_of_ae commonTail_coe_ae,
    ae_restrict_mem measurableSet_Ioc] with x hx hcell
  rw [hx]
  apply indicator_of_notMem
  intro hx1
  have hu : 1 / ((j : ℝ) + 1) ≤ 1 := by
    have hh := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1)
      (show (1 : ℝ) ≤ (j : ℝ) + 1 by
        have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
        linarith)
    simpa using hh
  exact (not_lt_of_ge (hcell.2.trans hu)) hx1

private theorem cellSum_norm_sq (M : ℕ) (a : ℕ → ℂ) :
    ‖∑ j ∈ range M, a j • reciprocalCell j‖ ^ 2 =
      ∑ j ∈ range M, ‖a j‖ ^ 2 / (((j : ℝ) + 1) * ((j : ℝ) + 2)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_range_succ, sum_range_succ]
    have ho : inner ℂ (∑ j ∈ range M, a j • reciprocalCell j)
        (a M • reciprocalCell M) = 0 := by
      rw [sum_inner]
      apply sum_eq_zero
      intro j hj
      rw [inner_smul_left, inner_smul_right,
        reciprocalCell_inner j M (ne_of_lt (mem_range.mp hj)), mul_zero, mul_zero]
    have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho
    simp only [← sq] at hpyth
    rw [hpyth, ih,
      norm_smul, mul_pow, reciprocalCell_norm_sq]
    ring

private theorem cell_identity (j : ℕ) (a b : ℂ) :
    ‖(((j : ℝ) + 1 : ℝ) : ℂ) * b - (((j : ℝ) + 2 : ℝ) : ℂ) * a‖ ^ 2 /
        (((j : ℝ) + 1) * ((j : ℝ) + 2)) =
      ‖b - a‖ ^ 2 + ‖a‖ ^ 2 / ((j : ℝ) + 1) - ‖b‖ ^ 2 / ((j : ℝ) + 2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, add_zero]
  have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
  have hj2 : (j : ℝ) + 2 ≠ 0 := by positivity
  field_simp [hj1, hj2]
  ring

private theorem cell_telescope (M : ℕ) (z : ℕ → ℂ) :
    (∑ j ∈ range M,
      ‖(((j : ℝ) + 1 : ℝ) : ℂ) * z (j + 2) -
        (((j : ℝ) + 2 : ℝ) : ℂ) * z (j + 1)‖ ^ 2 /
          (((j : ℝ) + 1) * ((j : ℝ) + 2))) =
      (∑ j ∈ range M, ‖z (j + 2) - z (j + 1)‖ ^ 2) +
        ‖z 1‖ ^ 2 - ‖z (M + 1)‖ ^ 2 / ((M : ℝ) + 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_range_succ, sum_range_succ, ih, cell_identity]
    push_cast
    ring

/-- The literal reciprocal-cell expansion of a finite Balazard dual packet. -/
def dualSynthesis (M : ℕ) (z : ℕ → ℂ) : Carrier :=
  (∑ j ∈ range M, (eta ((j : ℝ) + 1) : ℂ) * z (j + 1)) • commonTail +
    ∑ j ∈ range M,
      ((((j : ℝ) + 1 : ℝ) : ℂ) * z (j + 2) -
        (((j : ℝ) + 2 : ℝ) : ℂ) * z (j + 1)) • reciprocalCell j

/-- The actual positive-half-line norm is the finite difference energy, with
its exact initial and terminal terms, plus the logarithmic common-tail energy. -/
private theorem dualSynthesis_norm_sq (M : ℕ) (z : ℕ → ℂ) :
    ‖dualSynthesis M z‖ ^ 2 =
      (∑ j ∈ range M, ‖z (j + 2) - z (j + 1)‖ ^ 2) +
        ‖z 1‖ ^ 2 - ‖z (M + 1)‖ ^ 2 / ((M : ℝ) + 1) +
        ‖∑ j ∈ range M, (eta ((j : ℝ) + 1) : ℂ) * z (j + 1)‖ ^ 2 := by
  let t : ℂ := ∑ j ∈ range M, (eta ((j : ℝ) + 1) : ℂ) * z (j + 1)
  let a : ℕ → ℂ := fun j => (((j : ℝ) + 1 : ℝ) : ℂ) * z (j + 2) -
    (((j : ℝ) + 2 : ℝ) : ℂ) * z (j + 1)
  have ho : inner ℂ (∑ j ∈ range M, a j • reciprocalCell j) (t • commonTail) = 0 := by
    rw [sum_inner]
    apply sum_eq_zero
    intro j _
    rw [inner_smul_left, inner_smul_right, reciprocalCell_commonTail_inner,
      mul_zero, mul_zero]
  change ‖t • commonTail + ∑ j ∈ range M, a j • reciprocalCell j‖ ^ 2 = _
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho
  simp only [← sq] at hpyth
  rw [add_comm (t • commonTail), hpyth,
    norm_smul, mul_pow, commonTail_norm_sq, mul_one, cellSum_norm_sq]
  have ht := cell_telescope M z
  change (∑ j ∈ range M, ‖a j‖ ^ 2 / (((j : ℝ) + 1) * ((j : ℝ) + 2))) = _ at ht
  rw [ht]

/-- Every actual reciprocal-cell dual packet with zero terminal coefficient
satisfies the constant-64/15 Gram bound; its unused zeroth coefficient is unrestricted. -/
private theorem dualSynthesis_norm_sq_le_sixtyfour_fifteenths (M : ℕ) (z : ℕ → ℂ)
    (hend : z (M + 1) = 0) :
    ‖dualSynthesis M z‖ ^ 2 ≤ (64 / 15 : ℝ) * ∑ j ∈ range M, ‖z (j + 1)‖ ^ 2 := by
  rw [dualSynthesis_norm_sq, hend, norm_zero, zero_pow (by norm_num), zero_div, sub_zero]
  let w : ℕ → ℂ := fun j => if j = 0 then 0 else z j
  have hw0 : w 0 = 0 := by simp [w]
  have hwend : w (M + 1) = 0 := by simp [w, hend]
  have hg := balazard_gram_le_sixtyfour_fifteenths M w hw0 hwend
  simpa [w, sum_range_succ', Nat.add_assoc] using hg

/-- The `(j+1)`st actual Balazard dual vector. Its initial positive-cell
coefficient is zero when `j = 0`, giving the boundary vector
`-2 1_(1/2,1] + (2 log 2) commonTail`. -/
def dualVector (j : ℕ) : Carrier :=
  (j : ℂ) • reciprocalCell (j - 1) -
    (((j : ℝ) + 2 : ℝ) : ℂ) • reciprocalCell j +
    (eta ((j : ℝ) + 1) : ℂ) • commonTail

private theorem dualVector_sum (M : ℕ) (z : ℕ → ℂ)
    (hend : z (M + 1) = 0) :
    (∑ j ∈ range M, z (j + 1) • dualVector j) = dualSynthesis M z := by
  have hshift :
      (∑ j ∈ range M, (z (j + 1) * (j : ℂ)) • reciprocalCell (j - 1)) =
        ∑ j ∈ range M,
          (z (j + 2) * (((j : ℝ) + 1 : ℝ) : ℂ)) • reciprocalCell j := by
    calc
      _ = ∑ j ∈ range (M + 1),
          (z (j + 1) * (j : ℂ)) • reciprocalCell (j - 1) := by
        rw [sum_range_succ, hend, zero_mul, zero_smul, add_zero]
      _ = _ := by
        rw [sum_range_succ']
        simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, mul_zero, zero_smul,
          Nat.add_sub_cancel, Nat.zero_sub, add_zero]
        apply sum_congr rfl
        intro j _
        congr 1
        push_cast
        ring
  simp_rw [dualVector, smul_add, smul_sub, smul_smul, sum_add_distrib, sum_sub_distrib]
  rw [hshift, ← sum_sub_distrib, ← sum_smul, add_comm]
  unfold dualSynthesis
  congr 1
  · congr 1
    apply sum_congr rfl
    intro j _
    ring
  · apply sum_congr rfl
    intro j _
    rw [← sub_smul]
    congr 1
    ring

/-- The actual finite Balazard dual readouts obey Bessel's inequality with
constant 64/15 in the positive-half-line Hilbert carrier. -/
private theorem dualVector_bessel (M : ℕ) (f : Carrier) :
    (∑ j ∈ range M, ‖inner ℂ (dualVector j) f‖ ^ 2) ≤ (64 / 15 : ℝ) * ‖f‖ ^ 2 := by
  let b : ℕ → ℂ := fun j => inner ℂ (dualVector j) f
  let S : ℝ := ∑ j ∈ range M, ‖b j‖ ^ 2
  let W : Carrier := ∑ j ∈ range M, b j • dualVector j
  let z : ℕ → ℂ := fun n => if n = M + 1 then 0 else b (n - 1)
  have hz (j : ℕ) (hj : j ∈ range M) : z (j + 1) = b j := by
    have hne : j ≠ M := ne_of_lt (mem_range.mp hj)
    simp [z, hne]
  have hzend : z (M + 1) = 0 := by simp [z]
  have hW : W = dualSynthesis M z := by
    rw [← dualVector_sum M z hzend]
    dsimp [W]
    apply sum_congr rfl
    intro j hj
    rw [hz j hj]
  have hWnorm : ‖W‖ ^ 2 ≤ (64 / 15 : ℝ) * S := by
    rw [hW]
    have he : (∑ j ∈ range M, ‖z (j + 1)‖ ^ 2) = S := by
      dsimp [S]
      apply sum_congr rfl
      intro j hj
      rw [hz j hj]
    exact (dualSynthesis_norm_sq_le_sixtyfour_fifteenths M z hzend).trans_eq (congrArg ((64 / 15 : ℝ) * ·) he)
  have hInner : (inner ℂ W f).re = S := by
    dsimp [W, S]
    rw [sum_inner, Complex.re_sum]
    apply sum_congr rfl
    intro j _
    rw [inner_smul_left]
    change (star (b j) * b j).re = ‖b j‖ ^ 2
    change RCLike.re (star (b j) * b j) = ‖b j‖ ^ 2
    rw [RCLike.star_def, RCLike.conj_mul, RCLike.re_ofReal_pow]
  have hS0 : 0 ≤ S := by dsimp [S]; positivity
  have hcs : S ≤ ‖W‖ * ‖f‖ := calc
    S = (inner ℂ W f).re := hInner.symm
    _ ≤ ‖W‖ * ‖f‖ := re_inner_le_norm (𝕜 := ℂ) W f
  have hcs2 : S ^ 2 ≤ ‖W‖ ^ 2 * ‖f‖ ^ 2 := by
    have hh := (sq_le_sq₀ hS0 (mul_nonneg (norm_nonneg W) (norm_nonneg f))).2 hcs
    simpa only [mul_pow] using hh
  have hprod := mul_le_mul_of_nonneg_right hWnorm (sq_nonneg ‖f‖)
  change S ≤ (64 / 15 : ℝ) * ‖f‖ ^ 2
  by_cases hS : S = 0
  · rw [hS]
    positivity
  · have hSpos : 0 < S := lt_of_le_of_ne hS0 (Ne.symm hS)
    apply (mul_le_mul_iff_of_pos_left hSpos).mp
    nlinarith [hcs2.trans hprod]


private theorem fractional_on_cell (j n : ℕ) {x : ℝ}
    (hx : x ∈ Ioc (1 / ((j : ℝ) + 2)) (1 / ((j : ℝ) + 1))) :
    Int.fract (1 / ((n : ℝ) * x)) =
      1 / ((n : ℝ) * x) - (((j + 1) / n : ℕ) : ℝ) := by
  have hx0 : 0 < x := cell_subset j hx
  have hm : (j : ℝ) + 1 ≤ 1 / x := by
    apply (le_div_iff₀ hx0).mpr
    have hh := (le_div_iff₀ (by positivity : 0 < (j : ℝ) + 1)).mp hx.2
    nlinarith
  have hm' : 1 / x < (j : ℝ) + 2 := by
    apply (div_lt_iff₀ hx0).mpr
    have hh := (div_lt_iff₀ (by positivity : 0 < (j : ℝ) + 2)).mp hx.1
    nlinarith
  exact D5.S3.Observer.Hilbert.NymanFiniteSynthesisInjective.fractional_on_integer_cell
    n (j + 1) (by simpa only [Nat.cast_add, Nat.cast_one] using hm)
      (by simpa only [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using hm')

private theorem reciprocalCell_source_inner (j n : ℕ) (hn : 1 ≤ n) :
    inner ℂ (reciprocalCell j)
      (D5.S3.Observer.Hilbert.NymanBeurlingFiniteGramDistance.sourceVector n hn) =
      ((Real.log (((j : ℝ) + 2) / ((j : ℝ) + 1)) / (n : ℝ) -
        (((j + 1) / n : ℕ) : ℝ) / (((j : ℝ) + 1) * ((j : ℝ) + 2)) : ℝ) : ℂ) := by
  rw [reciprocalCell, L2.inner_indicatorConstLp_one]
  let a : ℝ := 1 / ((j : ℝ) + 2)
  let b : ℝ := 1 / ((j : ℝ) + 1)
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hab : a ≤ b := by
    dsimp [a, b]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hrep :
      (∫ x in Ioc a b,
        D5.S3.Observer.Hilbert.NymanBeurlingFiniteGramDistance.sourceVector n hn x
          ∂positiveMeasure) =
        ∫ x in Ioc a b,
          ((1 / ((n : ℝ) * x) - (((j + 1) / n : ℕ) : ℝ) : ℝ) : ℂ)
          ∂positiveMeasure := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae
      (D5.S3.Observer.Hilbert.NymanBeurlingFiniteGramDistance.sourceVector_coe_ae n hn),
      ae_restrict_mem measurableSet_Ioc] with x hx hxcell
    rw [hx, fractional_on_cell j n hxcell]
  change (∫ x in Ioc a b,
    D5.S3.Observer.Hilbert.NymanBeurlingFiniteGramDistance.sourceVector n hn x
      ∂positiveMeasure) = _
  rw [hrep, positiveMeasure, Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr (cell_subset j), integral_complex_ofReal,
    ← intervalIntegral.integral_of_le hab]
  congr 1
  have hc : ContinuousOn (fun x : ℝ => 1 / ((n : ℝ) * x)) (Icc a b) := by
    apply continuousOn_const.div (continuousOn_const.mul continuousOn_id)
    intro x hx
    have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    exact ne_of_gt (mul_pos hn0 (ha.trans_le hx.1))
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable_of_Icc hab) intervalIntegrable_const]
  have hf : (fun x : ℝ => 1 / ((n : ℝ) * x)) = fun x => (n : ℝ)⁻¹ * x⁻¹ := by
    funext x
    simp [div_eq_mul_inv, mul_inv_rev, mul_comm]
  rw [hf, intervalIntegral.integral_const_mul, integral_inv_of_pos ha hb,
    intervalIntegral.integral_const]
  have hr : b / a = ((j : ℝ) + 2) / ((j : ℝ) + 1) := by
    dsimp [a, b]
    have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
    have hj2 : (j : ℝ) + 2 ≠ 0 := by positivity
    field_simp [hj1, hj2]
  have hd : b - a = 1 / (((j : ℝ) + 1) * ((j : ℝ) + 2)) := by
    dsimp [a, b]
    have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
    have hj2 : (j : ℝ) + 2 ≠ 0 := by positivity
    field_simp [hj1, hj2]
    ring
  rw [hr, hd]
  simp only [smul_eq_mul]
  ring

private theorem commonTail_source_inner (n : ℕ) (hn : 1 ≤ n) :
    inner ℂ commonTail
      (D5.S3.Observer.Hilbert.NymanBeurlingFiniteGramDistance.sourceVector n hn) =
      (n : ℂ)⁻¹ := by
  rw [L2.inner_def]
  have hrep :
      (fun x => inner ℂ (commonTail x)
        (D5.S3.Observer.Hilbert.NymanBeurlingFiniteGramDistance.sourceVector n hn x))
        =ᵐ[positiveMeasure]
      (Ioi (1 : ℝ)).indicator (fun x =>
        ((Int.fract (1 / ((n : ℝ) * x)) : ℝ) : ℂ) / (x : ℂ)) := by
    filter_upwards [commonTail_coe_ae,
      D5.S3.Observer.Hilbert.NymanBeurlingFiniteGramDistance.sourceVector_coe_ae n hn]
      with x hx hk
    rw [hx, hk]
    by_cases h : x ∈ Ioi (1 : ℝ)
    · simp [h, RCLike.inner_apply, div_eq_mul_inv, mul_comm]
    · simp [h]
  rw [integral_congr_ae hrep, integral_indicator measurableSet_Ioi, positiveMeasure,
    Measure.restrict_restrict measurableSet_Ioi,
    inter_eq_left.mpr (Ioi_subset_Ioi (show (0 : ℝ) ≤ 1 by norm_num))]
  exact D5.S3.Observer.Hilbert.NymanHalflineMellinKernel.source_tail_integral
    (n : ℝ) (by exact_mod_cast hn)

private theorem eta_log_ratio (j : ℕ) (hj : 1 ≤ j) :
    eta ((j : ℝ) + 1) =
      ((j : ℝ) + 2) * Real.log (((j : ℝ) + 2) / ((j : ℝ) + 1)) -
        (j : ℝ) * Real.log (((j : ℝ) + 1) / (j : ℝ)) := by
  have hj0 : (j : ℝ) ≠ 0 := by exact_mod_cast (show j ≠ 0 by omega)
  rw [eta, Real.log_div (by positivity) (by positivity),
    Real.log_div (by positivity) hj0]
  have h1 : (j : ℝ) + 1 + 1 = (j : ℝ) + 2 := by ring
  have h2 : (j : ℝ) + 1 - 1 = (j : ℝ) := by ring
  rw [h1, h2]
  ring

private theorem dualVector_source_inner (j n : ℕ) (hn : 1 ≤ n) :
    inner ℂ (dualVector j)
      (D5.S3.Observer.Hilbert.NymanBeurlingFiniteGramDistance.sourceVector n hn) =
      if n ∣ j + 1 then (((j + 1 : ℕ) : ℂ))⁻¹ else 0 := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rcases j with _ | j
  · have hf : (1 / n : ℕ) = if n ∣ 1 then 1 else 0 := by
      simpa using (Nat.succ_div (a := 0) (b := n))
    have hr : -(2 : ℝ) * (Real.log 2 / (n : ℝ) - ((1 / n : ℕ) : ℝ) / 2) +
        (2 * Real.log 2) / (n : ℝ) = ((1 / n : ℕ) : ℝ) := by
      field_simp [hnR]
      ring
    have he : inner ℂ (dualVector 0)
        (D5.S3.Observer.Hilbert.NymanBeurlingFiniteGramDistance.sourceVector n hn) =
        (((1 / n : ℕ) : ℝ) : ℂ) := by
      rw [dualVector, inner_add_left, inner_sub_left, inner_smul_left,
        inner_smul_left, inner_smul_left, reciprocalCell_source_inner 0 n hn,
        commonTail_source_inner n hn]
      simp only [Complex.conj_ofReal, Nat.cast_zero, zero_add]
      have heta : eta 1 = 2 * Real.log 2 := by norm_num [eta]
      rw [heta]
      norm_num only [Nat.cast_zero, zero_add, zero_mul, mul_zero, zero_sub,
        div_one, map_zero, map_ofNat]
      convert congrArg Complex.ofReal hr using 1 <;> push_cast <;> ring
    rw [he, hf]
    split_ifs <;> norm_num
  · have hp := reciprocalCell_source_inner j n hn
    have hc := reciprocalCell_source_inner (j + 1) n hn
    have ht := commonTail_source_inner n hn
    have heta := eta_log_ratio (j + 1) (by omega)
    norm_num only [Nat.cast_add, Nat.cast_one, add_assoc] at heta
    have h1 : (j : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (j : ℝ) + 2 ≠ 0 := by positivity
    have h3 : (j : ℝ) + 3 ≠ 0 := by positivity
    have hr :
        ((j : ℝ) + 1) *
            (Real.log (((j : ℝ) + 2) / ((j : ℝ) + 1)) / (n : ℝ) -
              (((j + 1) / n : ℕ) : ℝ) / (((j : ℝ) + 1) * ((j : ℝ) + 2))) -
          ((j : ℝ) + 3) *
            (Real.log (((j : ℝ) + 3) / ((j : ℝ) + 2)) / (n : ℝ) -
              (((j + 2) / n : ℕ) : ℝ) / (((j : ℝ) + 2) * ((j : ℝ) + 3))) +
          eta ((j : ℝ) + 2) / (n : ℝ) =
          ((((j + 2) / n : ℕ) : ℝ) - (((j + 1) / n : ℕ) : ℝ)) /
            ((j : ℝ) + 2) := by
      rw [heta]
      generalize Real.log (((j : ℝ) + 2) / ((j : ℝ) + 1)) = u
      generalize Real.log (((j : ℝ) + 3) / ((j : ℝ) + 2)) = v
      field_simp [hnR, h1, h2, h3]
      ring
    have he : inner ℂ (dualVector (j + 1))
        (D5.S3.Observer.Hilbert.NymanBeurlingFiniteGramDistance.sourceVector n hn) =
        ((((j + 2) / n : ℕ) : ℂ) - (((j + 1) / n : ℕ) : ℂ)) /
          ((j : ℂ) + 2) := by
      rw [dualVector, Nat.add_sub_cancel, inner_add_left, inner_sub_left,
        inner_smul_left, inner_smul_left, inner_smul_left, hp, hc, ht]
      simp only [Complex.conj_ofReal, map_natCast]
      norm_num only [Nat.cast_add, Nat.cast_one, add_assoc]
      convert congrArg Complex.ofReal hr using 1 <;> push_cast <;> ring
    rw [he]
    have hf : ((j + 2) / n : ℕ) = (j + 1) / n +
        if n ∣ j + 2 then 1 else 0 := by
      simpa only [Nat.add_assoc] using Nat.succ_div (a := j + 1) (b := n)
    rw [hf]
    split_ifs <;> push_cast <;> norm_num [add_assoc, div_eq_mul_inv]

/-- The normalized divisor jump of the actual finite Nyman coefficients. -/
def jumpReadout (N : ℕ) (c : EuclideanSpace ℂ (Fin N)) (m : ℕ) : ℂ :=
  (∑ i : Fin N, if i.val + 1 ∣ m then c i else 0) / (m : ℂ)

theorem dualVector_synthesis_inner (N : ℕ) (c : EuclideanSpace ℂ (Fin N))
    (j : ℕ) :
    inner ℂ (dualVector j)
      (D5.S3.Observer.Hilbert.NymanBeurlingFiniteGramDistance.synthesis N c) =
      jumpReadout N c (j + 1) := by
  rw [D5.S3.Observer.Hilbert.NymanBeurlingFiniteGramDistance.synthesis_apply, inner_sum]
  unfold jumpReadout
  rw [Finset.sum_div]
  apply sum_congr rfl
  intro i _
  rw [inner_smul_right, dualVector_source_inner j (i.val + 1) (by omega)]
  split_ifs <;> simp [div_eq_mul_inv]

/-- The complete normalized divisor-jump series converges and is bounded by
sixty-four fifteenths times the squared norm of the literal positive-half-line synthesis. -/
theorem synthesis_jump_energy_sixtyfour_fifteenths (N : ℕ) (c : EuclideanSpace ℂ (Fin N)) :
    Summable (fun j : ℕ => ‖jumpReadout N c (j + 1)‖ ^ 2) ∧
      (∑' j : ℕ, ‖jumpReadout N c (j + 1)‖ ^ 2) ≤
        (64 / 15 : ℝ) * ‖D5.S3.Observer.Hilbert.NymanBeurlingFiniteGramDistance.synthesis N c‖ ^ 2 := by
  have hfinite (M : ℕ) : (∑ j ∈ range M, ‖jumpReadout N c (j + 1)‖ ^ 2) ≤
      (64 / 15 : ℝ) * ‖D5.S3.Observer.Hilbert.NymanBeurlingFiniteGramDistance.synthesis N c‖ ^ 2 := by
    simpa only [dualVector_synthesis_inner] using
      dualVector_bessel M
        (D5.S3.Observer.Hilbert.NymanBeurlingFiniteGramDistance.synthesis N c)
  have hnonneg (j : ℕ) : 0 ≤ ‖jumpReadout N c (j + 1)‖ ^ 2 := sq_nonneg _
  exact ⟨summable_of_sum_range_le hnonneg hfinite,
    Real.tsum_le_of_sum_range_le hnonneg hfinite⟩

/-- The complete normalized divisor-jump energy also obeys the constant-five bound. -/
theorem synthesis_jump_energy (N : ℕ) (c : EuclideanSpace ℂ (Fin N)) :
    Summable (fun j : ℕ => ‖jumpReadout N c (j + 1)‖ ^ 2) ∧
      (∑' j : ℕ, ‖jumpReadout N c (j + 1)‖ ^ 2) ≤
        5 * ‖D5.S3.Observer.Hilbert.NymanBeurlingFiniteGramDistance.synthesis N c‖ ^ 2 := by
  obtain ⟨hs, hb⟩ := synthesis_jump_energy_sixtyfour_fifteenths N c
  refine ⟨hs, hb.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (by norm_num : (64 / 15 : ℝ) ≤ 5) (sq_nonneg _)

end D5.S3.Observer.Hilbert.BalazardReciprocalCells
