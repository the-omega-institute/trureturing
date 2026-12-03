/- GID: D5/S3/Weil/Separator/InertTriangleTailObstruction
   generality: I
   mirror-B: D5/B/S3/Weil/Separator/InertTriangleTailObstruction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A nonnegative Weil source obstructs positive triangles after square repair. -/

import D5.S3.Weil.Separator.SparsePrimeLocalization
import D5.S3.Weil.InterpolationJets.QuantitativeEvenSeed

/-! A pair of narrow reflected bumps isolates a prime square. Square dilation recovers
its prime address but leaves a quantitative obstruction to positive triangular reconstruction. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
namespace D5.S3.Weil.Separator.InertTriangleTailObstruction

open MeasureTheory Set
open D5.S3.Weil.TestFunctions
open D5.S3.Weil.InterpolationJets.QuantitativeEvenSeed
open scoped ComplexConjugate

open D5.S3.Weil.Separator.SparsePrimeLocalization (log_nat_step_lower)

/-- The real weight of the native autocorrelation at an integer logarithm. -/
def nativePrimeWeight (f : WeilTestFunction) (n : ℕ) : ℝ :=
  (convolutionSquare f (Real.log n)).re / Real.sqrt n

/-- All iterated square dilations, rather than just the first repair. -/
def squareRepair (f : WeilTestFunction) (n : ℕ) : ℝ :=
  ∑' j : ℕ, nativePrimeWeight f (n ^ (2 ^ j))

/-- A finite nonnegative mixture is specified by nonnegative coefficients and positive scales. -/
def triangleMixture {k : ℕ} (a z : Fin k → ℝ) (n : ℕ) : ℝ :=
  ∑ i, a i * max ((n : ℝ)⁻¹ - (z i)⁻¹) 0

private def source (b : ContDiffBump (0 : ℝ)) (h : ℝ) : WeilTestFunction where
  toFun x := ((b (x - h) + b (x + h) : ℝ) : ℂ)
  contDiff' := Complex.ofRealCLM.contDiff.comp
    ((b.contDiff.comp (by fun_prop)).add (b.contDiff.comp (by fun_prop)))
  hasCompactSupport' := by
    have h₁ : HasCompactSupport (fun x : ℝ => b (x - h)) := by
      simpa only [Function.comp_def, Homeomorph.coe_addRight, sub_eq_add_neg] using
        b.hasCompactSupport.comp_homeomorph (Homeomorph.addRight (-h))
    have h₂ : HasCompactSupport (fun x : ℝ => b (x + h)) := by
      simpa only [Function.comp_def, Homeomorph.coe_addRight] using
        b.hasCompactSupport.comp_homeomorph (Homeomorph.addRight h)
    have hsum : HasCompactSupport (fun x : ℝ => b (x - h) + b (x + h)) := by
      exact h₁.comp₂_left h₂ (show (0 : ℝ) + 0 = 0 from add_zero 0)
    exact hsum.comp_left Complex.ofReal_zero
  even' x := by
    change ((b (-x - h) + b (-x + h) : ℝ) : ℂ) = _
    rw [show -x - h = -(x + h) by ring, show -x + h = -(x - h) by ring,
      b.neg, b.neg, add_comm]

@[simp] private theorem source_apply (b : ContDiffBump (0 : ℝ)) (h x : ℝ) :
    source b h x = ((b (x - h) + b (x + h) : ℝ) : ℂ) := rfl

private theorem bump_mul_zero (b : ContDiffBump (0 : ℝ)) (x y : ℝ)
    (hxy : 2 * b.rOut ≤ |x - y|) : b x * b y = 0 := by
  by_contra hn
  have hx : b x ≠ 0 := fun h => hn (by rw [h, zero_mul])
  have hy : b y ≠ 0 := fun h => hn (by rw [h, mul_zero])
  have hx' : |x| < b.rOut := by
    have := b.support_eq ▸ (show x ∈ Function.support b from hx)
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using this
  have hy' : |y| < b.rOut := by
    have := b.support_eq ▸ (show y ∈ Function.support b from hy)
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using this
  have htriangle : |x - y| ≤ |x| + |y| := by
    simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le x 0 y
  linarith

private theorem source_correlation_center (b : ContDiffBump (0 : ℝ)) (h : ℝ)
    (hh : b.rOut ≤ h) :
    convolutionSquare (source b h) (2 * h) = Complex.ofReal (∫ x : ℝ, b x ^ 2) := by
  rw [convolutionSquare_apply]
  have heq : (fun x : ℝ => source b h x * conj (source b h (x - 2 * h))) =
      fun x : ℝ => ((b (x - h) ^ 2 : ℝ) : ℂ) := by
    funext x
    have h₁ := bump_mul_zero b (x - h) (x - 3 * h) (by
      rw [show x - h - (x - 3 * h) = 2 * h by ring, abs_of_nonneg (by linarith [b.rOut_pos])]
      linarith)
    have h₂ := bump_mul_zero b (x + h) (x - h) (by
      rw [show x + h - (x - h) = 2 * h by ring, abs_of_nonneg (by linarith [b.rOut_pos])]
      linarith)
    have h₃ := bump_mul_zero b (x + h) (x - 3 * h) (by
      rw [show x + h - (x - 3 * h) = 4 * h by ring, abs_of_nonneg (by linarith [b.rOut_pos])]
      linarith [b.rOut_pos])
    simp only [source_apply, Complex.conj_ofReal]
    rw [show x - 2 * h - h = x - 3 * h by ring,
      show x - 2 * h + h = x - h by ring]
    norm_cast
    nlinarith
  rw [heq, integral_complex_ofReal]
  congr 1
  exact integral_sub_right_eq_self (μ := volume) (fun x : ℝ => b x ^ 2) h

private theorem log_gap {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (hne : n ≠ m) :
    1 / ((m : ℝ) + 1) ≤ |Real.log n - Real.log m| := by
  rcases lt_or_gt_of_ne hne with hnm | hmn
  · have hstep := log_nat_step_lower hn hnm
    have hbound : (n : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast (by omega : n + 1 ≤ m + 1)
    have hfrac := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (n : ℝ) + 1) hbound
    linarith [neg_le_abs (Real.log n - Real.log m)]
  · have hstep := log_nat_step_lower hm hmn
    linarith [le_abs_self (Real.log n - Real.log m)]

private theorem source_correlation_away (p : ℕ) (hp : 2 ≤ p)
    (b : ContDiffBump (0 : ℝ)) (hb : 2 * b.rOut < 1 / ((p : ℝ) ^ 2 + 1))
    (n : ℕ) (hn : 2 ≤ n) (hne : n ≠ p ^ 2) :
    convolutionSquare (source b (Real.log p)) (Real.log n) = 0 := by
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by positivity
  have hlp : 0 < Real.log p := Real.log_pos (by linarith)
  have hln : Real.log 2 ≤ Real.log n :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hwidth : 2 * b.rOut < Real.log n := by
    have hfrac : 1 / ((p : ℝ) ^ 2 + 1) ≤ 1 / 5 := by
      apply one_div_le_one_div_of_le (by norm_num)
      nlinarith [sq_nonneg ((p : ℝ) - 2)]
    linarith [Real.log_two_gt_d9]
  have hgap := log_gap (by omega : 0 < n) (by positivity : 0 < p ^ 2) hne
  have hlog : Real.log ((p ^ 2 : ℕ) : ℝ) = 2 * Real.log p := by simp [Real.log_pow]
  rw [hlog] at hgap
  push_cast at hgap
  rw [convolutionSquare_apply]
  apply integral_eq_zero_of_ae
  filter_upwards with x
  have h₁ := bump_mul_zero b (x - Real.log p) (x - Real.log n - Real.log p) (by
    rw [show x - Real.log p - (x - Real.log n - Real.log p) = Real.log n by ring,
      abs_of_pos (by linarith [Real.log_two_gt_d9] : 0 < Real.log n)]
    exact hwidth.le)
  have h₂ := bump_mul_zero b (x + Real.log p) (x - Real.log n + Real.log p) (by
    rw [show x + Real.log p - (x - Real.log n + Real.log p) = Real.log n by ring,
      abs_of_pos (by linarith [Real.log_two_gt_d9] : 0 < Real.log n)]
    exact hwidth.le)
  have h₃ := bump_mul_zero b (x - Real.log p) (x - Real.log n + Real.log p) (by
    rw [show x - Real.log p - (x - Real.log n + Real.log p) = Real.log n - 2 * Real.log p by ring]
    exact hb.le.trans hgap)
  have h₄ := bump_mul_zero b (x + Real.log p) (x - Real.log n - Real.log p) (by
    rw [show x + Real.log p - (x - Real.log n - Real.log p) = Real.log n + 2 * Real.log p by ring,
      abs_of_pos (by linarith [Real.log_two_gt_d9] : 0 < Real.log n + 2 * Real.log p)]
    linarith)
  simp only [source_apply, Complex.conj_ofReal]
  norm_cast
  simp only [add_mul, mul_add]
  rw [h₁, h₂, h₃, h₄]
  norm_num

private theorem power_square_address (p : ℕ) (hp : p.Prime) (n j : ℕ)
    (heq : n ^ (2 ^ j) = p ^ 2) :
    (j = 0 ∧ n = p ^ 2) ∨ (j = 1 ∧ n = p) := by
  cases j with
  | zero => exact Or.inl ⟨rfl, by simpa using heq⟩
  | succ j =>
    rw [pow_succ, pow_mul] at heq
    have hroot := Nat.pow_left_injective (by decide : (2 : ℕ) ≠ 0) heq
    obtain ⟨hn, hj⟩ := hp.pow_eq_iff.mp hroot
    have hj0 : j = 0 := Nat.pow_right_injective (by decide : (2 : ℕ) ≤ 2)
      (by simpa using hj)
    subst j
    exact Or.inr ⟨rfl, hn⟩

/-- Complete square repair of one prime-square address. -/
theorem repair_samples (p : ℕ) (hp : p.Prime) (f : WeilTestFunction) (B : ℝ)
    (hw : ∀ n : ℕ, 2 ≤ n → nativePrimeWeight f n = if n = p ^ 2 then B else 0)
    (n : ℕ) (hn : 2 ≤ n) :
    squareRepair f n = (if n = p ^ 2 then B else 0) + (if n = p then B else 0) := by
  classical
  have htail (j : ℕ) (hj : j ∉ ({0, 1} : Finset ℕ)) :
      nativePrimeWeight f (n ^ (2 ^ j)) = 0 := by
    have hpos : 0 < 2 ^ j := by positivity
    have hn' : 2 ≤ n ^ (2 ^ j) := hn.trans (Nat.le_self_pow hpos.ne' n)
    rw [hw _ hn', ite_eq_right]
    intro heq
    rcases power_square_address p hp n j heq with ⟨heq, _⟩ | ⟨heq, _⟩ <;> simp [heq] at hj
  rw [squareRepair, tsum_eq_sum htail]
  simp only [Finset.sum_insert, Finset.mem_singleton, zero_ne_one, not_false_eq_true,
    Finset.sum_singleton, pow_zero, pow_one]
  rw [hw n hn, hw (n ^ 2) (hn.trans (Nat.le_self_pow (by decide) n))]
  have heq : n ^ 2 = p ^ 2 ↔ n = p :=
    ⟨fun h => Nat.pow_left_injective (by decide : (2 : ℕ) ≠ 0) h, by rintro rfl; rfl⟩
  simp only [heq]

private theorem triangle_order (p q z : ℝ) (hp : 0 < p) (hq : 0 < q)
    (hqp : q ≤ p) (hz : 0 < z) :
    p * max (p⁻¹ - z⁻¹) 0 ≤ q * max (q⁻¹ - z⁻¹) 0 := by
  rw [mul_max_of_nonneg _ _ hp.le, mul_max_of_nonneg _ _ hq.le]
  simp only [mul_sub, mul_inv_cancel₀ hp.ne', mul_inv_cancel₀ hq.ne', mul_zero]
  exact max_le_max
    (sub_le_sub_left (mul_le_mul_of_nonneg_right hqp (inv_pos.mpr hz).le) 1) le_rfl

/-- A genuine nonnegative Weil source retains a positive two-point reconstruction gap
following the complete square repair, even after an arbitrary fixed-head correction. -/
theorem native_square_repair_triangle_tail_obstruction
    (p q N : ℕ) (hp : p.Prime) (hq : 2 ≤ q) (hqp : q < p) (hNq : N < q) :
    ∃ (f : WeilTestFunction) (m : ℝ), 0 < m ∧
      (∀ x : ℝ, (f x).im = 0 ∧ 0 ≤ (f x).re) ∧
      (∀ n : ℕ, 2 ≤ n → nativePrimeWeight f n = if n = p ^ 2 then m / p else 0) ∧
      squareRepair f q = 0 ∧ squareRepair f p = m / p ∧
      ∀ (k : ℕ) (a z : Fin k → ℝ), (∀ i, 0 ≤ a i) → (∀ i, 0 < z i) →
        ∀ correction : ℕ → ℝ, (∀ n, N < n → correction n = 0) →
          m / ((p : ℝ) + q) <
            max |triangleMixture a z q + correction q - squareRepair f q|
                |triangleMixture a z p + correction p - squareRepair f p| := by
  let e : ℝ := 1 / (4 * ((p : ℝ) ^ 2 + 1))
  have he : 0 < e := by dsimp [e]; positivity
  let b := radiusBump e he
  let f := source b (Real.log p)
  let m : ℝ := ∫ x : ℝ, b x ^ 2
  have hm : 0 < m := by
    apply (b.continuous.pow 2).integral_pos_of_hasCompactSupport_nonneg_nonzero
      (by simpa only [pow_two] using b.hasCompactSupport.mul_right)
      (fun _ => sq_nonneg _) (x := 0)
    change b (0 : ℝ) ^ 2 ≠ 0
    rw [b.one_of_mem_closedBall (by simp [b.rIn_pos.le])]
    norm_num
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by positivity
  have hb : 2 * b.rOut < 1 / ((p : ℝ) ^ 2 + 1) := by
    change 2 * e < _
    dsimp [e]
    have hpos : 0 < (p : ℝ) ^ 2 + 1 := by positivity
    field_simp [ne_of_gt hpos]
    nlinarith
  have hbh : b.rOut ≤ Real.log p := by
    have hfrac : 1 / ((p : ℝ) ^ 2 + 1) ≤ 1 / 5 := by
      apply one_div_le_one_div_of_le (by norm_num)
      nlinarith [sq_nonneg ((p : ℝ) - 2)]
    have hlp : Real.log 2 ≤ Real.log p := Real.log_le_log (by norm_num) hpR
    linarith [b.rOut_pos, Real.log_two_gt_d9]
  have hw (n : ℕ) (hn : 2 ≤ n) :
      nativePrimeWeight f n = if n = p ^ 2 then m / p else 0 := by
    by_cases heq : n = p ^ 2
    · subst n
      rw [ite_eq_left rfl, nativePrimeWeight]
      have hlog : Real.log ((p ^ 2 : ℕ) : ℝ) = 2 * Real.log p := by simp [Real.log_pow]
      rw [hlog, source_correlation_center b (Real.log p) hbh]
      simp only [Complex.ofReal_re, Nat.cast_pow, Real.sqrt_sq (by positivity : (0 : ℝ) ≤ p)]
      rfl
    · rw [ite_eq_right heq, nativePrimeWeight, source_correlation_away p hp.two_le b hb n hn heq]
      simp
  have hpsq : p < p ^ 2 := by
    have hmul := Nat.mul_le_mul_left p hp.two_le
    nlinarith [hp.two_le]
  have hqout : q ≠ p ^ 2 := by omega
  have hpout : p ≠ p ^ 2 := ne_of_lt hpsq
  have hrq : squareRepair f q = 0 := by
    rw [repair_samples p hp f (m / p) hw q hq]
    simp [hqout, ne_of_lt hqp]
  have hrp : squareRepair f p = m / p := by
    rw [repair_samples p hp f (m / p) hw p hp.two_le]
    simp [hpout]
  refine ⟨f, m, hm, ?_, hw, hrq, hrp, ?_⟩
  · intro x
    exact ⟨by simp [f], by
      simpa only [f, source_apply, Complex.ofReal_re] using
        add_nonneg (b.nonneg' _) (b.nonneg' _)⟩
  · intro k a z ha hz correction hc
    rw [hrq, hrp, hc q hNq, hc p (lt_trans hNq hqp), add_zero, add_zero, sub_zero]
    let δ := max |triangleMixture a z q| |triangleMixture a z p - m / p|
    have hqR : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    have hqpR : (q : ℝ) < p := by exact_mod_cast hqp
    have hterm (i : Fin k) :
        (p : ℝ) * (a i * max ((p : ℝ)⁻¹ - (z i)⁻¹) 0) ≤
          (q : ℝ) * (a i * max ((q : ℝ)⁻¹ - (z i)⁻¹) 0) := by
      have hi := mul_le_mul_of_nonneg_left
        (triangle_order p q (z i) hp0 hqR hqpR.le (hz i)) (ha i)
      nlinarith
    have hleft : triangleMixture a z q ≤ δ :=
      (le_abs_self _).trans (le_max_left _ _)
    have hright : m / p - triangleMixture a z p ≤ δ := by
      have := (neg_le_abs (triangleMixture a z p - m / p)).trans
        (le_max_right |triangleMixture a z q| _)
      linarith
    apply (div_lt_iff₀ (by positivity : (0 : ℝ) < (p : ℝ) + q)).mpr
    have hcancel : (p : ℝ) * (m / p) = m := by field_simp [hp0.ne']
    by_contra! hnot
    have hδ : δ ≤ m / ((p : ℝ) + q) :=
      (le_div_iff₀ (by positivity : (0 : ℝ) < (p : ℝ) + q)).mpr hnot
    have hthreshold : m / ((p : ℝ) + q) < m / p :=
      div_lt_div_of_pos_left hm hp0 (by linarith)
    have hVp : 0 < triangleMixture a z p := by linarith
    obtain ⟨i, hi, hprod⟩ := (Finset.sum_pos_iff_of_nonneg
      (fun i (_ : i ∈ (Finset.univ : Finset (Fin k))) =>
        mul_nonneg (ha i) (le_max_right ((p : ℝ)⁻¹ - (z i)⁻¹) 0))).mp hVp
    have hai : 0 < a i := by
      by_contra! hn
      have : a i = 0 := le_antisymm hn (ha i)
      simp [this] at hprod
    have hmax : 0 < max ((p : ℝ)⁻¹ - (z i)⁻¹) 0 :=
      pos_of_mul_pos_right hprod hai.le
    have hx : 0 < (p : ℝ)⁻¹ - (z i)⁻¹ :=
      (lt_max_iff.mp hmax).resolve_right (lt_irrefl 0)
    have hstrict :
        (p : ℝ) * (a i * max ((p : ℝ)⁻¹ - (z i)⁻¹) 0) <
          (q : ℝ) * (a i * max ((q : ℝ)⁻¹ - (z i)⁻¹) 0) := by
      have hgap := mul_lt_mul_of_pos_right hqpR (inv_pos.mpr (hz i))
      have hqmax := mul_le_mul_of_nonneg_left
        (le_max_left ((q : ℝ)⁻¹ - (z i)⁻¹) 0) hqR.le
      have hpInv : (p : ℝ) * (p : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hp0.ne'
      have hqInv : (q : ℝ) * (q : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hqR.ne'
      rw [max_eq_left hx.le]
      have hsingle : (p : ℝ) * ((p : ℝ)⁻¹ - (z i)⁻¹) <
          (q : ℝ) * max ((q : ℝ)⁻¹ - (z i)⁻¹) 0 := by nlinarith
      have := mul_lt_mul_of_pos_left hsingle hai
      nlinarith
    have horder : (p : ℝ) * triangleMixture a z p <
        (q : ℝ) * triangleMixture a z q := by
      unfold triangleMixture
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_lt_sum (fun j _ => hterm j) ⟨i, hi, hstrict⟩
    have hscaledleft := mul_le_mul_of_nonneg_left hleft hqR.le
    have hscaledright := mul_le_mul_of_nonneg_left hright hp0.le
    nlinarith

#print axioms native_square_repair_triangle_tail_obstruction

end D5.S3.Weil.Separator.InertTriangleTailObstruction
