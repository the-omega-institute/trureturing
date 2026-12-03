/- GID: D5/S3/Weil/Separator/NativeTriangleMajorant
   generality: I
   mirror-B: D5/B/S3/Weil/Separator/NativeTriangleMajorant
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A strict triangular crossing controls the cost and scales of native majorants. -/

import D5.S3.Weil.Separator.InertTriangleTailObstruction

/-! Strict finite crossing certificates give an attained positive-majorant cost and
quantitative scale stability for the same native square-repaired Weil source. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
namespace D5.S3.Weil.Separator.NativeTriangleMajorant

open MeasureTheory Finset
open D5.S3.Weil.TestFunctions D5.S3.Weil.PrimePoleTerms
open D5.S3.Weil.Separator.InertTriangleTailObstruction

/-- The arithmetic cost above a fixed head of one triangular column. -/
def tailCost (w : ℕ → ℝ) (N : ℕ) (z : ℝ) : ℝ :=
  ∑' n : ℕ, if N < n then w n * max ((n : ℝ)⁻¹ - z⁻¹) 0 else 0

private def triangle (z : ℝ) (n : ℕ) : ℝ := max ((n : ℝ)⁻¹ - z⁻¹) 0

private theorem triangle_nonneg (z : ℝ) (n : ℕ) : 0 ≤ triangle z n := le_max_right _ _

private theorem triangle_zero (z : ℝ) (hz : 0 < z) (n : ℕ)
    (hn : z ≤ n) : triangle z n = 0 := by
  have hn0 : (0 : ℝ) < n := hz.trans_le hn
  exact max_eq_right (sub_nonpos.mpr ((inv_le_inv₀ hn0 hz).mpr hn))

private theorem triangle_positive (z : ℝ) (n : ℕ) (hn : 0 < n) (hnz : (n : ℝ) < z) :
    0 < triangle z n := by
  apply lt_of_lt_of_le _ (le_max_left _ _)
  exact sub_pos.mpr (inv_strictAnti₀ (by exact_mod_cast hn) hnz)

private theorem tail_summable (w : ℕ → ℝ) (N : ℕ) (z : ℝ) (hz : 0 < z) :
    Summable (fun n : ℕ => if N < n then w n * triangle z n else 0) := by
  apply summable_of_hasFiniteSupport
  apply (Finset.finite_toSet (range (⌈z⌉₊ + 1))).subset
  intro n hn
  by_contra hout
  have hzn : z ≤ n := by
    have hceil : ⌈z⌉₊ ≤ n := by simp only [mem_coe, mem_range] at hout; omega
    exact (Nat.le_ceil z).trans (by exact_mod_cast hceil)
  have ht := triangle_zero z hz n hzn
  exact hn (by simp [ht])

private theorem tail_eq_sum (w : ℕ → ℝ) (N R : ℕ) (z : ℝ)
    (hz : 0 < z) (hzR : z ≤ R) :
    tailCost w N z = ∑ n ∈ Icc (N + 1) R, w n * triangle z n := by
  classical
  unfold tailCost
  change (∑' n : ℕ, if N < n then w n * triangle z n else 0) = _
  rw [tsum_eq_sum (s := Icc (N + 1) R)]
  · apply sum_congr rfl
    intro n hn
    rw [ite_eq_left (by have := (mem_Icc.mp hn).1; omega)]
  · intro n hn
    by_cases hN : N < n
    · rw [ite_eq_left hN]
      have hnR : R < n := by
        have := not_and_or.mp (by simpa only [mem_Icc] using hn)
        omega
      rw [triangle_zero z hz n (hzR.trans (by exact_mod_cast hnR.le)), mul_zero]
    · exact ite_eq_right hN

private theorem tail_nonneg (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) (N : ℕ) (z : ℝ) :
    0 ≤ tailCost w N z := by
  apply tsum_nonneg
  intro n
  split_ifs
  · exact mul_nonneg (hw n) (triangle_nonneg z n)
  · rfl

private theorem tail_lower (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n)
    (N r : ℕ) (hNr : N < r) (z : ℝ) (hz : 0 < z) :
    (∑ n ∈ Icc (N + 1) (r - 1), w n * ((n : ℝ)⁻¹ - z⁻¹)) +
      w r * triangle z r ≤ tailCost w N z := by
  have hsum := (tail_summable w N z hz).sum_le_tsum (Icc (N + 1) r)
    (fun n _ => by
      split_ifs
      · exact mul_nonneg (hw n) (triangle_nonneg z n)
      · rfl)
  change _ ≤ ∑' n : ℕ, if N < n then w n * triangle z n else 0
  apply le_trans _ hsum
  have hsplit : Icc (N + 1) r = insert r (Icc (N + 1) (r - 1)) := by
    ext n
    simp only [mem_Icc, mem_insert]
    omega
  rw [hsplit, sum_insert (by simp only [mem_Icc]; omega), ite_eq_left hNr]
  have hbound : (∑ n ∈ Icc (N + 1) (r - 1), w n * ((n : ℝ)⁻¹ - z⁻¹)) ≤
      ∑ n ∈ Icc (N + 1) (r - 1), if N < n then w n * triangle z n else 0 := by
    apply sum_le_sum
    intro n hn
    rw [ite_eq_left (by have := (mem_Icc.mp hn).1; omega)]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) (hw n)
  linarith

private theorem hinge_slack (θ u : ℝ) :
    min θ (1 - θ) * |u| ≤ max u 0 - θ * u := by
  by_cases hu : 0 ≤ u
  · rw [abs_of_nonneg hu, max_eq_left hu]
    have h := mul_le_mul_of_nonneg_right (min_le_right θ (1 - θ)) hu
    nlinarith
  · have hu' : u ≤ 0 := le_of_not_ge hu
    rw [abs_of_nonpos hu', max_eq_right hu']
    have h := mul_le_mul_of_nonneg_right (min_le_left θ (1 - θ)) (neg_nonneg.mpr hu')
    nlinarith

private theorem crossing_parameters (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n)
    (N p r : ℕ) (hp : 0 < p) (hpr : p < r)
    (A D : ℝ) (hA : A = ∑ n ∈ Icc (N + 1) (r - 1), w n * (n : ℝ)⁻¹)
    (hneg : D - p * A < 0) (hpos : 0 < D - p * A + w r * (1 - (p : ℝ) / r)) :
    let θ := -(D - p * A) / (w r * (1 - (p : ℝ) / r))
    0 < w r ∧ 0 < θ ∧ θ < 1 ∧
      D + θ * w r = p * (A + θ * w r / r) ∧
      0 < (p : ℝ) * (A + θ * w r / r) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (hp.trans hpr)
  have hprR : (p : ℝ) < r := by exact_mod_cast hpr
  have hden : 0 < w r * (1 - (p : ℝ) / r) := by linarith
  have hwr : 0 < w r := by
    by_contra h
    have : w r = 0 := le_antisymm (le_of_not_gt h) (hw r)
    simp [this] at hden
  dsimp only
  set θ := -(D - p * A) / (w r * (1 - (p : ℝ) / r))
  have hθ0 : 0 < θ := div_pos (neg_pos.mpr hneg) hden
  have hθ1 : θ < 1 := (div_lt_one hden).mpr (by linarith)
  have hrel : θ * (w r * (1 - (p : ℝ) / r)) = -(D - p * A) :=
    div_mul_cancel₀ _ hden.ne'
  have hbalance : D + θ * w r = p * (A + θ * w r / r) := by
    rw [div_eq_mul_inv] at hrel ⊢
    nlinarith [hrel]
  have hA0 : 0 ≤ A := by
    rw [hA]
    exact sum_nonneg (fun n _ => mul_nonneg (hw n) (by positivity))
  exact ⟨hwr, hθ0, hθ1, hbalance,
    mul_pos hp0 (add_pos_of_nonneg_of_pos hA0 (div_pos (mul_pos hθ0 hwr) hr0))⟩

private theorem column_certificate (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n)
    (N p r : ℕ) (hp : 0 < p) (hNp : N < p) (hpr : p < r)
    (A D θ μ : ℝ)
    (hA : A = ∑ n ∈ Icc (N + 1) (r - 1), w n * (n : ℝ)⁻¹)
    (hD : D = ∑ n ∈ Icc (N + 1) (r - 1), w n)
    (hbalance : D + θ * w r = p * (A + θ * w r / r))
    (hμ : μ = p * (A + θ * w r / r))
    (z : ℝ) (hpz : (p : ℝ) < z) :
    μ * triangle z p + w r * min θ (1 - θ) * |z⁻¹ - (r : ℝ)⁻¹| ≤
      tailCost w N z := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hz : 0 < z := hp0.trans hpz
  have hlin : (∑ n ∈ Icc (N + 1) (r - 1), w n * ((n : ℝ)⁻¹ - z⁻¹)) = A - D * z⁻¹ := by
    rw [hA, hD]
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
  have htail := tail_lower w hw N r (hNp.trans hpr) z hz
  rw [hlin] at htail
  have hslack := mul_le_mul_of_nonneg_left (hinge_slack θ ((r : ℝ)⁻¹ - z⁻¹)) (hw r)
  rw [abs_sub_comm (r : ℝ)⁻¹ z⁻¹] at hslack
  have htri : triangle z p = (p : ℝ)⁻¹ - z⁻¹ := by
    apply max_eq_left
    exact le_of_lt (sub_pos.mpr (inv_strictAnti₀ hp0 hpz))
  rw [htri]
  have hmup : μ * (p : ℝ)⁻¹ = A + θ * w r / r := by
    calc
      _ = ((p : ℝ) * (p : ℝ)⁻¹) * (A + θ * w r / r) := by rw [hμ]; ring
      _ = _ := by rw [mul_inv_cancel₀ hp0.ne', one_mul]
  have hmuD : μ = D + θ * w r := by linarith [hμ, hbalance]
  dsimp only [triangle] at htail hslack
  rw [mul_sub, hmup, hmuD]
  rw [div_eq_mul_inv] at *
  nlinarith

private theorem contact_cost (w : ℕ → ℝ) (N p r : ℕ)
    (hp : 0 < p) (hNp : N < p) (hpr : p < r)
    (A D θ μ : ℝ)
    (hA : A = ∑ n ∈ Icc (N + 1) (r - 1), w n * (n : ℝ)⁻¹)
    (hD : D = ∑ n ∈ Icc (N + 1) (r - 1), w n)
    (hbalance : D + θ * w r = p * (A + θ * w r / r))
    (hμ : μ = p * (A + θ * w r / r)) :
    tailCost w N r = μ * triangle r p := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (hp.trans hpr)
  rw [tail_eq_sum w N r r hr0 le_rfl]
  have hsplit : Icc (N + 1) r = insert r (Icc (N + 1) (r - 1)) := by
    ext n
    simp only [mem_Icc, mem_insert]
    omega
  rw [hsplit, sum_insert (by simp only [mem_Icc]; omega)]
  have hzero : triangle (r : ℝ) r = 0 := by simp [triangle]
  rw [hzero, mul_zero, zero_add]
  have htri (n : ℕ) (hn : n ∈ Icc (N + 1) (r - 1)) :
      triangle (r : ℝ) n = (n : ℝ)⁻¹ - (r : ℝ)⁻¹ := by
    apply max_eq_left
    have hn0 : (0 : ℝ) < n := by have := (mem_Icc.mp hn).1; exact_mod_cast (by omega : 0 < n)
    have hnr : (n : ℝ) ≤ r := by have := (mem_Icc.mp hn).2; exact_mod_cast (by omega : n ≤ r)
    exact sub_nonneg.mpr (inv_anti₀ hn0 hnr)
  simp_rw [sum_congr rfl (fun n hn => congrArg (w n * ·) (htri n hn))]
  have hsum : (∑ n ∈ Icc (N + 1) (r - 1), w n * ((n : ℝ)⁻¹ - (r : ℝ)⁻¹)) =
      A - D * (r : ℝ)⁻¹ := by
    rw [hA, hD]
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
  rw [hsum]
  have ht : triangle (r : ℝ) p = (p : ℝ)⁻¹ - (r : ℝ)⁻¹ := by
    apply max_eq_left
    exact sub_nonneg.mpr (inv_anti₀ hp0 (by exact_mod_cast hpr.le))
  rw [ht, mul_sub]
  have hmup : μ * (p : ℝ)⁻¹ = A + θ * w r / r := by
    calc
      _ = ((p : ℝ) * (p : ℝ)⁻¹) * (A + θ * w r / r) := by rw [hμ]; ring
      _ = _ := by rw [mul_inv_cancel₀ hp0.ne', one_mul]
  have hmuD : μ = D + θ * w r := by linarith [hμ, hbalance]
  rw [hmup, hmuD, div_eq_mul_inv]
  ring

private theorem mixture_certificate (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n)
    (N p r : ℕ) (hp : 0 < p) (hNp : N < p) (hpr : p < r)
    (A D θ μ : ℝ)
    (hA : A = ∑ n ∈ Icc (N + 1) (r - 1), w n * (n : ℝ)⁻¹)
    (hD : D = ∑ n ∈ Icc (N + 1) (r - 1), w n)
    (hbalance : D + θ * w r = p * (A + θ * w r / r))
    (hμ : μ = p * (A + θ * w r / r))
    (k : ℕ) (a z : Fin k → ℝ) (ha : ∀ i, 0 ≤ a i) (hz : ∀ i, 0 < z i) :
    μ * triangleMixture a z p + w r * min θ (1 - θ) *
      (∑ i, if (p : ℝ) < z i then a i * |(z i)⁻¹ - (r : ℝ)⁻¹| else 0) ≤
      ∑ i, a i * tailCost w N (z i) := by
  classical
  have hcol (i : Fin k) : μ * triangle (z i) p + w r * min θ (1 - θ) *
      (if (p : ℝ) < z i then |(z i)⁻¹ - (r : ℝ)⁻¹| else 0) ≤ tailCost w N (z i) := by
    by_cases he : (p : ℝ) < z i
    · rw [ite_eq_left he]
      exact column_certificate w hw N p r hp hNp hpr A D θ μ hA hD hbalance hμ (z i) he
    · rw [ite_eq_right he, triangle_zero (z i) (hz i) p (le_of_not_gt he)]
      simpa using tail_nonneg w hw N (z i)
  calc
    _ = ∑ i, (μ * (a i * triangle (z i) p) + w r * min θ (1 - θ) *
        (if (p : ℝ) < z i then a i * |(z i)⁻¹ - (r : ℝ)⁻¹| else 0)) := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      rfl
    _ = ∑ i, a i * (μ * triangle (z i) p + w r * min θ (1 - θ) *
        (if (p : ℝ) < z i then |(z i)⁻¹ - (r : ℝ)⁻¹| else 0)) := by
      apply sum_congr rfl
      intro i _
      split_ifs <;> ring
    _ ≤ _ := sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hcol i) (ha i))

private theorem native_prime (p : ℕ) (hp : p.Prime) (f : WeilTestFunction) (m : ℝ)
    (hw : ∀ n : ℕ, 2 ≤ n → nativePrimeWeight f n = if n = p ^ 2 then m / p else 0) :
    (primeTerm (convolutionSquare f)).re = 2 * Real.log p * (m / p) := by
  rw [primeTerm, Complex.re_tsum (primeSummand_summable _)]
  have hterm (n : ℕ) : (primeSummand (convolutionSquare f) n).re =
      2 * ArithmeticFunction.vonMangoldt n * nativePrimeWeight f n := by
    simp only [primeSummand, convolutionSquare_even, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, Complex.add_re, nativePrimeWeight]
    rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      zero_mul, add_zero, sub_zero]
    ring
  simp_rw [hterm]
  rw [tsum_eq_single (p ^ 2)]
  · rw [hw _ (by nlinarith [hp.two_le]), ite_eq_left rfl,
      ArithmeticFunction.vonMangoldt_apply_pow (by decide),
      ArithmeticFunction.vonMangoldt_apply_prime hp]
  · intro n hn
    by_cases hn2 : 2 ≤ n
    · rw [hw n hn2, ite_eq_right hn, mul_zero]
    · have h01 : n = 0 ∨ n = 1 := by omega
      rcases h01 with rfl | rfl <;> simp

private theorem crossing_orders (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n)
    (N p r : ℕ) (A D : ℝ)
    (hA : A = ∑ n ∈ Icc (N + 1) (r - 1), w n * (n : ℝ)⁻¹)
    (hD : D = ∑ n ∈ Icc (N + 1) (r - 1), w n)
    (hneg : D - p * A < 0)
    (hpos : 0 < D - p * A + w r * (1 - (p : ℝ) / r)) :
    N < p ∧ p < r := by
  have hNp : N < p := by
    by_contra h
    have hpN : p ≤ N := le_of_not_gt h
    have hterms (n : ℕ) (hn : n ∈ Icc (N + 1) (r - 1)) :
        0 ≤ w n - (p : ℝ) * (w n * (n : ℝ)⁻¹) := by
      have hn0 : (0 : ℝ) < n := by
        have := (mem_Icc.mp hn).1
        exact_mod_cast (by omega : 0 < n)
      have hpn : (p : ℝ) ≤ n := by
        have := (mem_Icc.mp hn).1
        exact_mod_cast (by omega : p ≤ n)
      have hratio : (p : ℝ) * (n : ℝ)⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv]
        exact (div_le_one hn0).mpr hpn
      have hm := mul_le_mul_of_nonneg_left hratio (hw n)
      nlinarith
    have hs := sum_nonneg hterms
    rw [sum_sub_distrib, ← mul_sum] at hs
    rw [hD, hA] at hneg
    linarith
  have hr : 0 < r := by
    by_contra h
    have hrz : r = 0 := by omega
    have hempty : Icc (N + 1) (r - 1) = ∅ := by
      rw [hrz]
      exact Icc_eq_empty_of_lt (by omega)
    rw [hD, hA, hempty] at hneg
    simp at hneg
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hden : 0 < w r * (1 - (p : ℝ) / r) := by linarith
  have hwr : 0 < w r := by
    by_contra h
    have hz : w r = 0 := le_antisymm (le_of_not_gt h) (hw r)
    simp [hz] at hden
  have hd := (mul_pos_iff_of_pos_left hwr).mp hden
  have hprR : (p : ℝ) < r := (div_lt_one hrR).mp (by linarith)
  exact ⟨hNp, by exact_mod_cast hprR⟩

private theorem crossing_prime_gt_two (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n)
    (N p r : ℕ) (hN : 1 ≤ N) (hp : p.Prime)
    (hneg : (∑ n ∈ Icc (N + 1) (r - 1), w n) -
      p * (∑ n ∈ Icc (N + 1) (r - 1), w n * (n : ℝ)⁻¹) < 0) : 2 < p := by
  by_contra hp3
  have hp2 : p = 2 := by have := hp.two_le; omega
  subst p
  have hterms (n : ℕ) (hn : n ∈ Icc (N + 1) (r - 1)) :
      0 ≤ w n - 2 * (w n * (n : ℝ)⁻¹) := by
    have hnR : (2 : ℝ) ≤ n := by have := (mem_Icc.mp hn).1; exact_mod_cast (by omega : 2 ≤ n)
    have hi : (n : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hnR
    have hm := mul_le_mul_of_nonneg_left hi (hw n)
    norm_num at hm
    nlinarith
  have hs := sum_nonneg hterms
  rw [sum_sub_distrib, ← mul_sum] at hs
  norm_num at hneg
  linarith

/-- A strict finite crossing gives a sharp majorant cost and a quantitative penalty
for every effective scale away from its contact, on an actual square-repaired Weil source. -/
theorem native_majorant_cost_stability
    (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) (N p r : ℕ)
    (hN : 1 ≤ N) (hp : p.Prime)
    (hwp : 0 < w p) (hwpsq : w (p ^ 2) = 0) :
    let A := ∑ n ∈ Icc (N + 1) (r - 1), w n * (n : ℝ)⁻¹
    let D := ∑ n ∈ Icc (N + 1) (r - 1), w n
    D - p * A < 0 → 0 < D - p * A + w r * (1 - (p : ℝ) / r) →
    let θ := -(D - p * A) / (w r * (1 - (p : ℝ) / r))
    let μ := (p : ℝ) * (A + θ * w r / r)
    let κ := min θ (1 - θ)
    ∃ (f : WeilTestFunction) (m : ℝ), 0 < m ∧
      (∀ x : ℝ, (f x).im = 0 ∧ 0 ≤ (f x).re) ∧
      (∀ n : ℕ, 2 ≤ n → nativePrimeWeight f n = if n = p ^ 2 then m / p else 0) ∧
      (∀ n : ℕ, 2 ≤ n → squareRepair f n =
        (if n = p ^ 2 then m / p else 0) + (if n = p then m / p else 0)) ∧
      (primeTerm (convolutionSquare f)).re = 2 * Real.log p * (m / p) ∧
      0 < μ ∧ 0 < κ ∧
      (∀ (k : ℕ) (a z : Fin k → ℝ), (∀ i, 0 ≤ a i) → (∀ i, 0 < z i) →
        ((∀ n : ℕ, N < n → 0 < w n → squareRepair f n ≤ triangleMixture a z n) ↔
          m / p ≤ triangleMixture a z p)) ∧
      (∀ (k : ℕ) (a z : Fin k → ℝ), (∀ i, 0 ≤ a i) → (∀ i, 0 < z i) →
        μ * triangleMixture a z p + w r * κ *
          (∑ i, if (p : ℝ) < z i then a i * |(z i)⁻¹ - (r : ℝ)⁻¹| else 0) ≤
          ∑ i, a i * tailCost w N (z i)) ∧
      (∀ (k : ℕ) (a z : Fin k → ℝ), (∀ i, 0 ≤ a i) → (∀ i, 0 < z i) →
        m / p ≤ triangleMixture a z p →
        (∑ i, a i * tailCost w N (z i)) = μ * (m / p) →
        triangleMixture a z p = m / p ∧
          ∀ i, 0 < a i → (p : ℝ) < z i → z i = r) ∧
      ∃ a : ℝ, 0 < a ∧ a * max ((p : ℝ)⁻¹ - (r : ℝ)⁻¹) 0 = m / p ∧
        a * tailCost w N r = μ * (m / p) := by
  classical
  let A := ∑ n ∈ Icc (N + 1) (r - 1), w n * (n : ℝ)⁻¹
  let D := ∑ n ∈ Icc (N + 1) (r - 1), w n
  dsimp only
  intro hneg hpos
  obtain ⟨hNp, hpr⟩ := crossing_orders w hw N p r A D rfl rfl hneg hpos
  let θ := -(D - p * A) / (w r * (1 - (p : ℝ) / r))
  let μ := (p : ℝ) * (A + θ * w r / r)
  let κ := min θ (1 - θ)
  have hpars := crossing_parameters w hw N p r hp.pos hpr A D rfl hneg hpos
  change 0 < w r ∧ 0 < θ ∧ θ < 1 ∧ D + θ * w r = μ ∧ 0 < μ at hpars
  obtain ⟨hwr, hθ, hθ1, hbalance, hμ⟩ := hpars
  have hκ : 0 < κ := lt_min hθ (sub_pos.mpr hθ1)
  have hp3 : 2 < p := crossing_prime_gt_two w hw N p r hN hp hneg
  obtain ⟨f, m, hm, hf, hsample, _⟩ := native_square_repair_triangle_tail_obstruction
    p 2 0 hp (by norm_num) hp3 (by norm_num)
  have hrepair := repair_samples p hp f (m / p) hsample
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hB : 0 < m / (p : ℝ) := div_pos hm hpR
  have hpsq : p < p ^ 2 := by nlinarith [hp.two_le]
  have hbound := mixture_certificate w hw N p r hp.pos hNp hpr A D θ μ
    rfl rfl hbalance rfl
  refine ⟨f, m, hm, hf, hsample, hrepair, native_prime p hp f m hsample,
    hμ, hκ, ?_, hbound, ?_, ?_⟩
  · intro k a z ha _hz
    constructor
    · intro h
      have hs := h p hNp hwp
      simpa [hrepair p hp.two_le, ne_of_lt hpsq] using hs
    · intro hcover n hNn hwn
      have hn2 : 2 ≤ n := by omega
      have hsq : n ≠ p ^ 2 := by rintro rfl; rw [hwpsq] at hwn; exact lt_irrefl _ hwn
      rw [hrepair n hn2, ite_eq_right hsq]
      by_cases hnp : n = p
      · subst n
        simpa using hcover
      · rw [ite_eq_right hnp, zero_add]
        apply sum_nonneg
        intro i _
        exact mul_nonneg (ha i) (le_max_right _ _)
  · intro k a z ha hz hcover heq
    let E := ∑ i, if (p : ℝ) < z i then a i * |(z i)⁻¹ - (r : ℝ)⁻¹| else 0
    have hE : 0 ≤ E := sum_nonneg (by
      intro i _
      split_ifs
      · exact mul_nonneg (ha i) (abs_nonneg _)
      · rfl)
    have hmix := hbound k a z ha hz
    change μ * triangleMixture a z p + w r * κ * E ≤ _ at hmix
    rw [heq] at hmix
    have hpen : 0 ≤ w r * κ * E := mul_nonneg (mul_pos hwr hκ).le hE
    have hsat : triangleMixture a z p = m / p := by
      apply (mul_left_cancel₀ hμ.ne')
      exact le_antisymm (by linarith [hmix, hpen]) (mul_le_mul_of_nonneg_left hcover hμ.le)
    have hprod : w r * κ * E = 0 := by rw [hsat] at hmix; nlinarith [hpen]
    have hEz : E = 0 := (mul_eq_zero.mp hprod).resolve_left (mul_pos hwr hκ).ne'
    refine ⟨hsat, ?_⟩
    intro i hai heffective
    have hterm : (if (p : ℝ) < z i then a i * |(z i)⁻¹ - (r : ℝ)⁻¹| else 0) = 0 := by
      exact (sum_eq_zero_iff_of_nonneg (by
        intro j _
        split_ifs
        · exact mul_nonneg (ha j) (abs_nonneg _)
        · rfl)).mp hEz i (mem_univ i)
    rw [ite_eq_left heffective] at hterm
    have hinv : (z i)⁻¹ = (r : ℝ)⁻¹ :=
      sub_eq_zero.mp (abs_eq_zero.mp ((mul_eq_zero.mp hterm).resolve_left hai.ne'))
    exact inv_inj.mp hinv
  · have ht : 0 < triangle (r : ℝ) p := triangle_positive r p hp.pos (by exact_mod_cast hpr)
    have hcontact := contact_cost w N p r hp.pos hNp hpr A D θ μ rfl rfl hbalance rfl
    refine ⟨(m / p) / triangle (r : ℝ) p, div_pos hB ht, ?_, ?_⟩
    · exact div_mul_cancel₀ _ ht.ne'
    · rw [hcontact]
      calc
        _ = μ * ((m / p) / triangle (r : ℝ) p * triangle (r : ℝ) p) := by ring
        _ = _ := by rw [div_mul_cancel₀ _ ht.ne']

#print axioms native_majorant_cost_stability

end D5.S3.Weil.Separator.NativeTriangleMajorant
