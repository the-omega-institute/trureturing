/- GID: D5/S3/Analytic/Regularity/GoldenGermThirdNormalizedFactorMajorant
   generality: I
   mirror-B: D5/B/S3/Analytic/Regularity/GoldenGermThirdNormalizedFactorMajorant
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   digest: The third normalized golden germ has a locally uniform prime majorant. -/
import D5.S3.Analytic.EulerGerm.GoldenGermThirdOrderFactorization
import D5.S3.Analytic.EulerGerm.GermProductBound
import D5.S3.Analytic.EulerGerm.LocalFactorZeroDivisor
/- Library-search audit trail (2026-09-03):
   Repository search found the frozen pointwise third-order deviation theorem
   but no locally uniform majorant. Pinned Mathlib supplies the locally uniform
   product M-test and the complex-power, rpow, tsum, and differentiability API. -/
namespace D5.S3.Analytic.Regularity.GoldenGermThirdNormalizedFactorMajorant
set_option autoImplicit false
set_option relaxedAutoImplicit false
open D5.S3.Analytic.GoldenEulerBeta
open D5.S3.Analytic.EulerGerm.GoldenLocalFactor
open D5.S3.Analytic.EulerGerm.GoldenGermThirdOrderFactorization
open D5.S3.Analytic.EulerGerm.GoldenGermThirdOrderLedger
open D5.S3.Analytic.EulerGerm.LocalFactorZeroDivisor
noncomputable section
private theorem mixed_mode_norm_le_boundary (sigma : Real) (s : Complex)
    (hssigma : sigma <= s.re) (p : Nat.Primes) (a b : Nat)
    (hweight : 0 <= (a : Real) * Real.goldenRatio ^ 2 +
      (b : Real) * Real.goldenRatio ^ 3) :
    ‖((p : Complex) ^ (-s * ((Real.goldenRatio ^ 2 : Real) : Complex))) ^ a *
     ((p : Complex) ^ (-s * ((Real.goldenRatio ^ 3 : Real) : Complex))) ^ b‖ <=
    ‖((p : Complex) ^ (-(sigma : Complex) *
      ((Real.goldenRatio ^ 2 : Real) : Complex))) ^ a *
     ((p : Complex) ^ (-(sigma : Complex) *
      ((Real.goldenRatio ^ 3 : Real) : Complex))) ^ b‖ := by
  rw [← mixed_mode_cpow s p a b,
    ← mixed_mode_cpow (sigma : Complex) p a b]
  apply Complex.norm_natCast_cpow_le_norm_natCast_cpow_of_pos p.prop.pos
  simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]
  nlinarith
private theorem uniform_majorant (sigma : Real)
    (hsigma : 1 / Real.goldenRatio ^ 5 < sigma) :
    ∃ u : Nat.Primes -> Real, Summable u ∧
      ∀ p : Nat.Primes, ∀ s : Complex, sigma <= s.re ->
        let x := (p : Complex) ^
          (-s * ((Real.goldenRatio ^ 2 : Real) : Complex))
        let y := (p : Complex) ^
          (-s * ((Real.goldenRatio ^ 3 : Real) : Complex))
        ‖(1 - y ^ 2)⁻¹ * (1 - x ^ 2 * y) *
            (1 - y) * (1 + x)⁻¹ * germLocalFactor s p - 1‖ <= u p := by
  let tailBound : Nat.Primes -> Real := fun p =>
    ∑' k : Nat,
      ‖(p : Complex) ^
        (-(sigma : Complex) * (o5Beta (k + 6) : Complex))‖
  let modeBound : Nat -> Nat -> Nat.Primes -> Real := fun a b p =>
    ‖((p : Complex) ^
        (-(sigma : Complex) *
          ((Real.goldenRatio ^ 2 : Real) : Complex))) ^ a *
      ((p : Complex) ^
        (-(sigma : Complex) *
          ((Real.goldenRatio ^ 3 : Real) : Complex))) ^ b‖
  let qx : Real := (2 : Real) ^ (-sigma * Real.goldenRatio ^ 2)
  let qy : Real := (2 : Real) ^ (-sigma * (2 * Real.goldenRatio ^ 3))
  let Cx : Real := 1 / (1 - qx)
  let Cy : Real := 1 / (1 - qy)
  let remainderBound : Nat.Primes -> Real := fun p =>
    Cx * (modeBound 1 2 p + modeBound 3 1 p + modeBound 2 2 p +
      modeBound 1 3 p + 2 * tailBound p)
  let u : Nat.Primes -> Real := fun p =>
    Cy * (2 * remainderBound p + modeBound 2 3 p + modeBound 4 2 p)
  have hsigma_pos : 0 < sigma := lt_trans (by positivity) hsigma
  have hcube : Real.goldenRatio ^ 3 = 2 * Real.goldenRatio + 1 := by
    calc
      Real.goldenRatio ^ 3 =
          Real.goldenRatio * Real.goldenRatio ^ 2 := by ring
      _ = Real.goldenRatio * (Real.goldenRatio + 1) := by
        rw [Real.goldenRatio_sq]
      _ = 2 * Real.goldenRatio + 1 := by
        nlinarith [Real.goldenRatio_sq]
  have hgoldenFifth : Real.goldenRatio ^ 5 =
      Real.goldenRatio ^ 2 + 2 * Real.goldenRatio ^ 3 := by
    have hfifth : Real.goldenRatio ^ 5 = 3 + 5 * Real.goldenRatio := by
      calc
        Real.goldenRatio ^ 5 =
            Real.goldenRatio ^ 3 * Real.goldenRatio ^ 2 := by ring
        _ = (2 * Real.goldenRatio + 1) *
            (Real.goldenRatio + 1) := by
          rw [hcube, Real.goldenRatio_sq]
        _ = 3 + 5 * Real.goldenRatio := by
          nlinarith [Real.goldenRatio_sq]
    rw [hfifth, hcube, Real.goldenRatio_sq]
    ring
  have h12 : Real.goldenRatio ^ 5 <=
      ((1 : Nat) : Real) * Real.goldenRatio ^ 2 +
        ((2 : Nat) : Real) * Real.goldenRatio ^ 3 := by
    simpa using hgoldenFifth.le
  have h31 : Real.goldenRatio ^ 5 <=
      ((3 : Nat) : Real) * Real.goldenRatio ^ 2 +
        ((1 : Nat) : Real) * Real.goldenRatio ^ 3 := by
    rw [hgoldenFifth, hcube, Real.goldenRatio_sq]
    norm_num
    nlinarith
  have h22 : Real.goldenRatio ^ 5 <=
      ((2 : Nat) : Real) * Real.goldenRatio ^ 2 +
        ((2 : Nat) : Real) * Real.goldenRatio ^ 3 := by
    rw [hgoldenFifth]
    norm_num
    nlinarith [sq_pos_of_pos Real.goldenRatio_pos]
  have h13 : Real.goldenRatio ^ 5 <=
      ((1 : Nat) : Real) * Real.goldenRatio ^ 2 +
        ((3 : Nat) : Real) * Real.goldenRatio ^ 3 := by
    rw [hgoldenFifth]
    norm_num
    nlinarith [show 0 < Real.goldenRatio ^ 3 by positivity]
  have h23 : Real.goldenRatio ^ 5 <=
      ((2 : Nat) : Real) * Real.goldenRatio ^ 2 +
        ((3 : Nat) : Real) * Real.goldenRatio ^ 3 := by
    rw [hgoldenFifth]
    norm_num
    nlinarith [sq_pos_of_pos Real.goldenRatio_pos,
      show 0 < Real.goldenRatio ^ 3 by positivity]
  have h42 : Real.goldenRatio ^ 5 <=
      ((4 : Nat) : Real) * Real.goldenRatio ^ 2 +
        ((2 : Nat) : Real) * Real.goldenRatio ^ 3 := by
    rw [hgoldenFifth]
    norm_num
    nlinarith [sq_pos_of_pos Real.goldenRatio_pos]
  have hqxlt : qx < 1 := by
    dsimp [qx]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
      (mul_neg_of_neg_of_pos (neg_neg_of_pos hsigma_pos)
        (sq_pos_of_pos Real.goldenRatio_pos))
  have hqylt : qy < 1 := by
    dsimp [qy]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
      (mul_neg_of_neg_of_pos (neg_neg_of_pos hsigma_pos) (by positivity))
  have hCx : 0 <= Cx := by dsimp [Cx]; positivity
  have hCy : 0 <= Cy := by dsimp [Cy]; positivity
  have hsigmaNorm := sixth_tail_norm_summable
    (sigma : Complex) (by simpa using hsigma)
  have htailBound : Summable tailBound := by
    simpa [tailBound] using hsigmaNorm.prod
  have hm12 : Summable (modeBound 1 2) := by
    simpa [modeBound] using
      mixed_mode_norm_summable (sigma : Complex) (by simpa using hsigma) 1 2 h12
  have hm31 : Summable (modeBound 3 1) := by
    simpa [modeBound] using
      mixed_mode_norm_summable (sigma : Complex) (by simpa using hsigma) 3 1 h31
  have hm22 : Summable (modeBound 2 2) := by
    simpa [modeBound] using
      mixed_mode_norm_summable (sigma : Complex) (by simpa using hsigma) 2 2 h22
  have hm13 : Summable (modeBound 1 3) := by
    simpa [modeBound] using
      mixed_mode_norm_summable (sigma : Complex) (by simpa using hsigma) 1 3 h13
  have hm23 : Summable (modeBound 2 3) := by
    simpa [modeBound] using
      mixed_mode_norm_summable (sigma : Complex) (by simpa using hsigma) 2 3 h23
  have hm42 : Summable (modeBound 4 2) := by
    simpa [modeBound] using
      mixed_mode_norm_summable (sigma : Complex) (by simpa using hsigma) 4 2 h42
  have hremMajor : Summable (fun p : Nat.Primes =>
      modeBound 1 2 p + modeBound 3 1 p + modeBound 2 2 p +
        modeBound 1 3 p + 2 * tailBound p) :=
    (((hm12.add hm31).add hm22).add hm13).add (htailBound.mul_left 2)
  have hremBound : Summable remainderBound := by
    simpa [remainderBound] using hremMajor.mul_left Cx
  have hu : Summable u := by
    simpa [u] using
      (((hremBound.mul_left 2).add hm23).add hm42).mul_left Cy
  refine ⟨u, hu, ?_⟩
  intro p s hssigma
  dsimp only
  have hs : 1 / Real.goldenRatio ^ 5 < s.re :=
    hsigma.trans_le hssigma
  let x : Complex := (p : Complex) ^
    (-s * ((Real.goldenRatio ^ 2 : Real) : Complex))
  let y : Complex := (p : Complex) ^
    (-s * ((Real.goldenRatio ^ 3 : Real) : Complex))
  let tail : Complex := ∑' k : Nat,
    (p : Complex) ^ (-s * (o5Beta (k + 6) : Complex))
  let remainder : Complex := (1 + x)⁻¹ *
    (x * y ^ 2 - x ^ 3 * y - x ^ 2 * y ^ 2 - x * y ^ 3 +
      (1 - y) * tail)
  have hsNorm := sixth_tail_norm_summable s hs
  have htail : ‖tail‖ <= tailBound p := by
    refine (norm_tsum_le_tsum_norm (hsNorm.prod_factor p)).trans ?_
    exact (hsNorm.prod_factor p).tsum_le_tsum
      (fun k =>
        D5.S3.Analytic.EulerGerm.GermProductBound.germ_mode_norm_le
          sigma s hssigma p (k + 6))
      (hsigmaNorm.prod_factor p)
  have hxInv : ‖(1 + x)⁻¹‖ <= Cx := by
    have hxq : ‖x‖ <= qx := by
      calc
        ‖x‖ <= modeBound 1 0 p := by
          simpa [x, modeBound] using
            mixed_mode_norm_le_boundary sigma s hssigma p 1 0 (by positivity)
        _ <= qx := by
          simpa [modeBound, qx] using
            mixed_mode_norm_le_two (sigma : Complex)
              (by simpa using hsigma) p 1 0 (by positivity)
    have hlower : 1 - qx <= ‖1 + x‖ := by
      calc
        1 - qx <= 1 - ‖x‖ := sub_le_sub_left hxq 1
        _ = ‖(1 : Complex)‖ - ‖-x‖ := by simp
        _ <= ‖(1 : Complex) - (-x)‖ := norm_sub_norm_le _ _
        _ = ‖1 + x‖ := by simp only [sub_neg_eq_add]
    rw [norm_inv]
    simpa [Cx, one_div] using
      one_div_le_one_div_of_le (sub_pos.mpr hqxlt) hlower
  have hyInv : ‖(1 - y ^ 2)⁻¹‖ <= Cy := by
    have hyq : ‖y ^ 2‖ <= qy := by
      calc
        ‖y ^ 2‖ <= modeBound 0 2 p := by
          simpa [x, y, modeBound] using
            mixed_mode_norm_le_boundary sigma s hssigma p 0 2 (by positivity)
        _ <= qy := by
          simpa [modeBound, qy] using
            mixed_mode_norm_le_two (sigma : Complex)
              (by simpa using hsigma) p 0 2 (by positivity)
    have hlower : 1 - qy <= ‖1 - y ^ 2‖ := by
      calc
        1 - qy <= 1 - ‖y ^ 2‖ := sub_le_sub_left hyq 1
        _ = ‖(1 : Complex)‖ - ‖y ^ 2‖ := by simp
        _ <= ‖(1 : Complex) - y ^ 2‖ := norm_sub_norm_le _ _
    rw [norm_inv]
    simpa [Cy, one_div] using
      one_div_le_one_div_of_le (sub_pos.mpr hqylt) hlower
  have hyNorm : ‖y‖ <= 1 := by
    simpa [x, y] using mixed_mode_norm_le_one s hs p 0 1 (by positivity)
  have haNorm : ‖x ^ 2 * y‖ <= 1 := by
    simpa [x, y] using mixed_mode_norm_le_one s hs p 2 1 (by positivity)
  have hyMinus : 1 - y ^ 2 ≠ 0 := by
    rw [sub_ne_zero]
    intro heq
    have hlt : ‖y ^ 2‖ < 1 := by
      simpa [x, y] using mixed_mode_norm_lt_one s hs p 0 2 (by positivity)
    rw [← heq, norm_one] at hlt
    exact lt_irrefl 1 hlt
  have hm12Bound : ‖x * y ^ 2‖ <= modeBound 1 2 p := by
    simpa [x, y, modeBound] using
      mixed_mode_norm_le_boundary sigma s hssigma p 1 2 (by positivity)
  have hm31Bound : ‖x ^ 3 * y‖ <= modeBound 3 1 p := by
    simpa [x, y, modeBound] using
      mixed_mode_norm_le_boundary sigma s hssigma p 3 1 (by positivity)
  have hm22Bound : ‖x ^ 2 * y ^ 2‖ <= modeBound 2 2 p := by
    simpa [x, y, modeBound] using
      mixed_mode_norm_le_boundary sigma s hssigma p 2 2 (by positivity)
  have hm13Bound : ‖x * y ^ 3‖ <= modeBound 1 3 p := by
    simpa [x, y, modeBound] using
      mixed_mode_norm_le_boundary sigma s hssigma p 1 3 (by positivity)
  have htailPart : ‖(1 - y) * tail‖ <= 2 * ‖tail‖ := by
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    calc
      ‖1 - y‖ <= ‖(1 : Complex)‖ + ‖y‖ := norm_sub_le _ _
      _ <= 2 := by norm_num; linarith
  have hinside :
      ‖x * y ^ 2 - x ^ 3 * y - x ^ 2 * y ^ 2 - x * y ^ 3 +
          (1 - y) * tail‖ <=
        modeBound 1 2 p + modeBound 3 1 p + modeBound 2 2 p +
          modeBound 1 3 p + 2 * tailBound p := by
    calc
      ‖x * y ^ 2 - x ^ 3 * y - x ^ 2 * y ^ 2 - x * y ^ 3 +
          (1 - y) * tail‖ <=
          ‖x * y ^ 2 - x ^ 3 * y - x ^ 2 * y ^ 2 - x * y ^ 3‖ +
            ‖(1 - y) * tail‖ := norm_add_le _ _
      _ <= (‖x * y ^ 2‖ + ‖x ^ 3 * y‖ + ‖x ^ 2 * y ^ 2‖ +
          ‖x * y ^ 3‖) + 2 * ‖tail‖ := by
        have h1 := norm_sub_le (x * y ^ 2) (x ^ 3 * y)
        have h2 := norm_sub_le (x * y ^ 2 - x ^ 3 * y) (x ^ 2 * y ^ 2)
        have h3 := norm_sub_le
          (x * y ^ 2 - x ^ 3 * y - x ^ 2 * y ^ 2) (x * y ^ 3)
        linarith
      _ <= modeBound 1 2 p + modeBound 3 1 p + modeBound 2 2 p +
          modeBound 1 3 p + 2 * tailBound p := by
        gcongr
  have hremBound : ‖remainder‖ <= remainderBound p := by
    rw [show remainder = (1 + x)⁻¹ *
        (x * y ^ 2 - x ^ 3 * y - x ^ 2 * y ^ 2 - x * y ^ 3 +
          (1 - y) * tail) from rfl, norm_mul]
    exact mul_le_mul hxInv hinside (norm_nonneg _) hCx
  have hSecond :
      (1 - y) * (1 + x)⁻¹ * germLocalFactor s p =
        1 - y ^ 2 + x ^ 2 * y + remainder := by
    simpa [x, y, tail, remainder] using
      second_normalized_explicit_remainder s hs p
  have hdeviation :
      (1 - y ^ 2)⁻¹ * (1 - x ^ 2 * y) *
          (1 - y) * (1 + x)⁻¹ * germLocalFactor s p - 1 =
        (1 - y ^ 2)⁻¹ *
          (remainder - (x ^ 2 * y) * remainder +
            (x ^ 2 * y) * y ^ 2 - (x ^ 2 * y) ^ 2) := by
    calc
      (1 - y ^ 2)⁻¹ * (1 - x ^ 2 * y) *
          (1 - y) * (1 + x)⁻¹ * germLocalFactor s p - 1 =
          (1 - y ^ 2)⁻¹ * (1 - x ^ 2 * y) *
            ((1 - y) * (1 + x)⁻¹ * germLocalFactor s p) - 1 := by ring
      _ = (1 - y ^ 2)⁻¹ *
          (remainder - (x ^ 2 * y) * remainder +
            (x ^ 2 * y) * y ^ 2 - (x ^ 2 * y) ^ 2) := by
        rw [hSecond]
        field_simp [hyMinus]
        ring
  have hm23Bound : ‖(x ^ 2 * y) * y ^ 2‖ <= modeBound 2 3 p := by
    have heq : (x ^ 2 * y) * y ^ 2 = x ^ 2 * y ^ 3 := by ring
    rw [heq]
    simpa [x, y, modeBound] using
      mixed_mode_norm_le_boundary sigma s hssigma p 2 3 (by positivity)
  have hm42Bound : ‖(x ^ 2 * y) ^ 2‖ <= modeBound 4 2 p := by
    have heq : (x ^ 2 * y) ^ 2 = x ^ 4 * y ^ 2 := by ring
    rw [heq]
    simpa [x, y, modeBound] using
      mixed_mode_norm_le_boundary sigma s hssigma p 4 2 (by positivity)
  rw [hdeviation, norm_mul]
  have haRem : ‖(x ^ 2 * y) * remainder‖ <= ‖remainder‖ := by
    rw [norm_mul]
    simpa using mul_le_of_le_one_left (norm_nonneg remainder) haNorm
  have hfinalInside :
      ‖remainder - (x ^ 2 * y) * remainder +
          (x ^ 2 * y) * y ^ 2 - (x ^ 2 * y) ^ 2‖ <=
        2 * remainderBound p + modeBound 2 3 p + modeBound 4 2 p := by
    have h1 := norm_sub_le remainder ((x ^ 2 * y) * remainder)
    have h2 := norm_add_le
      (remainder - (x ^ 2 * y) * remainder) ((x ^ 2 * y) * y ^ 2)
    have h3 := norm_sub_le
      (remainder - (x ^ 2 * y) * remainder + (x ^ 2 * y) * y ^ 2)
      ((x ^ 2 * y) ^ 2)
    linarith
  exact mul_le_mul hyInv hfinalInside (norm_nonneg _) hCy
/- The public split boundary packages every fact the downstream regularity
module needs; no private declaration in this file is part of that dependency. -/
/-- Above the phi-fifth threshold, the third-normalized local deviations admit
a prime-summable uniform majorant. Their factors are differentiable and their
prime product converges locally uniformly on the corresponding open half-plane. -/
theorem golden_germ_third_normalized_factor_majorant (sigma : Real)
    (hsigma : 1 / Real.goldenRatio ^ 5 < sigma) :
    let Kp : Complex -> Nat.Primes -> Complex := fun s p =>
        let x := (p : Complex) ^
          (-s * ((Real.goldenRatio ^ 2 : Real) : Complex))
        let y := (p : Complex) ^
          (-s * ((Real.goldenRatio ^ 3 : Real) : Complex))
        (1 - y ^ 2)⁻¹ * (1 - x ^ 2 * y) * (1 - y) * (1 + x)⁻¹ *
          germLocalFactor s p
    let f : Nat.Primes -> Complex -> Complex := fun p s => Kp s p - 1
    let G3 : Complex -> Complex := fun s => ∏' p : Nat.Primes, Kp s p
    let U : Set Complex := {s : Complex | sigma < s.re}
    (∃ u : Nat.Primes -> Real, Summable u ∧
      ∀ p : Nat.Primes, ∀ s : Complex, sigma <= s.re -> ‖f p s‖ <= u p) ∧
    (∀ p : Nat.Primes, DifferentiableOn Complex (f p) U) ∧
    HasProdLocallyUniformlyOn (fun p s => 1 + f p s) G3 U := by
  dsimp only
  let U : Set Complex := {s : Complex | sigma < s.re}
  let f : Nat.Primes -> Complex -> Complex := fun p s =>
    let x := (p : Complex) ^
      (-s * ((Real.goldenRatio ^ 2 : Real) : Complex))
    let y := (p : Complex) ^
      (-s * ((Real.goldenRatio ^ 3 : Real) : Complex))
    (1 - y ^ 2)⁻¹ * (1 - x ^ 2 * y) *
      (1 - y) * (1 + x)⁻¹ * germLocalFactor s p - 1
  have hmajor := uniform_majorant sigma hsigma
  obtain ⟨u, hu, hbound⟩ := hmajor
  have hU : IsOpen U :=
    isOpen_lt continuous_const Complex.continuous_re
  have hfactor : ∀ p : Nat.Primes,
      DifferentiableOn Complex (f p) U := by
    intro p
    have hbase : (p : Complex) ≠ 0 := by
      exact_mod_cast p.prop.ne_zero
    have hx : Differentiable Complex (fun s : Complex =>
        (p : Complex) ^
          (-s * ((Real.goldenRatio ^ 2 : Real) : Complex))) :=
      (differentiable_id.neg.mul_const
        ((Real.goldenRatio ^ 2 : Real) : Complex)).const_cpow (.inl hbase)
    have hy : Differentiable Complex (fun s : Complex =>
        (p : Complex) ^
          (-s * ((Real.goldenRatio ^ 3 : Real) : Complex))) :=
      (differentiable_id.neg.mul_const
        ((Real.goldenRatio ^ 3 : Real) : Complex)).const_cpow (.inl hbase)
    have hone : DifferentiableOn Complex (fun _ : Complex => (1 : Complex)) U :=
      differentiableOn_const (c := (1 : Complex))
    have hySquareMinus : ∀ s ∈ U,
        1 - ((p : Complex) ^
          (-s * ((Real.goldenRatio ^ 3 : Real) : Complex))) ^ 2 ≠ 0 := by
      intro s hsU hzero
      have hdomain : 1 / Real.goldenRatio ^ 5 < s.re :=
        hsigma.trans hsU
      have hlt : ‖((p : Complex) ^
          (-s * ((Real.goldenRatio ^ 3 : Real) : Complex))) ^ 2‖ < 1 := by
        simpa using mixed_mode_norm_lt_one s hdomain p 0 2 (by positivity)
      rw [← sub_eq_zero.mp hzero, norm_one] at hlt
      exact lt_irrefl 1 hlt
    have hxPlus : ∀ s ∈ U,
        1 + (p : Complex) ^
          (-s * ((Real.goldenRatio ^ 2 : Real) : Complex)) ≠ 0 := by
      intro s hsU hzero
      have hdomain : 1 / Real.goldenRatio ^ 5 < s.re :=
        hsigma.trans hsU
      have hlt : ‖(p : Complex) ^
          (-s * ((Real.goldenRatio ^ 2 : Real) : Complex))‖ < 1 := by
        simpa using mixed_mode_norm_lt_one s hdomain p 1 0 (by positivity)
      have heq : (p : Complex) ^
          (-s * ((Real.goldenRatio ^ 2 : Real) : Complex)) = -1 := by
        linear_combination hzero
      rw [heq, norm_neg, norm_one] at hlt
      exact lt_irrefl 1 hlt
    have hlocal : DifferentiableOn Complex
        (fun s : Complex => germLocalFactor s p) U := by
      apply (germLocalFactor_analyticOnNhd_pos p p.prop).differentiableOn.mono
      intro s hsU
      change 0 < s.re
      exact lt_trans (by positivity) (hsigma.trans hsU)
    have hinvY : DifferentiableOn Complex (fun s : Complex =>
        (1 - ((p : Complex) ^
          (-s * ((Real.goldenRatio ^ 3 : Real) : Complex))) ^ 2)⁻¹) U :=
      (hone.sub (hy.pow 2).differentiableOn).inv hySquareMinus
    have hinvX : DifferentiableOn Complex (fun s : Complex =>
        (1 + (p : Complex) ^
          (-s * ((Real.goldenRatio ^ 2 : Real) : Complex)))⁻¹) U :=
      (hone.add hx.differentiableOn).inv hxPlus
    exact (((((hinvY.mul
      (hone.sub ((hx.pow 2).mul hy).differentiableOn)).mul
        (hone.sub hy.differentiableOn)).mul hinvX).mul hlocal).sub hone)
  have hcts : ∀ p : Nat.Primes, ContinuousOn (f p) U := fun p =>
    (hfactor p).continuousOn
  have hprod := hu.hasProdLocallyUniformlyOn_one_add hU
    (Filter.Eventually.of_forall fun p s hsU => hbound p s hsU.le) hcts
  exact ⟨⟨u, hu, hbound⟩, hfactor, by simpa [f, U] using hprod⟩
#print axioms golden_germ_third_normalized_factor_majorant
end
end D5.S3.Analytic.Regularity.GoldenGermThirdNormalizedFactorMajorant
