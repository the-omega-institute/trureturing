/- GID: D5/S3/Zeros/NegativeIndexFibonacciStrictAmplitude
   generality: I
   mirror-B: D5/B/S3/Zeros/NegativeIndexFibonacciStrictAmplitude
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: For k ≥ 3, 1 ≤ r < k and q > k + r + 1, Mane's root amplitude is < q / r. -/

/- Source: S. R. Mane, Identically vanishing k-generalized Fibonacci polynomials,
     arXiv:2507.11596v5, §8.5, Conjecture 8.8, equation (8.13).
     https://arxiv.org/html/2507.11596v5#S8.Thmtheorem8
   Preregistration: https://github.com/the-omega-institute/trureturing/issues/43498
   conjecture_8_8:
   proof_shape: content
   escape_witness: reciprocalSum_ne_zero_of_norm_le uses finite divided differences
     and the bound 77 / 95 to exclude zeros on the closed reciprocal disk.
     root_norm_pow_lt transfers this exclusion to the strict root-amplitude bound.
   admission_basis: open-problem-resolution (#43498)

   Definitions (proof_shape: not-applicable) and their consumers:
   W: g, H, W_sub_one, norm_W_le_one, reciprocalTerm_rescale.
   g: g_eq_one_add_mul_H, norm_g_le_one, reciprocalTerm_rescale,
     reciprocalSum_rescale, reciprocalSum_ne_zero_of_norm_le.
   H: g_eq_one_add_mul_H, norm_H_le, reciprocalSum_ne_zero_of_norm_le.
   majorant: norm_H_le, reciprocalSum_ne_zero_of_norm_le.
   G: affineSum_eq, re_G_pos.
   affineSum: affineSum_eq, affineSum_ne_zero, reciprocalSum_rescale,
     reciprocalSum_ne_zero_of_norm_le.

   Private proofs and their consumers:
   denominator_norm_ge: denominator_ne_zero, norm_W_le_one, norm_H_le.
   denominator_ne_zero: W_sub_one.
   W_sub_one: g_eq_one_add_mul_H.
   norm_W_le_one: norm_g_le_one, norm_H_le.
   g_eq_one_add_mul_H, norm_g_le_one, norm_H_le: reciprocalSum_ne_zero_of_norm_le.
   norm_pow_le_one: norm_geometricSum_le, norm_g_le_one, norm_H_le.
   norm_geometricSum_le: norm_H_le.
   affineSum_eq, re_G_pos, sub_one_mul_sub_ne_zero: affineSum_ne_zero.
   affineSum_ne_zero, reciprocalSum_rescale: reciprocalSum_ne_zero_of_norm_le.
   reciprocalTerm_rescale: reciprocalSum_rescale.
   reciprocalSum_ne_zero_of_norm_le: root_norm_pow_lt.
   root_norm_pow_lt: conjecture_8_8.
-/

import D5.S3.Zeros.NegativeIndexFibonacciAmplitudeBound
import D5.S3.Zeros.NegativeIndexFibonacciReciprocal
import D5.S3.Zeros.NegativeIndexFibonacciStrictCoefficients
import D5.S3.Zeros.NegativeIndexTribonacciAttainmentRefutation
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Mane's strict root-amplitude bound

For `n < 0`, equation (1.4) takes the quotient and remainder of `|n| + 1` by `k`,
so `1 - n = q * k + r`. Under the hypotheses of Conjecture 8.8, the reciprocal
sum is zero-free on the closed disk of radius `r / q`. This bounds the amplitudes
of roots in the reciprocal equation. A root with `x ^ k = -1` has amplitude one.
-/

set_option autoImplicit false

namespace D5.S3.Zeros.NegativeIndexFibonacciStrictAmplitude

open scoped BigOperators
open D5.S3.Zeros.NegativeIndexFibonacciAmplitudeBound (amplitude)
open D5.S3.Zeros.NegativeIndexFibonacciReciprocal
  (activeIndices eval_map_eq_zero_iff_reciprocalSum_eq_zero reciprocalSum
    reciprocalSum_eq_affine_add_tail reciprocalTerm)
open D5.S3.Zeros.NegativeIndexFibonacciStrictCoefficients (A B b m L sum_L_le A_add_B_mul_m_le)
open D5.S3.Zeros.NegativeIndexTribonacciAttainmentRefutation (a F)

/-! ## Divided differences on the unit disk -/

private noncomputable def W (R : ℝ) (u : ℂ) : ℂ :=
  (1 - (R : ℂ)) / (1 - (R : ℂ) * u)

private noncomputable def g (R : ℝ) (p m : ℕ) (u : ℂ) : ℂ :=
  u ^ p * W R u ^ m

/-- The finite divided difference with its value at `u = 1` included. -/
private noncomputable def H (R : ℝ) (p m : ℕ) (u : ℂ) : ℂ :=
  (∑ j ∈ Finset.range p, u ^ j) +
    u ^ p * (((R : ℂ) / (1 - (R : ℂ) * u)) * ∑ j ∈ Finset.range m, W R u ^ j)

private noncomputable def majorant (R : ℝ) (p m : ℕ) : ℝ :=
  (p : ℝ) + (m : ℝ) * (R / (1 - R))

private theorem denominator_norm_ge {R : ℝ} {u : ℂ} (hR : 0 ≤ R) (hu : ‖u‖ ≤ 1) :
    1 - R ≤ ‖(1 : ℂ) - (R : ℂ) * u‖ := by
  have hRu : ‖(R : ℂ) * u‖ ≤ R := by
    rw [Complex.norm_mul, Complex.norm_of_nonneg hR]
    exact mul_le_of_le_one_right hR hu
  calc
    1 - R ≤ ‖(1 : ℂ)‖ - ‖(R : ℂ) * u‖ := by
      rw [norm_one]
      exact sub_le_sub_left hRu 1
    _ ≤ _ := norm_sub_norm_le _ _

private theorem denominator_ne_zero {R : ℝ} {u : ℂ} (hR : 0 ≤ R) (hR1 : R < 1)
    (hu : ‖u‖ ≤ 1) : (1 : ℂ) - (R : ℂ) * u ≠ 0 :=
  norm_pos_iff.mp ((sub_pos.mpr hR1).trans_le (denominator_norm_ge hR hu))

private theorem W_sub_one {R : ℝ} {u : ℂ} (hR : 0 < R) (hR1 : R < 1) (hu : ‖u‖ ≤ 1) :
    W R u - 1 = (u - 1) * ((R : ℂ) / (1 - (R : ℂ) * u)) := by
  have hD := denominator_ne_zero hR.le hR1 hu
  have hnum : (1 - (R : ℂ)) - (1 - (R : ℂ) * u) = (u - 1) * (R : ℂ) := by ring
  calc
    W R u - 1 = ((1 - (R : ℂ)) - (1 - (R : ℂ) * u)) / (1 - (R : ℂ) * u) := by
      rw [W, div_sub_one hD]
    _ = _ := by rw [hnum, mul_div_assoc]

private theorem norm_W_le_one {R : ℝ} {u : ℂ} (hR : 0 < R) (hR1 : R < 1)
    (hu : ‖u‖ ≤ 1) : ‖W R u‖ ≤ 1 := by
  have hgap : 0 < 1 - R := sub_pos.mpr hR1
  have hD := denominator_norm_ge hR.le hu
  have hnum : ‖(1 : ℂ) - (R : ℂ)‖ = 1 - R := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_of_nonneg hgap.le]
  rw [W, Complex.norm_div, hnum]
  exact (div_le_one (hgap.trans_le hD)).mpr hD

private theorem g_eq_one_add_mul_H (p m : ℕ) {R : ℝ} {u : ℂ} (hR : 0 < R) (hR1 : R < 1)
    (hu : ‖u‖ ≤ 1) : g R p m u = 1 + (u - 1) * H R p m u := by
  have hWpow : W R u ^ m - 1 =
      (u - 1) * (((R : ℂ) / (1 - (R : ℂ) * u)) * ∑ j ∈ Finset.range m, W R u ^ j) := by
    calc
      W R u ^ m - 1 = (W R u - 1) * ∑ j ∈ Finset.range m, W R u ^ j :=
        (mul_geom_sum (W R u) m).symm
      _ = _ := by rw [W_sub_one hR hR1 hu, mul_assoc]
  calc
    g R p m u = 1 + ((u ^ p - 1) + u ^ p * (W R u ^ m - 1)) := by unfold g; ring
    _ = _ := by
      rw [← mul_geom_sum u p, hWpow, H]
      ring

private theorem norm_pow_le_one {u : ℂ} (hu : ‖u‖ ≤ 1) (n : ℕ) : ‖u ^ n‖ ≤ 1 := by
  rw [Complex.norm_pow]
  exact pow_le_one₀ (norm_nonneg u) hu

private theorem norm_geometricSum_le {u : ℂ} (hu : ‖u‖ ≤ 1) (n : ℕ) :
    ‖∑ j ∈ Finset.range n, u ^ j‖ ≤ (n : ℝ) := by
  calc
    _ ≤ ∑ j ∈ Finset.range n, ‖u ^ j‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range n, (1 : ℝ) :=
      Finset.sum_le_sum (fun j _ => norm_pow_le_one hu j)
    _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

private theorem norm_g_le_one (p m : ℕ) {R : ℝ} {u : ℂ} (hR : 0 < R) (hR1 : R < 1)
    (hu : ‖u‖ ≤ 1) : ‖g R p m u‖ ≤ 1 := by
  rw [g, Complex.norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (norm_pow_le_one (norm_W_le_one hR hR1 hu) m)).trans
    (norm_pow_le_one hu p)

private theorem norm_H_le (p m : ℕ) {R : ℝ} {u : ℂ} (hR : 0 < R) (hR1 : R < 1)
    (hu : ‖u‖ ≤ 1) : ‖H R p m u‖ ≤ majorant R p m := by
  let slope : ℂ := (R : ℂ) / (1 - (R : ℂ) * u)
  let sumW : ℂ := ∑ j ∈ Finset.range m, W R u ^ j
  have hgap : 0 < 1 - R := sub_pos.mpr hR1
  have hslope : ‖slope‖ ≤ R / (1 - R) := by
    dsimp only [slope]
    rw [Complex.norm_div, Complex.norm_of_nonneg hR.le]
    exact div_le_div_of_nonneg_left hR.le hgap (denominator_norm_ge hR.le hu)
  have hsumW : ‖sumW‖ ≤ (m : ℝ) := norm_geometricSum_le (norm_W_le_one hR hR1 hu) m
  have htail : ‖u ^ p * (slope * sumW)‖ ≤ (m : ℝ) * (R / (1 - R)) := by
    calc
      _ = ‖u ^ p‖ * (‖slope‖ * ‖sumW‖) := by simp only [Complex.norm_mul]
      _ ≤ ‖slope‖ * ‖sumW‖ :=
        mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_pow_le_one hu p)
      _ ≤ (R / (1 - R)) * (m : ℝ) :=
        mul_le_mul hslope hsumW (norm_nonneg _) (div_nonneg hR.le hgap.le)
      _ = _ := mul_comm _ _
  change ‖(∑ j ∈ Finset.range p, u ^ j) + u ^ p * (slope * sumW)‖ ≤
    (p : ℝ) + (m : ℝ) * (R / (1 - R))
  exact (norm_add_le _ _).trans (add_le_add (norm_geometricSum_le hu p) htail)

/-! ## Finite affine sums -/

section FiniteSum

variable {ι : Type*}

/-- The right-half-plane factor formed from the values and their divided differences. -/
private noncomputable def G (s : Finset ι) (A B : ι → ℝ) (f d : ι → ℂ) : ℂ :=
  1 + (∑ i ∈ s, (A i : ℂ) * f i) - ∑ i ∈ s, (B i : ℂ) * d i

/-- The rescaled affine term plus the weighted tail. -/
private noncomputable def affineSum (s : Finset ι) (A B : ι → ℝ) (f : ι → ℂ) (u : ℂ) : ℂ :=
  u - 1 + ∑ i ∈ s, ((A i : ℂ) * (u - 1) - (B i : ℂ)) * f i

private theorem affineSum_eq {s : Finset ι} {A B : ι → ℝ} {f d : ι → ℂ} {u : ℂ}
    (hf : ∀ i ∈ s, f i = 1 + (u - 1) * d i) :
    affineSum s A B f u = (u - 1) * G s A B f d - ((∑ i ∈ s, B i : ℝ) : ℂ) := by
  have hterm (i : ι) (hi : i ∈ s) :
      ((A i : ℂ) * (u - 1) - (B i : ℂ)) * f i =
        (u - 1) * ((A i : ℂ) * f i - (B i : ℂ) * d i) - (B i : ℂ) := by
    calc
      _ = (u - 1) * ((A i : ℂ) * f i) - (B i : ℂ) * f i := by ring
      _ = (u - 1) * ((A i : ℂ) * f i) - (B i : ℂ) * (1 + (u - 1) * d i) := by
        rw [← hf i hi]
      _ = _ := by ring
  unfold affineSum G
  rw [Finset.sum_congr rfl hterm, Complex.ofReal_sum, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_sub_distrib]
  ring

private theorem re_G_pos {s : Finset ι} {A B M : ι → ℝ} {f d : ι → ℂ}
    (hA : ∀ i ∈ s, 0 ≤ A i) (hB : ∀ i ∈ s, 0 ≤ B i)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ 1) (hd : ∀ i ∈ s, ‖d i‖ ≤ M i)
    (hsmall : (∑ i ∈ s, (A i + B i * M i)) < 1) : 0 < (G s A B f d).re := by
  let correction : ℂ := ∑ i ∈ s, ((A i : ℂ) * f i - (B i : ℂ) * d i)
  have hterm (i : ι) (hi : i ∈ s) :
      ‖(A i : ℂ) * f i - (B i : ℂ) * d i‖ ≤ A i + B i * M i := by
    have hAf : A i * ‖f i‖ ≤ A i := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hf i hi) (hA i hi)
    calc
      _ ≤ ‖(A i : ℂ) * f i‖ + ‖(B i : ℂ) * d i‖ := norm_sub_le _ _
      _ = A i * ‖f i‖ + B i * ‖d i‖ := by
        simp only [Complex.norm_mul, Complex.norm_of_nonneg (hA i hi),
          Complex.norm_of_nonneg (hB i hi)]
      _ ≤ _ := add_le_add hAf (mul_le_mul_of_nonneg_left (hd i hi) (hB i hi))
  have hnorm : ‖correction‖ < 1 := by
    calc
      ‖correction‖ ≤ ∑ i ∈ s, ‖(A i : ℂ) * f i - (B i : ℂ) * d i‖ := norm_sum_le s _
      _ ≤ ∑ i ∈ s, (A i + B i * M i) := Finset.sum_le_sum hterm
      _ < 1 := hsmall
  have hre := Complex.re_le_norm (-correction)
  rw [Complex.neg_re, norm_neg] at hre
  have hG : G s A B f d = 1 + correction := by
    dsimp only [G, correction]
    rw [Finset.sum_sub_distrib]
    ring
  rw [hG, Complex.add_re, Complex.one_re]
  linarith only [hre, hnorm]

/-- Subtracting a positive real constant from `(u - 1) * w` excludes zero when
`u.re ≤ 1` and `w.re > 0`. -/
private theorem sub_one_mul_sub_ne_zero {u w : ℂ} {b : ℝ} (hu : u.re ≤ 1) (hw : 0 < w.re)
    (hb : 0 < b) : (u - 1) * w - (b : ℂ) ≠ 0 := by
  intro hzero
  have hw₀ : w ≠ 0 := by
    intro heq
    rw [heq, Complex.zero_re] at hw
    exact (lt_irrefl 0) hw
  have hdiv : u - 1 = (b : ℂ) / w := (eq_div_iff hw₀).mpr (sub_eq_zero.mp hzero)
  have hpos : 0 < ((b : ℂ) / w).re := by
    rw [div_eq_mul_inv, Complex.re_ofReal_mul, Complex.inv_re]
    exact mul_pos hb (div_pos hw (Complex.normSq_pos.mpr hw₀))
  rw [← hdiv, Complex.sub_re, Complex.one_re] at hpos
  exact (sub_nonpos.mpr hu).not_gt hpos

private theorem affineSum_ne_zero {s : Finset ι} {A B M : ι → ℝ} {f d : ι → ℂ} {u : ℂ}
    (hu : ‖u‖ ≤ 1) (hA : ∀ i ∈ s, 0 ≤ A i) (hB : ∀ i ∈ s, 0 ≤ B i)
    (hf : ∀ i ∈ s, f i = 1 + (u - 1) * d i)
    (hnorm : ∀ i ∈ s, ‖f i‖ ≤ 1) (hd : ∀ i ∈ s, ‖d i‖ ≤ M i)
    (hsmall : (∑ i ∈ s, (A i + B i * M i)) < 1) (hb : 0 < ∑ i ∈ s, B i) :
    affineSum s A B f u ≠ 0 := by
  rw [affineSum_eq (A := A) (B := B) hf]
  exact sub_one_mul_sub_ne_zero ((Complex.re_le_norm u).trans hu)
    (re_G_pos hA hB hnorm hd hsmall) hb

end FiniteSum

/-! ## Rescaling the reciprocal sum -/

private theorem reciprocalTerm_rescale {k q r i : ℕ}
    (hR : 0 < (r : ℝ) / q) (hR₁ : (r : ℝ) / q < 1) (u : ℂ) :
    let R : ℝ := (r : ℝ) / q
    reciprocalTerm k q r i ((R : ℂ) * u) =
      (R : ℂ) * (((A k q r i : ℂ) * (u - 1) - (B k q r i : ℂ)) *
        g R (k * i) (k * i + i) u) := by
  intro R
  let p := k * i
  let d := p + i
  let C : ℂ := ((q - i).choose (r + p) : ℂ) / (q.choose r : ℂ)
  let j : ℂ := (r + p : ℕ) / (↑(q - i : ℕ) : ℂ)
  let gap : ℂ := 1 - (R : ℂ)
  let den : ℂ := 1 - (R : ℂ) * u
  have hR₀ : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hgap : gap ^ d ≠ 0 := by
    refine pow_ne_zero d ?_
    change (1 : ℂ) - (R : ℂ) ≠ 0
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_ne_zero]
    exact (sub_pos.mpr hR₁).ne'
  have hA : (A k q r i : ℂ) = C * (R : ℂ) ^ p / gap ^ d := by
    simp only [A, C, gap, R, p, d, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_natCast]
  have hb : (b k q r i : ℂ) = j / (R : ℂ) := by
    simp only [b, j, R, p, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast,
      div_div]
  have hlinear : (R : ℂ) * u - j = (R : ℂ) * (u - (b k q r i : ℂ)) := by
    rw [hb, mul_sub, mul_comm (R : ℂ) (j / (R : ℂ)), div_mul_cancel₀ _ hR₀]
  have hweight : (A k q r i : ℂ) * (u - 1) - (B k q r i : ℂ) =
      (A k q r i : ℂ) * (u - (b k q r i : ℂ)) := by
    simp only [B, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  have hrescale : (A k q r i : ℂ) * g R p d u =
      C * (((R : ℂ) * u) ^ p / den ^ d) := by
    rw [hA, g, W]
    change (C * (R : ℂ) ^ p / gap ^ d) * (u ^ p * (gap / den) ^ d) = _
    rw [div_pow, mul_pow]
    simp only [div_eq_mul_inv]
    calc
      _ = (C * ((R : ℂ) ^ p * u ^ p * (den ^ d)⁻¹)) *
          ((gap ^ d)⁻¹ * gap ^ d) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hgap, mul_one]
  calc
    reciprocalTerm k q r i ((R : ℂ) * u) =
        ((R : ℂ) * (u - (b k q r i : ℂ))) * (C * (((R : ℂ) * u) ^ p / den ^ d)) := by
      change C * (((R : ℂ) * u) ^ p * ((R : ℂ) * u - j) / den ^ d) = _
      rw [hlinear]
      simp only [div_eq_mul_inv]
      ring
    _ = _ := by
      rw [← hrescale, hweight]
      ring

private theorem reciprocalSum_rescale {k q r : ℕ}
    (hq : 0 < q) (hrq : r ≤ q)
    (hR : 0 < (r : ℝ) / q) (hR₁ : (r : ℝ) / q < 1) (u : ℂ) :
    let R : ℝ := (r : ℝ) / q
    reciprocalSum k q r ((R : ℂ) * u) =
      (R : ℂ) * affineSum ((activeIndices k q r).erase 0) (A k q r) (B k q r)
        (fun i => g R (k * i) (k * i + i) u) u := by
  intro R
  calc
    reciprocalSum k q r ((R : ℂ) * u) =
        (R : ℂ) * u - (R : ℂ) +
          ∑ i ∈ (activeIndices k q r).erase 0, reciprocalTerm k q r i ((R : ℂ) * u) := by
      simpa only [R, Complex.ofReal_div, Complex.ofReal_natCast] using
        (reciprocalSum_eq_affine_add_tail (k := k) hq hrq ((R : ℂ) * u))
    _ = _ := by
      unfold affineSum
      rw [mul_add, Finset.mul_sum, mul_sub, mul_one]
      apply congrArg (fun tail : ℂ => (R : ℂ) * u - (R : ℂ) + tail)
      exact Finset.sum_congr rfl (fun i _ => reciprocalTerm_rescale (k := k) (q := q) (r := r)
        (i := i) hR hR₁ u)

/-- The reciprocal sum has no zero on the closed disk of radius `r / q`. -/
private theorem reciprocalSum_ne_zero_of_norm_le {k q r : ℕ} (hk : 3 ≤ k) (hr : 1 ≤ r)
    (hrk : r < k) (hq : k + r + 1 < q) {z : ℂ} (hz : ‖z‖ ≤ (r : ℝ) / q) :
    reciprocalSum k q r z ≠ 0 := by
  let R : ℝ := (r : ℝ) / q
  let s := (activeIndices k q r).erase 0
  have hrq : r < q := by omega
  have hq₀ : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hr₀ : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hR : 0 < R := div_pos hr₀ hq₀
  have hR₁ : R < 1 := (div_lt_one hq₀).2 (by exact_mod_cast hrq)
  have hqR : (q : ℝ) * R = r := by
    change (q : ℝ) * ((r : ℝ) / q) = r
    rw [mul_comm, div_mul_cancel₀ _ hq₀.ne']
  have hgap : 1 - R = ((q - r : ℕ) : ℝ) / q := by
    change 1 - (r : ℝ) / q = _
    calc
      _ = (q : ℝ) / q - (r : ℝ) / q := by rw [div_self hq₀.ne']
      _ = _ := by rw [Nat.cast_sub hrq.le, sub_div]
  have hratio : R / (1 - R) = (r : ℝ) / ((q - r : ℕ) : ℝ) := by
    rw [hgap]
    exact div_div_div_cancel_right₀ hq₀.ne' _ _
  have hactive : ∀ i ∈ s, i < q ∧ 1 ≤ i ∧ r + k * i ≤ q - i := by
    intro i hi
    simp only [s, activeIndices, Finset.mem_erase, Finset.mem_filter,
      Finset.mem_range] at hi
    exact ⟨hi.2.1, Nat.one_le_iff_ne_zero.mpr hi.1, hi.2.2⟩
  have hA : ∀ i ∈ s, 0 < A k q r i := by
    intro i hi
    have hchoose : (0 : ℝ) < ((q - i).choose (r + k * i) : ℝ) := by
      exact_mod_cast Nat.choose_pos (hactive i hi).2.2
    have hchoose₀ : (0 : ℝ) < (q.choose r : ℝ) := by
      exact_mod_cast Nat.choose_pos hrq.le
    unfold A
    exact div_pos (mul_pos (div_pos hchoose hchoose₀) (pow_pos hR _))
      (pow_pos (sub_pos.mpr hR₁) _)
  have hB : ∀ i ∈ s, 0 < B k q r i := by
    intro i hi
    obtain ⟨hiq, hi₀, _⟩ := hactive i hi
    have hN : (0 : ℝ) < ((q - i : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_pos_of_lt hiq
    have hNq : ((q - i : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.sub_le q i
    have hj : (r : ℝ) < ((r + k * i : ℕ) : ℝ) := by
      have hp : 0 < k * i := Nat.mul_pos (by omega) (by omega)
      exact_mod_cast (show r < r + k * i by omega)
    have hb : 1 < b k q r i := by
      change 1 < ((r + k * i : ℕ) : ℝ) / (((q - i : ℕ) : ℝ) * R)
      apply (lt_div_iff₀ (mul_pos hN hR)).2
      rw [one_mul]
      calc
        _ ≤ (q : ℝ) * R := mul_le_mul_of_nonneg_right hNq hR.le
        _ = (r : ℝ) := hqR
        _ < _ := hj
    exact mul_pos (hA i hi) (sub_pos.mpr hb)
  have h₁ : 1 ∈ s := by
    simp only [s, Finset.mem_erase, activeIndices, Finset.mem_filter, Finset.mem_range,
      Nat.mul_one]
    exact ⟨by decide, by omega, by omega⟩
  have hsumB : 0 < ∑ i ∈ s, B k q r i :=
    Finset.sum_pos' (fun i hi => (hB i hi).le) ⟨1, h₁, hB 1 h₁⟩
  have hsmall : (∑ i ∈ s, (A k q r i + B k q r i * m k q r i)) < 1 := by
    calc
      _ ≤ ∑ i ∈ s, L k r i := by
        apply Finset.sum_le_sum
        intro i hi
        obtain ⟨hiq, hi₀, hbound⟩ := hactive i hi
        have hindex : r + (k + 1) * i ≤ q := by
          rw [Nat.add_mul, Nat.one_mul]
          omega
        exact A_add_B_mul_m_le hk hr hrk hi₀ hindex
      _ ≤ (77 / 95 : ℝ) :=
        sum_L_le hk hr hrk s (fun i hi => (hactive i hi).2.1)
      _ < 1 := by norm_num
  let u : ℂ := z / (R : ℂ)
  have hR₀ : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hRu : (R : ℂ) * u = z := by
    change (R : ℂ) * (z / (R : ℂ)) = z
    rw [mul_comm, div_mul_cancel₀ _ hR₀]
  have hu : ‖u‖ ≤ 1 := by
    change ‖z / (R : ℂ)‖ ≤ 1
    rw [norm_div, Complex.norm_of_nonneg hR.le]
    exact (div_le_one hR).2 hz
  have hne : affineSum s (A k q r) (B k q r)
      (fun i => g R (k * i) (k * i + i) u) u ≠ 0 := by
    apply affineSum_ne_zero
      (d := fun i => H R (k * i) (k * i + i) u) (M := m k q r) hu
    · exact fun i hi => (hA i hi).le
    · exact fun i hi => (hB i hi).le
    · exact fun i _ => g_eq_one_add_mul_H (k * i) (k * i + i) hR hR₁ hu
    · exact fun i _ => norm_g_le_one (k * i) (k * i + i) hR hR₁ hu
    · intro i _
      have hm : majorant R (k * i) (k * i + i) = m k q r i := by
        simp only [majorant, hratio, m]
      rw [← hm]
      exact norm_H_le (k * i) (k * i + i) hR hR₁ hu
    · exact hsmall
    · exact hsumB
  rw [← hRu, reciprocalSum_rescale (q := q) (r := r) (by omega) hrq.le hR hR₁]
  exact mul_ne_zero hR₀ hne

/-! ## The strict root-amplitude bound -/

private theorem root_norm_pow_lt {k q r : ℕ} (hk : 3 ≤ k) (hr : 1 ≤ r) (hrk : r < k)
    (hq : k + r + 1 < q) {x : ℂ} (hx : x ≠ 0)
    (hroot : ((F k (1 - (q : ℤ) * k - r)).map (Int.castRingHom ℂ)).eval x = 0) :
    ‖x‖ ^ k < (q : ℝ) / r := by
  have hrq : r < q := by omega
  have hr₀ : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hq₀ : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  by_cases ht : x ^ k = -1
  · rw [← norm_pow, ht, norm_neg, norm_one]
    exact (one_lt_div hr₀).2 (by exact_mod_cast hrq)
  have hindex : 1 - (1 - (q : ℤ) * k - r) = ((q * k + r : ℕ) : ℤ) := by
    simp only [Nat.cast_add, Nat.cast_mul]
    ring
  have hroot' : ((a k (q * k + r)).map (Int.castRingHom ℂ)).eval x = 0 := by
    simpa only [F, hindex, Int.toNat_natCast] using hroot
  have hzero :=
    (eval_map_eq_zero_iff_reciprocalSum_eq_zero (show 2 ≤ k by omega) hrk hrq hx ht).mp hroot'
  apply lt_of_not_ge
  intro hlarge
  have hz : ‖(-1 : ℂ) / x ^ k‖ ≤ (r : ℝ) / q := by
    rw [norm_div, norm_neg, norm_one, norm_pow]
    calc
      _ ≤ 1 / ((q : ℝ) / r) := one_div_le_one_div_of_le (div_pos hq₀ hr₀) hlarge
      _ = _ := by rw [one_div, inv_div]
  exact reciprocalSum_ne_zero_of_norm_le hk hr hrk hq hz hzero

/-- Mane v5, Conjecture 8.8, with amplitude zero for the zero polynomial and for
a nonzero polynomial with no nonzero complex roots. -/
theorem conjecture_8_8 {k q r : ℕ} (hk : 3 ≤ k) (hr : 1 ≤ r) (hrk : r < k)
    (hq : k + r + 1 < q) :
    amplitude k (F k (1 - (q : ℤ) * k - r)) < (q : ℝ) / r := by
  classical
  let p := F k (1 - (q : ℤ) * k - r)
  have hbound : 0 < (q : ℝ) / r :=
    div_pos (by exact_mod_cast (show 0 < q by omega))
      (by exact_mod_cast (show 0 < r by omega))
  change amplitude k p < _
  unfold amplitude
  split_ifs with hp
  · exact hbound
  let roots : Set ℂ := {x | x ≠ 0 ∧ (p.map (Int.castRingHom ℂ)).eval x = 0}
  let values : Set ℝ := (fun x : ℂ => ‖x‖ ^ k) '' roots
  change sSup values < _
  by_cases hvalues : values.Nonempty
  · have hcast : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
    have hmap : p.map (Int.castRingHom ℂ) ≠ 0 :=
      (Polynomial.map_ne_zero_iff hcast).2 hp
    have hroots : roots.Finite := by
      apply (Polynomial.finite_setOfPred_isRoot hmap).subset
      intro x hx
      change x ≠ 0 ∧ (p.map (Int.castRingHom ℂ)).eval x = 0 at hx
      exact hx.2
    have hfinite : values.Finite := hroots.image _
    obtain ⟨x, ⟨hx, he⟩, hvalue⟩ := hvalues.csSup_mem hfinite
    rw [← hvalue]
    exact root_norm_pow_lt hk hr hrk hq hx he
  · rw [Set.not_nonempty_iff_eq_empty.mp hvalues, Real.sSup_empty]
    exact hbound

end D5.S3.Zeros.NegativeIndexFibonacciStrictAmplitude
