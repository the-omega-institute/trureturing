/- GID: D5/S3/Analytic/Polynomial/DencilIntegerBernstein
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Analytic/Polynomial/DencilRightCertificate.endpoint_minimum_right; instance=D5/S3/Analytic/Polynomial/DencilRightCertificate.chebyshevPartial_ge_right_finite
   digest: Exact scaling and midpoint subdivision for integer Bernstein certificates. -/
import D5.S3.Analytic.SeriesInequalities.LorentzLowDegreeCoefficientRemainder

/-! Exact integer scaling and midpoint subdivision for the Bernstein rows. -/

noncomputable section

open Finset Polynomial
open scoped BigOperators

namespace D5.S3.Analytic.Polynomial.DencilEndpointMinimum

open D5.S3.Analytic.SeriesInequalities.LorentzLowDegreeCoefficientRemainder
  (bernsteinCoefficient bernstein_reconstruction)

/-- A common multiple of the binomial denominators gives exact integer
Bernstein coefficients for a polynomial given in the power basis. -/
def integerBernstein (d scale i : ℕ) (p : ℤ[X]) : ℤ :=
  ∑ k ∈ range (d + 1), p.coeff k * (i.choose k : ℤ) * ((scale / d.choose k : ℕ) : ℤ)

private theorem integerBernstein_cast (d scale i : ℕ) (p : ℤ[X])
    (hscale : ∀ k ≤ d, d.choose k ∣ scale) :
    (integerBernstein d scale i p : ℝ) =
      scale * (bernsteinCoefficient d i (p.map (Int.castRingHom ℂ))).re := by
  rw [integerBernstein, bernsteinCoefficient, Int.cast_sum, Complex.re_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ d := by simpa using hk
  have hd : (d.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk').ne'
  have hdiv : ((scale / d.choose k : ℕ) : ℝ) * (d.choose k : ℝ) = scale := by
    exact_mod_cast Nat.div_mul_cancel (hscale k hk')
  have he :
      ( (p.map (Int.castRingHom ℂ)).coeff k * (i.choose k : ℂ) /
        (d.choose k : ℂ)).re = (p.coeff k : ℝ) * (i.choose k : ℝ) / (d.choose k : ℝ) := by
    rw [coeff_map]
    change (((p.coeff k : ℂ) * _ / _).re) = _
    rw [← Complex.ofReal_intCast, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
      ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_re]
  rw [he]
  simp only [Int.cast_mul, Int.cast_natCast]
  rw [show ((scale / d.choose k : ℕ) : ℝ) = (scale : ℝ) / (d.choose k : ℝ) from
    (eq_div_iff hd).mpr hdiv]
  ring

private def blend (u v : ℝ) (c : ℕ → ℝ) (i : ℕ) : ℝ :=
  u * c i + v * c (i + 1)

private def bernsteinEval (u v : ℝ) : ℕ → (ℕ → ℝ) → ℝ
  | 0, c => c 0
  | d + 1, c => bernsteinEval u v d (blend u v c)

private theorem bernsteinEval_eq_sum (u v : ℝ) (d : ℕ) (c : ℕ → ℝ) :
    bernsteinEval u v d c =
      ∑ i ∈ range (d + 1), c i * (d.choose i : ℝ) * u^(d-i) * v^i := by
  induction d generalizing c with
  | zero => simp [bernsteinEval]
  | succ d ih =>
    rw [bernsteinEval, ih]
    simp only [blend, add_mul]
    rw [sum_add_distrib]
    rw [Finset.sum_range_succ' (f := fun i ↦
      c i * ((d + 1).choose i : ℝ) * u^(d + 1 - i) * v^i) (d + 1)]
    simp only [Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.sub_zero, pow_zero]
    simp_rw [Nat.choose_succ_succ', Nat.cast_add, mul_add, add_mul]
    rw [sum_add_distrib]
    rw [Finset.sum_range_succ' (f := fun i ↦
      u * c i * (d.choose i : ℝ) * u^(d-i) * v^i) d]
    rw [Finset.sum_range_succ (f := fun i ↦
      c (i + 1) * (d.choose (i + 1) : ℝ) * u^(d+1-(i+1)) * v^(i+1)) d]
    simp only [Nat.choose_succ_self, Nat.cast_zero, mul_zero, Nat.choose_zero_right,
      Nat.cast_one, mul_one, Nat.sub_zero, pow_zero, Nat.add_sub_add_right]
    have h₁ :
      (∑ i ∈ range d, u * c (i + 1) * (d.choose (i + 1) : ℝ) * u^(d-(i+1)) * v^(i+1)) =
      ∑ i ∈ range d, c (i + 1) * (d.choose (i + 1) : ℝ) * u^(d-i) * v^(i+1) := by
      apply sum_congr rfl
      intro i hi
      have hh := mem_range.mp hi
      rw [show d - i = d - (i + 1) + 1 by omega, pow_succ]
      ring
    have h₂ :
      (∑ i ∈ range (d + 1), v * c (i + 1) * (d.choose i : ℝ) * u^(d-i) * v^i) =
      ∑ i ∈ range (d + 1), c (i + 1) * (d.choose i : ℝ) * u^(d-i) * v^(i+1) := by
      apply sum_congr rfl
      intro i _
      rw [pow_succ v]
      ring
    rw [h₁, h₂, pow_succ u]
    ring

/-- Repeated addition of adjacent coefficients, before the powers of two
needed for the common scale of the two midpoint rows. -/
def adjacentSumIterate {R : Type*} [Add R] (c : ℕ → R) : ℕ → ℕ → R
  | 0, i => c i
  | d + 1, i => adjacentSumIterate c d i + adjacentSumIterate c d (i + 1)

private theorem adjacentSumIterate_blend (u v : ℝ) (d i : ℕ) (c : ℕ → ℝ) :
    adjacentSumIterate (blend u v c) d i =
      u * adjacentSumIterate c d i + v * adjacentSumIterate c d (i+1) := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih => simp only [adjacentSumIterate, ih]; ring

private theorem bernsteinEval_left (u v : ℝ) (d : ℕ) (c : ℕ → ℝ) :
    bernsteinEval (u+v) v d c =
      bernsteinEval u v d (fun i ↦ adjacentSumIterate c i 0) := by
  induction d generalizing c with
  | zero => rfl
  | succ d ih =>
    rw [bernsteinEval, bernsteinEval, ih]
    congr 1
    funext i
    rw [adjacentSumIterate_blend]
    simp only [blend, adjacentSumIterate]
    ring

private theorem bernsteinEval_right (u v : ℝ) (d : ℕ) (c : ℕ → ℝ) :
    bernsteinEval u (u+v) d c =
      bernsteinEval u v d (fun i ↦ adjacentSumIterate c (d-i) i) := by
  induction d generalizing c with
  | zero => rfl
  | succ d ih =>
    rw [bernsteinEval, bernsteinEval, ih]
    rw [bernsteinEval_eq_sum, bernsteinEval_eq_sum]
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    rw [adjacentSumIterate_blend]
    simp only [blend]
    rw [show d + 1 - i = (d-i)+1 by omega, show d + 1 - (i+1) = d-i by omega]
    simp only [adjacentSumIterate]
    ring

private theorem adjacentSumIterate_cast (c : ℕ → ℤ) (d i : ℕ) :
    ((adjacentSumIterate c d i : ℤ) : ℝ) = adjacentSumIterate (fun j ↦ (c j : ℝ)) d i := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih => simp only [adjacentSumIterate, Int.cast_add, ih]

private theorem bernsteinEval_one_one (d : ℕ) (c : ℕ → ℝ) :
    bernsteinEval 1 1 d c = adjacentSumIterate c d 0 := by
  induction d generalizing c with
  | zero => rfl
  | succ d ih =>
    rw [bernsteinEval, ih, adjacentSumIterate_blend, adjacentSumIterate]
    simp

/-- The left edge of the adjacent-sum triangle gives the binomial transform. -/
theorem adjacentSumIterate_zero_eq_sum (c : ℕ → ℤ) (d : ℕ) :
    adjacentSumIterate c d 0 = ∑ k ∈ range (d + 1), c k * (d.choose k : ℤ) := by
  apply Int.cast_injective (α := ℝ)
  rw [adjacentSumIterate_cast, ← bernsteinEval_one_one, bernsteinEval_eq_sum, Int.cast_sum]
  simp only [one_pow, mul_one, Int.cast_mul, Int.cast_natCast]

/-- Bernstein coefficients on the midpoint children, with a common integer
scale of two to the degree. The right row starts at the shared midpoint. -/
def midpointRow (d : ℕ) (right : Bool) (c : ℕ → ℤ) (i : ℕ) : ℤ :=
  if right then 2^i * adjacentSumIterate c (d-i) i
  else 2^(d-i) * adjacentSumIterate c i 0

/-- The exact midpoint rule for Bernstein rows. -/
private theorem midpointRow_eval (d : ℕ) (right : Bool) (c : ℕ → ℤ) (y : ℝ) :
    bernsteinEval (1-y) y d (fun i ↦ (midpointRow d right c i : ℝ)) =
      2^d * bernsteinEval
        (1 - ((y + if right then 1 else 0) / 2)) ((y + if right then 1 else 0) / 2)
        d (fun i ↦ (c i : ℝ)) := by
  cases right
  · simp only [midpointRow, Bool.false_eq_true, ite_false, add_zero]
    have h := bernsteinEval_left (1-y) (y/2) d (fun i ↦ (c i : ℝ))
    rw [show 1 - y + y / 2 = 1 - y/2 by ring] at h
    rw [h]
    rw [bernsteinEval_eq_sum, bernsteinEval_eq_sum, mul_sum]
    apply sum_congr rfl
    intro i hi
    have hi' : i ≤ d := by simpa using hi
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, adjacentSumIterate_cast, div_pow]
    rw [show (2 : ℝ)^d = 2^(d-i) * 2^i by rw [← pow_add, Nat.sub_add_cancel hi']]
    field_simp
  · simp only [midpointRow, ite_true]
    have h := bernsteinEval_right ((1-y)/2) y d (fun i ↦ (c i : ℝ))
    rw [show (1-y)/2 + y = (y+1)/2 by ring] at h
    rw [show 1 - (y+1)/2 = (1-y)/2 by ring, h]
    rw [bernsteinEval_eq_sum, bernsteinEval_eq_sum, mul_sum]
    apply sum_congr rfl
    intro i hi
    have hi' : i ≤ d := by simpa using hi
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, adjacentSumIterate_cast, div_pow]
    rw [show (2 : ℝ)^d = 2^(d-i) * 2^i by rw [← pow_add, Nat.sub_add_cancel hi']]
    field_simp

/-- A finite tree of exact integer Bernstein rows with nonnegative leaves. -/
inductive IntegerBernsteinCertificate (d : ℕ) : (ℕ → ℤ) → Prop
  | row {c} (h : ∀ i ≤ d, 0 ≤ c i) : IntegerBernsteinCertificate d c
  | bisect {c}
      (left : IntegerBernsteinCertificate d (midpointRow d false c))
      (right : IntegerBernsteinCertificate d (midpointRow d true c)) :
      IntegerBernsteinCertificate d c

private theorem adjacentSumIterate_congr {c c' : ℕ → ℤ} {d : ℕ}
    (h : ∀ i ≤ d, c i = c' i) (n i : ℕ) (hi : i + n ≤ d) :
    adjacentSumIterate c n i = adjacentSumIterate c' n i := by
  induction n generalizing i with
  | zero => exact h i (by omega)
  | succ n ih =>
    simp only [adjacentSumIterate]
    rw [ih i (by omega), ih (i+1) (by omega)]

/-- A certificate depends only on the coefficients through the degree of the row. -/
theorem IntegerBernsteinCertificate.congr {d : ℕ} {c c' : ℕ → ℤ}
    (cert : IntegerBernsteinCertificate d c) (h : ∀ i ≤ d, c i = c' i) :
    IntegerBernsteinCertificate d c' := by
  induction cert generalizing c' with
  | row hr => exact .row fun i hi => h i hi ▸ hr i hi
  | bisect _ _ ihl ihr =>
    apply IntegerBernsteinCertificate.bisect
    · apply ihl
      intro i hi
      simp only [midpointRow, Bool.false_eq_true, ite_false]
      rw [adjacentSumIterate_congr h i 0 (by omega)]
    · apply ihr
      intro i hi
      simp only [midpointRow, ite_true]
      rw [adjacentSumIterate_congr h (d-i) i (by omega)]

private theorem IntegerBernsteinCertificate.eval_nonneg {d : ℕ} {c : ℕ → ℤ}
    (certificate : IntegerBernsteinCertificate d c) {y : ℝ} (hy : y ∈ Set.Icc 0 1) :
    0 ≤ bernsteinEval (1-y) y d (fun i ↦ (c i : ℝ)) := by
  induction certificate generalizing y with
  | @row c h =>
    rw [bernsteinEval_eq_sum]
    apply sum_nonneg
    intro i hi
    have hi' : i ≤ d := by simpa using hi
    have hc : 0 ≤ (c i : ℝ) := by exact_mod_cast h i hi'
    have hy₀ := hy.1
    have hy₁ : 0 ≤ 1-y := sub_nonneg.mpr hy.2
    positivity
  | @bisect c _ _ ihl ihr =>
    have hpow : 0 < (2 : ℝ)^d := by positivity
    by_cases hleft : y ≤ 1/2
    · have h := ihl (y := 2*y) ⟨by linarith [hy.1], by linarith⟩
      rw [midpointRow_eval d false] at h
      simp only [Bool.false_eq_true, ite_false, add_zero] at h
      rw [show 2*y/2 = y by ring] at h
      exact (mul_nonneg_iff_of_pos_left hpow).mp h
    · have h := ihr (y := 2*y-1) ⟨by linarith, by linarith [hy.2]⟩
      rw [midpointRow_eval d true] at h
      simp only [ite_true] at h
      rw [show (2*y-1+1)/2 = y by ring] at h
      exact (mul_nonneg_iff_of_pos_left hpow).mp h

private theorem bernsteinEval_integerBernstein {d scale : ℕ} {p : ℤ[X]}
    (hdeg : p.natDegree ≤ d) (hdiv : ∀ i ≤ d, d.choose i ∣ scale) (y : ℝ) :
    bernsteinEval (1-y) y d (fun i ↦ (integerBernstein d scale i p : ℝ)) =
      scale * p.eval₂ (Int.castRingHom ℝ) y := by
  have h := congrArg (fun q : ℂ[X] ↦ (q.eval (y : ℂ)).re)
    (bernstein_reconstruction (p.map (Int.castRingHom ℂ)) d (natDegree_map_le.trans hdeg))
  have he : ((p.map (Int.castRingHom ℂ)).eval (y : ℂ)).re = p.eval₂ (Int.castRingHom ℝ) y := by
    rw [← eval₂_eq_eval_map]
    have hm : (Int.castRingHom ℂ) = Complex.ofRealHom.comp (Int.castRingHom ℝ) := by
      ext z
      exact (Complex.ofReal_intCast z).symm
    rw [hm]
    change (p.eval₂ (Complex.ofRealHom.comp (Int.castRingHom ℝ)) (Complex.ofRealHom y)).re = _
    rw [← Polynomial.hom_eval₂ p (Int.castRingHom ℝ) Complex.ofRealHom y]
    rfl
  rw [he] at h
  rw [bernsteinEval_eq_sum, ← h]
  simp only [eval_finsetSum, Complex.re_sum, eval_mul, eval_C, mul_sum]
  apply sum_congr rfl
  intro i _
  have hw : (bernsteinPolynomial ℂ d i).eval (y : ℂ) =
      ((d.choose i : ℝ) * y^i * (1-y)^(d-i) : ℝ) := by simp [bernsteinPolynomial]
  rw [integerBernstein_cast d scale i p hdiv, hw, Complex.mul_re, Complex.ofReal_im,
    Complex.ofReal_re, mul_zero, sub_zero]
  ring

/-- A valid integer certificate implies nonnegativity of its power polynomial. -/
theorem IntegerBernsteinCertificate.polynomial_nonneg {d scale : ℕ} {p : ℤ[X]}
    (hdeg : p.natDegree ≤ d) (hscale : 0 < scale)
    (hdiv : ∀ i ≤ d, d.choose i ∣ scale)
    (cert : IntegerBernsteinCertificate d (fun i ↦ integerBernstein d scale i p))
    {y : ℝ} (hy : y ∈ Set.Icc 0 1) :
    0 ≤ p.eval₂ (Int.castRingHom ℝ) y := by
  have h := cert.eval_nonneg hy
  rw [bernsteinEval_integerBernstein hdeg hdiv] at h
  exact (mul_nonneg_iff_of_pos_left (Nat.cast_pos.mpr hscale)).mp h

end D5.S3.Analytic.Polynomial.DencilEndpointMinimum
