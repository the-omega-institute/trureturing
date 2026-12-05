/- GID: D5/S3/Analytic/Polynomial/DencilNormalizedCorrelation
   generality: P
   mirror-B: D5/B/S3/Analytic/Polynomial/DencilNormalizedCorrelation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The normalized radial beta split and correlation for Dencil's polynomial. -/

module

public import D5.S3.Analytic.Polynomial.DencilCorrelation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dencil's normalized radial correlation

[Section 20.1](https://arxiv.org/html/2612.04540v1#S20.SS1) uses two beta laws
with different masses and a common factor (d = N/(N+t)).
Here the natural index `k` satisfies `N = k + 1` and `n = k + 2`.
-/

open Complex Finset MeasureTheory Polynomial
open scoped BigOperators ComplexConjugate

namespace D5.S3.Analytic.Polynomial.DencilEndpointMinimum

@[expose] public noncomputable section

/-- The coefficient (d=N/(N+t)) with (N=k+1). -/
def betaD (t : ℝ) (k : ℕ) : ℝ := ((k : ℝ) + 1) / ((k : ℝ) + 1 + t)

/-- The ratio of the right and left beta masses in (20.2). -/
def betaRho (t : ℝ) (k : ℕ) : ℝ :=
  realBetaIntegral ((k : ℝ) + 1) (1 + t) / realBetaIntegral ((k : ℝ) + 1 + t) (1 - t)

private theorem realBetaIntegral_eq_gamma {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    realBetaIntegral a b = Real.Gamma a * Real.Gamma b / Real.Gamma (a + b) := by
  have hCast : (realBetaIntegral a b : ℂ) = Complex.betaIntegral a b := by
    rw [realBetaIntegral, ← intervalIntegral.integral_ofReal, Complex.betaIntegral]
    apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
    intro v hv
    simp only [ofReal_mul, ofReal_cpow hv.1.le, ofReal_cpow (sub_nonneg.mpr hv.2.le),
      ofReal_sub, ofReal_one]
  apply Complex.ofReal_injective
  rw [hCast, Complex.betaIntegral_eq_Gamma_mul_div _ _ ha hb,
    ofReal_div, ofReal_mul, ← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal,
    ← Complex.Gamma_ofReal, ofReal_add]

private theorem realBetaIntegral_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < realBetaIntegral a b := by
  rw [realBetaIntegral_eq_gamma ha hb]
  exact div_pos (mul_pos (Real.Gamma_pos_of_pos ha) (Real.Gamma_pos_of_pos hb))
    (Real.Gamma_pos_of_pos (add_pos ha hb))

private theorem betaMass_symm (t : ℝ) (ht : 0 < t) (ht₁ : t < 1) (k : ℕ) :
    realBetaIntegral (1 - t) ((k : ℝ) + 1 + t) =
      realBetaIntegral ((k : ℝ) + 1 + t) (1 - t) := by
  have hN : 0 < (k : ℝ) + 1 + t := by positivity
  rw [realBetaIntegral_eq_gamma (sub_pos.mpr ht₁) hN,
    realBetaIntegral_eq_gamma hN (sub_pos.mpr ht₁), mul_comm, add_comm (1 - t)]

private theorem gamma_nat_shift (t : ℝ) (ht : 0 < t) (k : ℕ) :
    Real.Gamma ((k : ℝ) + 1 + t) =
      Real.Gamma ((k : ℝ) + 1) * Real.Gamma (1 + t) *
        ∏ j ∈ range k, (1 + t / ((j : ℝ) + 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [Nat.cast_succ, prod_range_succ]
    rw [show (k : ℝ) + 1 + 1 + t = ((k : ℝ) + 1 + t) + 1 by ring,
      Real.Gamma_add_one (by positivity : (k : ℝ) + 1 + t ≠ 0),
      Real.Gamma_add_one (by positivity : (k : ℝ) + 1 ≠ 0), ih]
    field_simp

/-- The positive ratio has the sine and finite product expression from the beta
normalization. The products end at (N-1) and (N), respectively. -/
theorem betaRho_eq_sine_div_prod (t : ℝ) (ht : 0 < t) (ht₁ : t < 1) (k : ℕ) :
    betaRho t k =
      (Real.sin (Real.pi * t) / (Real.pi * t)) /
        ((∏ j ∈ range k, (1 + t / ((j : ℝ) + 1))) *
          ∏ j ∈ range (k + 1), (1 + t / ((j : ℝ) + 1))) := by
  have hN : 0 < (k : ℝ) + 1 := by positivity
  have hNt : 0 < (k : ℝ) + 1 + t := by positivity
  have hN₁ : 0 < (k : ℝ) + 1 + 1 := by positivity
  have h₁t : 0 < 1 + t := by positivity
  have hδ : 0 < 1 - t := sub_pos.mpr ht₁
  have hΓt := Real.Gamma_pos_of_pos ht
  have hΓ₁t := Real.Gamma_pos_of_pos h₁t
  have hΓδ := Real.Gamma_pos_of_pos hδ
  have hΓN := Real.Gamma_pos_of_pos hN
  have hΓN₁ := Real.Gamma_pos_of_pos hN₁
  have hp (m : ℕ) : 0 < ∏ j ∈ range m, (1 + t / ((j : ℝ) + 1)) :=
    prod_pos fun _ _ => by positivity
  have hs : 0 < Real.sin (Real.pi * t) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht) (by nlinarith [Real.pi_pos])
  have hshift := gamma_nat_shift t ht (k + 1)
  rw [Nat.cast_succ] at hshift
  calc
    betaRho t k = 1 / ((Real.Gamma (1 + t) * Real.Gamma (1 - t)) *
        ((∏ j ∈ range k, (1 + t / ((j : ℝ) + 1))) *
          ∏ j ∈ range (k + 1), (1 + t / ((j : ℝ) + 1)))) := by
      unfold betaRho
      rw [realBetaIntegral_eq_gamma hN h₁t, realBetaIntegral_eq_gamma hNt hδ,
        show (k : ℝ) + 1 + (1 + t) = (k : ℝ) + 1 + 1 + t by ring,
        show (k : ℝ) + 1 + t + (1 - t) = (k : ℝ) + 1 + 1 by ring,
        hshift, gamma_nat_shift t ht k]
      field_simp
    _ = _ := by
      rw [show Real.Gamma (1 + t) * Real.Gamma (1 - t) =
        t * (Real.pi / Real.sin (Real.pi * t)) by
          rw [add_comm 1 t, Real.Gamma_add_one ht.ne', mul_assoc, Real.Gamma_mul_Gamma_one_sub]]
      field_simp

/-- On the open parameter interval both normalization constants are positive and
strictly less than one. The lower bound on (d) uses (n=k+2). -/
theorem beta_normalizer_bounds (t : ℝ) (ht : 0 < t) (ht₁ : t < 1) (k : ℕ) :
    ((k : ℝ) + 1) / ((k : ℝ) + 2) < betaD t k ∧ betaD t k < 1 ∧
      0 < betaRho t k ∧ betaRho t k < 1 := by
  have hN : 0 < (k : ℝ) + 1 := by positivity
  have hNt : 0 < (k : ℝ) + 1 + t := by positivity
  have hn : 0 < (k : ℝ) + 2 := by positivity
  have hπt := mul_pos Real.pi_pos ht
  rw [betaRho_eq_sine_div_prod t ht ht₁]
  have hp (m : ℕ) : 1 ≤ ∏ j ∈ range m, (1 + t / ((j : ℝ) + 1)) :=
    one_le_prod₀ fun _ _ => le_add_of_nonneg_right (by positivity)
  have hprod := one_le_mul_of_one_le_of_one_le (hp k) (hp (k + 1))
  have hprod₀ : 0 < (∏ j ∈ range k, (1 + t / ((j : ℝ) + 1))) *
      ∏ j ∈ range (k + 1), (1 + t / ((j : ℝ) + 1)) := lt_of_lt_of_le zero_lt_one hprod
  have hs := Real.sin_pos_of_pos_of_lt_pi hπt (by nlinarith [Real.pi_pos])
  refine ⟨?_, ?_, div_pos (div_pos hs hπt) hprod₀, ?_⟩
  · exact div_lt_div_of_pos_left hN hNt (by linarith)
  · exact (div_lt_one hNt).mpr (lt_add_of_pos_right _ ht)
  · exact (div_lt_one hprod₀).mpr (((div_lt_one hπt).mpr (Real.sin_lt hπt)).trans_le hprod)

/-- The smooth kernel (g) is (d/(1+r)) times the expectation under
(mathrm{Beta}(N+t,1-t)). -/
def normalizedBetaG (t : ℝ) (k : ℕ) (r : ℂ) : ℂ :=
  (betaD t k : ℂ) * (1 + r)⁻¹ *
    (complexBetaLeft t k r / (realBetaIntegral ((k : ℝ) + 1 + t) (1 - t) : ℂ))

/-- The kernel (h) is (d/(1+r)) times the expectation under
(mathrm{Beta}(N,1+t)). -/
def normalizedBetaH (t : ℝ) (k : ℕ) (r : ℂ) : ℂ :=
  (betaD t k : ℂ) * (1 + r)⁻¹ *
    (complexBetaRight t k r / (realBetaIntegral ((k : ℝ) + 1) (1 + t) : ℂ))

/-- The left kernel in (20.2), written with the principal power in the expectation. -/
theorem normalizedBetaG_eq_principal (t : ℝ) (k : ℕ) {r : ℂ} (hr : r ∈ slitPlane) :
    normalizedBetaG t k r = (betaD t k : ℂ) * (1 + r)⁻¹ *
      ((∫ y : ℝ in 0..1, ((y ^ ((k : ℝ) + t) * (1 - y) ^ (-t) : ℝ) : ℂ) *
        (1 + r / (y : ℂ)) ^ (t : ℂ)) /
        (realBetaIntegral ((k : ℝ) + 1 + t) (1 - t) : ℂ)) := by
  rw [normalizedBetaG, complexBetaLeft_eq_principal t k hr]

private theorem normalizer_pos_at (t : ℝ) (ht : 0 < t) (k : ℕ) :
    0 < normalizer (1 + t) (k + 2) := by
  unfold normalizer
  push_cast
  rw [show 1 + t + ((k : ℝ) + 2) - 1 = t + k + 2 by ring]
  positivity

private theorem weighted_right_eq (t : ℝ) (ht : 0 < t) (ht₁ : t < 1) (k : ℕ)
    (r : ℂ) :
    (betaRho t k : ℂ) * normalizedBetaH t k r =
      (betaD t k : ℂ) * (1 + r)⁻¹ * complexBetaRight t k r /
        (realBetaIntegral ((k : ℝ) + 1 + t) (1 - t) : ℂ) := by
  have hR := ofReal_ne_zero.mpr
    (realBetaIntegral_pos (a := (k : ℝ) + 1) (b := 1 + t) (by positivity) (by positivity)).ne'
  have hL := ofReal_ne_zero.mpr
    (realBetaIntegral_pos (a := (k : ℝ) + 1 + t) (by positivity) (sub_pos.mpr ht₁)).ne'
  rw [betaRho, ofReal_div, normalizedBetaH]
  field_simp

/-- The exact normalized split (20.2) with principal powers on the slit plane. -/
theorem eval_secondDerivative_neg_eq_normalizedBetaSplit
    (t : ℝ) (ht : 0 < t) (ht₁ : t < 1) (k : ℕ) (hk : Odd k)
    {r : ℂ} (hr : r ∈ slitPlane) :
    ((derivative (derivative (terminatingPolynomial (1 + t) (k + 2)))).map
      Complex.ofRealHom).eval (-r) / (↑(normalizer (1 + t) (k + 2)) * (t : ℂ)) =
      normalizedBetaG t k r -
        r ^ (((k : ℝ) + 1 + t : ℝ) : ℂ) * ((betaRho t k : ℂ) * normalizedBetaH t k r) := by
  rw [eval_secondDerivative_neg_eq_complexBetaSplit t ht ht₁ k hk hr,
    betaMass_symm t ht ht₁, weighted_right_eq t ht ht₁, normalizedBetaG, betaD]
  have hAt : (↑(normalizer (1 + t) (k + 2)) : ℂ) * (t : ℂ) ≠ 0 :=
    mul_ne_zero (ofReal_ne_zero.mpr (normalizer_pos_at t ht k).ne')
      (ofReal_ne_zero.mpr ht.ne')
  apply (div_eq_iff hAt).mpr
  simp only [ofReal_mul, div_eq_mul_inv, ofReal_inv]
  ring

/-- In (20.3) the two weights (w(s)=1,1-s) yield (y_1,b_1). -/
def normalizedBetaGRadial (t : ℝ) (k : ℕ) (r : ℂ) (w : ℝ → ℂ) : ℂ :=
  r * ∫ s : ℝ in 0..1, w s * normalizedBetaG t k ((s : ℂ) * r)

/-- In (20.3) the two weights (w(s)=1,1-s) yield (H_1,H_2). -/
def normalizedBetaHRadial (t : ℝ) (k : ℕ) (r : ℂ) (w : ℝ → ℂ) : ℂ :=
  ((k : ℂ) + 2) * ∫ s : ℝ in 0..1,
    w s * (s ^ ((k : ℝ) + 1 + t) : ℝ) * normalizedBetaH t k ((s : ℂ) * r)

private theorem positive_scale_cpow {r : ℂ} (hr : r ≠ 0) {s : ℝ} (hs : 0 < s) (e : ℝ) :
    ((s : ℂ) * r) ^ (e : ℂ) = (s ^ e : ℝ) * r ^ (e : ℂ) := by
  rw [cpow_def_of_ne_zero (mul_ne_zero (ofReal_ne_zero.mpr hs.ne') hr),
    log_ofReal_mul hs hr, add_mul, exp_add, ofReal_log hs.le, ← cpow_def_of_ne_zero
      (ofReal_ne_zero.mpr hs.ne'), ← ofReal_cpow hs.le, ← cpow_def_of_ne_zero hr]

private theorem leftRadial_normalize (t : ℝ) (ht : 0 < t) (ht₁ : t < 1) (k : ℕ)
    (r : ℂ) (w : ℝ → ℂ) :
    let A : ℂ := (normalizer (1 + t) (k + 2) : ℝ)
    let B : ℂ := (realBetaIntegral (1 - t) ((k : ℝ) + 1 + t) : ℝ)
    A + r * (A * t * betaD t k / B) *
      (∫ s : ℝ in 0..1, w s * ((1 + (s : ℂ) * r)⁻¹ * complexBetaLeft t k ((s : ℂ) * r))) =
      A * (1 + (t : ℂ) * normalizedBetaGRadial t k r w) := by
  dsimp only
  rw [betaMass_symm t ht ht₁, normalizedBetaGRadial]
  simp only [normalizedBetaG]
  have hIntegral :
      (∫ s : ℝ in 0..1, w s * ((betaD t k : ℂ) * (1 + (s : ℂ) * r)⁻¹ *
        (complexBetaLeft t k ((s : ℂ) * r) / ↑(realBetaIntegral ((k : ℝ) + 1 + t) (1 - t))))) =
      ((betaD t k : ℂ) / ↑(realBetaIntegral ((k : ℝ) + 1 + t) (1 - t))) *
        (∫ s : ℝ in 0..1, w s * ((1 + (s : ℂ) * r)⁻¹ * complexBetaLeft t k ((s : ℂ) * r))) := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext s
    ring
  rw [hIntegral]
  ring

private theorem rightRadial_normalize (t : ℝ) (ht : 0 < t) (ht₁ : t < 1) (k : ℕ)
    {r : ℂ} (hr : r ≠ 0) (w : ℝ → ℂ) :
    let A : ℂ := (normalizer (1 + t) (k + 2) : ℝ)
    let B : ℂ := (realBetaIntegral (1 - t) ((k : ℝ) + 1 + t) : ℝ)
    let e : ℝ := (k : ℝ) + 1 + t
    r * (A * t * betaD t k / B) *
      (∫ s : ℝ in 0..1, w s * ((1 + (s : ℂ) * r)⁻¹ *
        (((s : ℂ) * r) ^ (e : ℂ) * complexBetaRight t k ((s : ℂ) * r)))) =
      A * ((t : ℂ) * (betaRho t k : ℂ) / ((k : ℂ) + 2) *
        (r ^ (((k : ℝ) + 2 + t : ℝ) : ℂ) * normalizedBetaHRadial t k r w)) := by
  dsimp only
  rw [betaMass_symm t ht ht₁, normalizedBetaHRadial]
  have hn : (k : ℂ) + 2 ≠ 0 := by exact_mod_cast (show (k : ℝ) + 2 ≠ 0 by positivity)
  have hcancel (c p z : ℂ) :
      c / ((k : ℂ) + 2) * (p * (((k : ℂ) + 2) * z)) = c * p * z := by
    field_simp
  rw [hcancel,
    show (((k : ℝ) + 2 + t : ℝ) : ℂ) = 1 + (((k : ℝ) + 1 + t : ℝ) : ℂ) by push_cast; ring,
    cpow_add _ _ hr, cpow_one]
  let L : ℂ := ↑(realBetaIntegral ((k : ℝ) + 1 + t) (1 - t))
  let e : ℝ := (k : ℝ) + 1 + t
  have hIntegral :
      ((betaRho t k : ℂ) *
        ∫ s : ℝ in 0..1, w s * (s ^ e : ℝ) * normalizedBetaH t k ((s : ℂ) * r)) =
      (betaD t k : ℂ) / L *
        (∫ s : ℝ in 0..1, w s * ((1 + (s : ℂ) * r)⁻¹ *
          ((s ^ e : ℝ) * complexBetaRight t k ((s : ℂ) * r)))) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    congr 1
    funext s
    rw [show (betaRho t k : ℂ) *
      (w s * (s ^ e : ℝ) * normalizedBetaH t k ((s : ℂ) * r)) =
      (w s * (s ^ e : ℝ)) * ((betaRho t k : ℂ) * normalizedBetaH t k ((s : ℂ) * r)) by ring,
      weighted_right_eq t ht ht₁]
    dsimp [L]
    ring
  have hPowIntegral :
      (∫ s : ℝ in 0..1, w s * ((1 + (s : ℂ) * r)⁻¹ *
        (((s : ℂ) * r) ^ (e : ℂ) * complexBetaRight t k ((s : ℂ) * r)))) =
      r ^ (e : ℂ) * (∫ s : ℝ in 0..1, w s * ((1 + (s : ℂ) * r)⁻¹ *
        ((s ^ e : ℝ) * complexBetaRight t k ((s : ℂ) * r)))) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
    intro s hs
    dsimp only
    rw [positive_scale_cpow hr hs.1]
    ring
  rw [hPowIntegral]
  -- Move the beta ratio inside the right integral before collecting the scalars.
  rw [show ∀ (A t f p q : ℂ), A * (t * f * p * q) = A * t * p * (f * q) by
    intros; ring, hIntegral]
  dsimp [L]
  ring

private theorem normalizedCorrelation_algebra (A t ρ n : ℝ)
    {p y₁ b₁ H₁ H₂ : ℂ} (hp : p * conj p = 1) :
    let y := 1 + (t : ℂ) * y₁
    let b := 1 + (t : ℂ) * b₁
    let B := fun v : ℂ => (A : ℂ) * v
    let H := fun v : ℂ => (A : ℂ) * ((↑(t * ρ / n) : ℂ) * (p * v))
    (-(B y * conj (B b)).im +
      (H H₁ * conj (B b) - H H₂ * conj (B y)).im -
      (H H₁ * conj (H H₂)).im) =
    A ^ 2 * t *
      (-(y₁ - b₁ + (t : ℂ) * y₁ * conj b₁).im +
        ρ / n * (p * (H₁ * conj b - H₂ * conj y)).im -
        t * ρ ^ 2 / n ^ 2 * (H₁ * conj H₂).im) := by
  dsimp only
  set y := 1 + (t : ℂ) * y₁
  set b := 1 + (t : ℂ) * b₁
  have hbase : (y * conj b).im = t * (y₁ - b₁ + (t : ℂ) * y₁ * conj b₁).im := by
    simp only [y, b, map_add, map_one, map_mul, conj_ofReal, add_mul, mul_add, one_mul, mul_one,
      add_im, sub_im, one_im, im_ofReal_mul, conj_im]
    rw [show (t : ℂ) * y₁ * ((t : ℂ) * conj b₁) =
      (↑(t ^ 2) : ℂ) * (y₁ * conj b₁) by push_cast; ring,
      show (t : ℂ) * y₁ * conj b₁ = (t : ℂ) * (y₁ * conj b₁) by ring, im_ofReal_mul,
      im_ofReal_mul]
    ring
  simp only [map_mul, conj_ofReal]
  rw [show (A : ℂ) * y * ((A : ℂ) * conj b) = (↑(A ^ 2) : ℂ) * (y * conj b) by push_cast; ring,
    show (A : ℂ) * (↑(t * ρ / n) * (p * H₁)) * ((A : ℂ) * conj b) -
      (A : ℂ) * (↑(t * ρ / n) * (p * H₂)) * ((A : ℂ) * conj y) =
      (↑(A ^ 2 * (t * ρ / n)) : ℂ) * (p * (H₁ * conj b - H₂ * conj y)) by
        push_cast
        ring,
    show (A : ℂ) * (↑(t * ρ / n) * (p * H₁)) *
      ((A : ℂ) * (↑(t * ρ / n) * (conj p * conj H₂))) =
      (↑(A ^ 2 * (t * ρ / n) ^ 2) : ℂ) * ((p * conj p) * (H₁ * conj H₂)) by
        push_cast
        ring,
    hp, one_mul]
  simp only [im_ofReal_mul, hbase, div_pow]
  ring

/-- Equation (20.3) for odd degree and interior real angles. The denominator is
(A^2tρ) and the phase is the principal power (r^{n+t}). -/
theorem Q_div_eq_normalizedBetaCorrelation
    (t : ℝ) (ht : 0 < t) (ht₁ : t < 1) (k : ℕ) (hk : Odd k) {u : ℝ}
    (hu : 0 < u) (huπ : u < Real.pi) :
    let r := exp (-(u : ℂ) * I)
    let A := normalizer (1 + t) (k + 2)
    let ρ := betaRho t k
    let n : ℝ := (k : ℝ) + 2
    let w₁ : ℝ → ℂ := fun _ => 1
    let w₂ : ℝ → ℂ := fun s => 1 - (s : ℂ)
    let y₁ := normalizedBetaGRadial t k r w₁
    let b₁ := normalizedBetaGRadial t k r w₂
    let y := 1 + (t : ℂ) * y₁
    let b := 1 + (t : ℂ) * b₁
    let H₁ := normalizedBetaHRadial t k r w₁
    let H₂ := normalizedBetaHRadial t k r w₂
    let K := H₁ * conj b - H₂ * conj y
    let C := -(y₁ - b₁ + (t : ℂ) * y₁ * conj b₁).im / Real.sin u
    (Q (1 + t) (k + 2)).eval (-Real.cos u) / (A ^ 2 * t * ρ) =
      C / ρ + (r ^ ((n + t : ℝ) : ℂ) * K).im / (n * Real.sin u) -
        (t * ρ / n ^ 2) * (H₁ * conj H₂).im / Real.sin u := by
  dsimp only
  have h := Q_eq_radialBetaCorrelation t ht ht₁ k hk hu huπ
  dsimp only at h
  rw [h]
  set r := exp (-(u : ℂ) * I) with hr
  set A := normalizer (1 + t) (k + 2)
  set ρ := betaRho t k
  set n : ℝ := (k : ℝ) + 2
  have hC : (↑(A * t * ((k : ℝ) + 1) / ((k : ℝ) + 1 + t) /
      realBetaIntegral (1 - t) ((k : ℝ) + 1 + t)) : ℂ) =
      (A : ℂ) * t * betaD t k / ↑(realBetaIntegral (1 - t) ((k : ℝ) + 1 + t)) := by
    rw [← ofReal_mul, ← ofReal_mul, ← ofReal_div, betaD]
    congr 1
    ring
  rw [hC]
  have hB (w : ℝ → ℂ) := leftRadial_normalize t ht ht₁ k r w
  have hH (w : ℝ → ℂ) := rightRadial_normalize t ht ht₁ k
    (r := r) (show r ≠ 0 from exp_ne_zero _) w
  dsimp only at hB hH
  rw [hB, hB, hH, hH]
  have hrUnit : ‖r‖ = 1 := by rw [hr, ← ofReal_neg, norm_exp_ofReal_mul_I]
  have hp : r ^ ((n + t : ℝ) : ℂ) * conj (r ^ ((n + t : ℝ) : ℂ)) = 1 := by
    rw [mul_conj, normSq_eq_norm_sq, norm_cpow_real, hrUnit, Real.one_rpow]
    norm_num
  have hnC : (n : ℂ) = (k : ℂ) + 2 := by dsimp [n]; push_cast; rfl
  rw [← hnC, ← ofReal_mul t (betaRho t k), ← ofReal_div]
  rw [normalizedCorrelation_algebra A t ρ n hp]
  have hA : 0 < A := normalizer_pos_at t ht k
  have hρ : 0 < ρ := (beta_normalizer_bounds t ht ht₁ k).2.2.1
  have hn : 0 < n := by positivity
  have hs := Real.sin_pos_of_pos_of_lt_pi hu huπ
  field_simp
  <;> ring

end

end D5.S3.Analytic.Polynomial.DencilEndpointMinimum
