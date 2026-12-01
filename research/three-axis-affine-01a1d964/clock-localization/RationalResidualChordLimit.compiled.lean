module

public import D5.S3.Arith.Robin.PriceRecord.QuantitativeChordGap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Three rational points with small residuals force an explicit upper bound on negative curvature. -/

set_option autoImplicit false

namespace D5.S3.Arith.Robin.PriceRecord.RationalResidualChordLimit

open Set
open D5.S3.Arith.Robin.PriceRecord.QuantitativeChordGap (chord_gap_of_deriv2_le)

private theorem rational_gap_mul {m n : ℤ} {d k : ℕ} (hd : 0 < d) (hk : 0 < k)
    (h : (m : ℝ) / d < (n : ℝ) / k) :
    1 ≤ ((n : ℝ) / k - (m : ℝ) / d) * ((d : ℝ) * k) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hcross := (div_lt_div_iff₀ hdR hkR).mp h
  have hz : (0 : ℤ) < n * (d : ℤ) - m * (k : ℤ) := by
    exact_mod_cast (sub_pos.mpr hcross)
  have hz1 : (1 : ℤ) ≤ n * (d : ℤ) - m * (k : ℤ) := by omega
  calc
    (1 : ℝ) ≤ (n : ℝ) * (d : ℝ) - (m : ℝ) * (k : ℝ) := by exact_mod_cast hz1
    _ = _ := by field_simp [hdR.ne', hkR.ne'] <;> ring

/-- The three denominators control how small all three residual values can be on
a uniformly concave interval. The separate constant error gives a fourth
denominator factor only in that term. -/
public theorem curvature_le_of_three_rational_residuals
    {f : ℝ → ℝ} {m n p : ℤ} {d k l : ℕ} {μ K δ : ℝ}
    (hd : 0 < d) (hk : 0 < k) (hl : 0 < l) (hK : 0 ≤ K) (hδ : 0 ≤ δ)
    {a b c : ℝ} (ha : a = (m : ℝ) / d) (hb : b = (n : ℝ) / k) (hc : c = (p : ℝ) / l)
    (hab : a < b) (hbc : b < c)
    (hf : ∀ x ∈ Icc a c, DifferentiableAt ℝ f x)
    (hf' : ∀ x ∈ Ioo a c, DifferentiableAt ℝ (deriv f) x)
    (hμ : ∀ x ∈ Ioo a c, deriv (deriv f) x ≤ -μ)
    (hfa : |f a| ≤ K / d + δ) (hfb : |f b| ≤ K / k + δ)
    (hfc : |f c| ≤ K / l + δ) :
    μ / 2 ≤ (3 * K + δ * ((d : ℝ) + k + l)) * ((d : ℝ) * k * l) := by
  let D := (c - a) * (b - a) * (c - b)
  let H := (d : ℝ) * k * l
  have hba : 0 < b - a := sub_pos.mpr hab
  have hcb : 0 < c - b := sub_pos.mpr hbc
  have hca : 0 < c - a := sub_pos.mpr (hab.trans hbc)
  have hD : 0 < D := mul_pos (mul_pos hca hba) hcb
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hlR : (0 : ℝ) < l := by exact_mod_cast hl
  have hab' : 1 ≤ (b - a) * ((d : ℝ) * k) := by
    rw [ha, hb] at hab ⊢
    exact rational_gap_mul hd hk hab
  have hbc' : 1 ≤ (c - b) * ((k : ℝ) * l) := by
    rw [hb, hc] at hbc ⊢
    exact rational_gap_mul hk hl hbc
  have hac' : 1 ≤ (c - a) * ((d : ℝ) * l) := by
    have h := hab.trans hbc
    rw [ha, hc] at h ⊢
    exact rational_gap_mul hd hl h
  have hweighta : c - b ≤ D * ((d : ℝ) * H) := calc
    c - b = 1 * (c - b) := (one_mul _).symm
    _ ≤ (((c - a) * ((d : ℝ) * l)) * ((b - a) * ((d : ℝ) * k))) * (c - b) :=
      mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le hac' hab') hcb.le
    _ = _ := by dsimp [D, H]; ring
  have hweightb : c - a ≤ D * ((k : ℝ) * H) := calc
    c - a = 1 * (c - a) := (one_mul _).symm
    _ ≤ (((b - a) * ((d : ℝ) * k)) * ((c - b) * ((k : ℝ) * l))) * (c - a) :=
      mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le hab' hbc') hca.le
    _ = _ := by dsimp [D, H]; ring
  have hweightc : b - a ≤ D * ((l : ℝ) * H) := calc
    b - a = 1 * (b - a) := (one_mul _).symm
    _ ≤ (((c - a) * ((d : ℝ) * l)) * ((c - b) * ((k : ℝ) * l))) * (b - a) :=
      mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le hac' hbc') hba.le
    _ = _ := by dsimp [D, H]; ring
  have habsa : -f a ≤ K / d + δ := by
    linarith only [(abs_le.mp hfa).1]
  have habsb : f b ≤ K / k + δ := (le_abs_self _).trans hfb
  have habsc : -f c ≤ K / l + δ := by
    linarith only [(abs_le.mp hfc).1]
  have hchord := chord_gap_of_deriv2_le hab hbc hf hf' hμ
  have hbound : (μ / 2) * D ≤ (c - b) * (K / d + δ) + (c - a) * (K / k + δ) +
      (b - a) * (K / l + δ) := by
    have hA := mul_le_mul_of_nonneg_left habsa hcb.le
    have hB := mul_le_mul_of_nonneg_left habsb hca.le
    have hC := mul_le_mul_of_nonneg_left habsc hba.le
    dsimp only [D]
    linarith only [hA, hB, hC, hchord]
  have hbound' : (μ / 2) * D ≤ ((3 * K + δ * ((d : ℝ) + k + l)) * H) * D := calc
    _ ≤ _ := hbound
    _ ≤ (D * ((d : ℝ) * H)) * (K / d + δ) + (D * ((k : ℝ) * H)) * (K / k + δ) +
        (D * ((l : ℝ) * H)) * (K / l + δ) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_right hweighta (by positivity))
        (mul_le_mul_of_nonneg_right hweightb (by positivity)))
        (mul_le_mul_of_nonneg_right hweightc (by positivity))
    _ = _ := by
      field_simp [hdR.ne', hkR.ne', hlR.ne']
      ring
  exact (mul_le_mul_iff_of_pos_right hD).mp hbound'

end D5.S3.Arith.Robin.PriceRecord.RationalResidualChordLimit
