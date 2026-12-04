/- GID: D5/S3/Quantum/Analysis/FermionicRenyiStieltjes/PositiveKernel
   generality: G
   mirror-B: D5/B/S3/Quantum/Analysis/FermionicRenyiStieltjes/PositiveKernel
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Explicit positive logarithmic kernel for fermionic scalar Renyi entropy. -/

import D5.S3.Quantum.Analysis.BosonicRenyiStieltjes

/-! The difference of squares at orders `α` and `2 * α` converts the bosonic
Stieltjes formula into a positive fermionic formula. Multiplying the bosonic
formula by its order minus one includes order one as the zero identity, so the
argument also covers `α = 1 / 2`. The bosonic endpoint supplies pure modes. -/

namespace D5.S3.Quantum.Analysis.FermionicRenyiStieltjes.PositiveKernel

open Real Set MeasureTheory

noncomputable section

private abbrev B := D5.S3.Quantum.Analysis.BosonicRenyiStieltjes.renyiWeight

/-- Single-mode fermionic Renyi entropy, with covariance eigenvalue `l`. -/
def renyiFunction (α l : ℝ) : ℝ :=
  Real.log (((1 + l) / 2) ^ α + ((1 - l) / 2) ^ α) / (1 - α)

/-- Explicit positive density on the compact integration interval. -/
def renyiWeight (α x : ℝ) : ℝ :=
  (2 * α * Real.sin (Real.pi * α) * (1 - x ^ 2) ^ (α - 1)) /
    (Real.pi * (1 - α) * ((1 + x) ^ (2 * α) + (1 - x) ^ (2 * α) +
      2 * (1 - x ^ 2) ^ α * Real.cos (Real.pi * α)))

private def scaledWeight (β x : ℝ) : ℝ := (β - 1) * B β x

private lemma scaled_weight_formula (β x : ℝ) :
    scaledWeight β x = (-2 * β * Real.sin (Real.pi * β) * (1 - x ^ 2) ^ (β - 1)) /
      (Real.pi * ((1 + x) ^ (2 * β) + (1 - x) ^ (2 * β) -
        2 * (1 - x ^ 2) ^ β * Real.cos (Real.pi * β))) := by
  by_cases hβ : β = 1
  · subst β
    simp [scaledWeight, Real.sin_pi]
  · unfold scaledWeight B BosonicRenyiStieltjes.renyiWeight
    rw [← mul_div_assoc,
      show Real.pi * (β - 1) * ((1 + x) ^ (2 * β) + (1 - x) ^ (2 * β) -
        2 * (1 - x ^ 2) ^ β * Real.cos (Real.pi * β)) =
        (β - 1) * (Real.pi * ((1 + x) ^ (2 * β) + (1 - x) ^ (2 * β) -
        2 * (1 - x ^ 2) ^ β * Real.cos (Real.pi * β))) by ring,
      mul_div_mul_left _ _ (sub_ne_zero.mpr hβ)]

private lemma scaled_integrable {β : ℝ} (hβ0 : 0 < β) (hβ2 : β < 2) :
    IntegrableOn (scaledWeight β) (Ioo 0 1) := by
  by_cases hβ : β = 1
  · subst β
    change IntegrableOn (fun x : ℝ => (1 - 1) * B 1 x) (Ioo 0 1)
    simp
  · exact (BosonicRenyiStieltjes.weight_integrable hβ0 hβ2 hβ).const_mul _

private lemma scaled_mass {β : ℝ} (hβ0 : 0 < β) (hβ2 : β < 2) :
    (∫ x in Ioo (0 : ℝ) 1, scaledWeight β x) = (β - 1) / 2 := by
  by_cases hβ : β = 1
  · subst β
    simp [scaledWeight]
  · simp only [scaledWeight, integral_const_mul,
      BosonicRenyiStieltjes.weight_mass hβ0 hβ2 hβ]
    ring

private lemma scaled_representation {β ν : ℝ} (hβ0 : 0 < β) (hβ2 : β < 2)
    (hν : 1 ≤ ν) :
    IntegrableOn (fun x => scaledWeight β x * Real.log (ν ^ 2 - x ^ 2)) (Ioo 0 1) ∧
      Real.log (((ν + 1) / 2) ^ β - ((ν - 1) / 2) ^ β) =
        Real.log β - (β - 1) * Real.log 2 +
          ∫ x in Ioo (0 : ℝ) 1, scaledWeight β x * Real.log (ν ^ 2 - x ^ 2) := by
  by_cases hβ : β = 1
  · subst β
    norm_num [scaledWeight, show (ν + 1) / 2 - (ν - 1) / 2 = 1 by ring]
  · obtain ⟨hi, he⟩ := BosonicRenyiStieltjes.stieltjes_representation hβ0 hβ2 hβ hν
    refine ⟨by simpa only [scaledWeight, B, mul_assoc, IntegrableOn] using hi.const_mul (β - 1), ?_⟩
    have hint : (∫ x in Ioo (0 : ℝ) 1, scaledWeight β x * Real.log (ν ^ 2 - x ^ 2)) =
        (β - 1) * ∫ x in Ioo (0 : ℝ) 1, B β x * Real.log (ν ^ 2 - x ^ 2) := by
      simp only [scaledWeight, mul_assoc, integral_const_mul]
    rw [hint]
    dsimp only [BosonicRenyiStieltjes.renyiFunction, BosonicRenyiStieltjes.renyiConstant] at he
    field_simp at he
    nlinarith [he]

private lemma denominator_pos {α x : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hx0 : 0 ≤ x) (hx1 : x < 1) :
    0 < (1 + x) ^ (2 * α) + (1 - x) ^ (2 * α) +
      2 * (1 - x ^ 2) ^ α * Real.cos (Real.pi * α) := by
  have hp : 0 < 1 + x := by linarith
  have hm : 0 < 1 - x := by linarith
  have hs : 0 < Real.sin (Real.pi * α) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hα0) (by nlinarith [Real.pi_pos])
  rw [show 2 * α = α * (2 : ℕ) by ring,
    Real.rpow_mul_natCast hp.le, Real.rpow_mul_natCast hm.le,
    show 1 - x ^ 2 = (1 + x) * (1 - x) by ring, Real.mul_rpow hp.le hm.le]
  have hb := Real.rpow_pos_of_pos hm α
  have htrig := congrArg (fun z : ℝ => ((1 - x) ^ α) ^ 2 * z)
    (Real.sin_sq_add_cos_sq (Real.pi * α))
  nlinarith [sq_nonneg ((1 + x) ^ α + (1 - x) ^ α * Real.cos (Real.pi * α)),
    mul_pos (sq_pos_of_pos hb) (sq_pos_of_pos hs)]

/-- Strict positivity includes the left endpoint of the integration interval. -/
theorem weight_pos {α x : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hx0 : 0 ≤ x) (hx1 : x < 1) : 0 < renyiWeight α x := by
  have hs : 0 < Real.sin (Real.pi * α) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hα0) (by nlinarith [Real.pi_pos])
  have hg : 0 < 1 - x ^ 2 := by nlinarith
  exact div_pos (mul_pos (mul_pos (mul_pos (by norm_num) hα0) hs)
    (Real.rpow_pos_of_pos hg _))
    (mul_pos (mul_pos Real.pi_pos (by linarith)) (denominator_pos hα0 hα1 hx0 hx1))

private lemma weight_combination {α x : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hx : x ∈ Ioo 0 1) :
    renyiWeight α x = (scaledWeight (2 * α) x - scaledWeight α x) / (1 - α) := by
  have hp : 0 < 1 + x := by linarith [hx.1]
  have hm : 0 < 1 - x := by linarith [hx.2]
  have hg : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have h2 (y : ℝ) (hy : 0 ≤ y) : y ^ (2 * α) = (y ^ α) ^ 2 := by
    rw [show 2 * α = α * (2 : ℕ) by ring, Real.rpow_mul_natCast hy]
  have h4 (y : ℝ) (hy : 0 ≤ y) : y ^ (2 * (2 * α)) = ((y ^ α) ^ 2) ^ 2 := by
    rw [show 2 * (2 * α) = (2 * α) * (2 : ℕ) by ring,
      Real.rpow_mul_natCast hy, h2 y hy]
  have hpow : (1 - x ^ 2) ^ (2 * α - 1) =
      (1 - x ^ 2) ^ (α - 1) * (1 - x ^ 2) ^ α := by
    rw [show 2 * α - 1 = (α - 1) + α by ring, Real.rpow_add hg]
  have hprod : (1 - x ^ 2) ^ α = (1 + x) ^ α * (1 - x) ^ α := by
    rw [show 1 - x ^ 2 = (1 + x) * (1 - x) by ring, Real.mul_rpow hp.le hm.le]
  let a := (1 + x) ^ α
  let b := (1 - x) ^ α
  let c := Real.cos (Real.pi * α)
  have ha : 0 < a := Real.rpow_pos_of_pos hp _
  have hb : 0 < b := Real.rpow_pos_of_pos hm _
  have hba : b < a := Real.rpow_lt_rpow hm.le (by linarith [hx.1]) hα0
  have hminus : 0 < a ^ 2 + b ^ 2 - 2 * (a * b) * c := by
    nlinarith [sq_pos_of_pos (sub_pos.mpr hba),
      mul_le_mul_of_nonneg_left (Real.cos_le_one (Real.pi * α)) (mul_pos ha hb).le]
  have hplus : 0 < a ^ 2 + b ^ 2 + 2 * (a * b) * c := by
    simpa only [h2 _ hp.le, h2 _ hm.le, hprod] using
      denominator_pos hα0 hα1 hx.1.le hx.2
  have hfact : (a ^ 2) ^ 2 + (b ^ 2) ^ 2 - 2 * (a * b) ^ 2 * (2 * c ^ 2 - 1) =
      (a ^ 2 + b ^ 2 - 2 * (a * b) * c) * (a ^ 2 + b ^ 2 + 2 * (a * b) * c) := by ring
  rw [scaled_weight_formula, scaled_weight_formula]
  unfold renyiWeight
  rw [show Real.pi * (2 * α) = 2 * (Real.pi * α) by ring,
    Real.sin_two_mul, Real.cos_two_mul, h4 _ hp.le, h4 _ hm.le,
    h2 _ hg.le, hpow, h2 _ hp.le, h2 _ hm.le, hprod]
  change (2 * α * Real.sin (Real.pi * α) * (1 - x ^ 2) ^ (α - 1)) /
      (Real.pi * (1 - α) * (a ^ 2 + b ^ 2 + 2 * (a * b) * c)) =
      ((-2 * (2 * α) * (2 * Real.sin (Real.pi * α) * c) *
      ((1 - x ^ 2) ^ (α - 1) * (a * b))) /
      (Real.pi * ((a ^ 2) ^ 2 + (b ^ 2) ^ 2 - 2 * (a * b) ^ 2 * (2 * c ^ 2 - 1))) -
      (-2 * α * Real.sin (Real.pi * α) * (1 - x ^ 2) ^ (α - 1)) /
      (Real.pi * (a ^ 2 + b ^ 2 - 2 * (a * b) * c))) / (1 - α)
  rw [hfact]
  field_simp (disch := first | positivity | exact hminus.ne' | exact hplus.ne' | linarith)
  ring

/-- The positive density is integrable, including the half-order. -/
theorem weight_integrable {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IntegrableOn (renyiWeight α) (Ioo 0 1) := by
  have hi : IntegrableOn (fun x => (scaledWeight (2 * α) x - scaledWeight α x) / (1 - α))
      (Ioo 0 1) := ((scaled_integrable (by linarith : 0 < 2 * α) (by linarith)).sub
    (scaled_integrable hα0 (by linarith))).div_const (1 - α)
  exact hi.congr_fun (fun x hx => (weight_combination hα0 hα1 hx).symm) measurableSet_Ioo

/-- Exact mass of the fermionic logarithmic density. -/
theorem weight_mass {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (∫ x in Ioo (0 : ℝ) 1, renyiWeight α x) = α / (2 * (1 - α)) := by
  calc
    _ = ∫ x in Ioo (0 : ℝ) 1,
        (scaledWeight (2 * α) x - scaledWeight α x) / (1 - α) :=
      setIntegral_congr_fun measurableSet_Ioo (fun x hx => weight_combination hα0 hα1 hx)
    _ = ((2 * α - 1) / 2 - (α - 1) / 2) / (1 - α) := by
      rw [integral_div, integral_sub
        (scaled_integrable (by linarith : 0 < 2 * α) (by linarith))
        (scaled_integrable hα0 (by linarith)),
        scaled_mass (by linarith : 0 < 2 * α) (by linarith), scaled_mass hα0 (by linarith)]
    _ = _ := by field_simp; ring

private lemma sum_representation {α ν : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hν : 1 ≤ ν) :
    IntegrableOn (fun x => renyiWeight α x * Real.log (ν ^ 2 - x ^ 2)) (Ioo 0 1) ∧
      Real.log (((ν + 1) / 2) ^ α + ((ν - 1) / 2) ^ α) / (1 - α) =
        Real.log 2 + ∫ x in Ioo (0 : ℝ) 1, renyiWeight α x * Real.log (ν ^ 2 - x ^ 2) := by
  obtain ⟨hi, he⟩ := scaled_representation hα0 (by linarith) hν
  obtain ⟨hi2, he2⟩ := scaled_representation (by linarith : 0 < 2 * α) (by linarith) hν
  have hic : IntegrableOn (fun x => (scaledWeight (2 * α) x * Real.log (ν ^ 2 - x ^ 2) -
      scaledWeight α x * Real.log (ν ^ 2 - x ^ 2)) / (1 - α)) (Ioo 0 1) :=
    (hi2.sub hi).div_const (1 - α)
  have hpoint (x : ℝ) (hx : x ∈ Ioo 0 1) :
      (scaledWeight (2 * α) x * Real.log (ν ^ 2 - x ^ 2) -
        scaledWeight α x * Real.log (ν ^ 2 - x ^ 2)) / (1 - α) =
        renyiWeight α x * Real.log (ν ^ 2 - x ^ 2) := by
    rw [weight_combination hα0 hα1 hx]
    ring
  refine ⟨hic.congr_fun hpoint measurableSet_Ioo, ?_⟩
  have hint : (∫ x in Ioo (0 : ℝ) 1, renyiWeight α x * Real.log (ν ^ 2 - x ^ 2)) =
      ((∫ x in Ioo (0 : ℝ) 1, scaledWeight (2 * α) x * Real.log (ν ^ 2 - x ^ 2)) -
        ∫ x in Ioo (0 : ℝ) 1, scaledWeight α x * Real.log (ν ^ 2 - x ^ 2)) / (1 - α) := by
    rw [← integral_sub hi2 hi, ← integral_div]
    exact setIntegral_congr_fun measurableSet_Ioo (fun x hx => (hpoint x hx).symm)
  have hp : 0 < (ν + 1) / 2 := by linarith
  have hm : 0 ≤ (ν - 1) / 2 := by linarith
  have hd : 0 < ((ν + 1) / 2) ^ α - ((ν - 1) / 2) ^ α :=
    sub_pos.mpr (Real.rpow_lt_rpow hm (by linarith) hα0)
  have hs : 0 < ((ν + 1) / 2) ^ α + ((ν - 1) / 2) ^ α :=
    add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hp _) (Real.rpow_nonneg hm _)
  have hsq : ((ν + 1) / 2) ^ (2 * α) - ((ν - 1) / 2) ^ (2 * α) =
      (((ν + 1) / 2) ^ α - ((ν - 1) / 2) ^ α) *
        (((ν + 1) / 2) ^ α + ((ν - 1) / 2) ^ α) := by
    rw [show 2 * α = α * (2 : ℕ) by ring, Real.rpow_mul_natCast hp.le,
      Real.rpow_mul_natCast hm]
    ring
  rw [hsq, Real.log_mul hd.ne' hs.ne', Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hα0.ne'] at he2
  rw [hint, div_eq_iff (by linarith : 1 - α ≠ 0)]
  field_simp
  nlinarith [he, he2]

private lemma representation_nonneg {α l : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    IntegrableOn (fun x => renyiWeight α x * Real.log (1 - l ^ 2 * x ^ 2)) (Ioo 0 1) ∧
      renyiFunction α l = Real.log 2 +
        ∫ x in Ioo (0 : ℝ) 1, renyiWeight α x * Real.log (1 - l ^ 2 * x ^ 2) := by
  by_cases hl : l = 0
  · subst l
    have hpow : (1 / 2 : ℝ) ^ α + (1 / 2 : ℝ) ^ α = (2 : ℝ) * (1 / 2 : ℝ) ^ α := by ring
    have hlog : Real.log ((1 / 2 : ℝ) ^ α + (1 / 2 : ℝ) ^ α) = (1 - α) * Real.log 2 := by
      rw [hpow, Real.log_mul (by norm_num) (Real.rpow_pos_of_pos (by norm_num) α).ne',
        Real.log_rpow (by norm_num), Real.log_div (by norm_num) (by norm_num), Real.log_one]
      ring
    simp only [renyiFunction, add_zero, sub_zero, zero_pow (by norm_num : 2 ≠ 0),
      zero_mul, Real.log_one, mul_zero, integral_zero, hlog]
    exact ⟨integrableOn_zero, mul_div_cancel_left₀ _ (by linarith)⟩
  have hlp : 0 < l := lt_of_le_of_ne hl0 (Ne.symm hl)
  have hν : 1 ≤ l⁻¹ := (one_le_inv₀ hlp).mpr hl1
  obtain ⟨hi, he⟩ := sum_representation hα0 hα1 hν
  have hlog (x : ℝ) (hx : x ∈ Ioo 0 1) :
      Real.log (1 - l ^ 2 * x ^ 2) = Real.log ((l⁻¹) ^ 2 - x ^ 2) + 2 * Real.log l := by
    have hd : 0 < (l⁻¹) ^ 2 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have heq : 1 - l ^ 2 * x ^ 2 = ((l⁻¹) ^ 2 - x ^ 2) * l ^ 2 := by
      field_simp
    rw [heq, Real.log_mul hd.ne' (pow_ne_zero 2 hl), Real.log_pow]
    norm_num
  have hic := hi.add ((weight_integrable hα0 hα1).mul_const (2 * Real.log l))
  have hpoint (x : ℝ) (hx : x ∈ Ioo 0 1) :
      renyiWeight α x * Real.log ((l⁻¹) ^ 2 - x ^ 2) +
        renyiWeight α x * (2 * Real.log l) =
        renyiWeight α x * Real.log (1 - l ^ 2 * x ^ 2) := by
    rw [hlog x hx]
    ring
  refine ⟨hic.congr_fun hpoint measurableSet_Ioo, ?_⟩
  have hint : (∫ x in Ioo (0 : ℝ) 1, renyiWeight α x * Real.log (1 - l ^ 2 * x ^ 2)) =
      (∫ x in Ioo (0 : ℝ) 1, renyiWeight α x * Real.log ((l⁻¹) ^ 2 - x ^ 2)) +
        α / (2 * (1 - α)) * (2 * Real.log l) := by
    rw [← weight_mass hα0 hα1, ← integral_mul_const, ← integral_add hi
      ((weight_integrable hα0 hα1).mul_const _)]
    exact setIntegral_congr_fun measurableSet_Ioo (fun x hx => (hpoint x hx).symm)
  have hp : 0 < (l⁻¹ + 1) / 2 := by linarith
  have hm : 0 ≤ (l⁻¹ - 1) / 2 := by linarith
  have hplus : (1 + l) / 2 = l * ((l⁻¹ + 1) / 2) := by field_simp
  have hminus : (1 - l) / 2 = l * ((l⁻¹ - 1) / 2) := by field_simp
  have hsum : ((1 + l) / 2) ^ α + ((1 - l) / 2) ^ α =
      l ^ α * (((l⁻¹ + 1) / 2) ^ α + ((l⁻¹ - 1) / 2) ^ α) := by
    rw [hplus, hminus, Real.mul_rpow hl0 hp.le, Real.mul_rpow hl0 hm]
    ring
  unfold renyiFunction
  rw [hsum, Real.log_mul (Real.rpow_pos_of_pos hlp α).ne'
    (add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hp _) (Real.rpow_nonneg hm _)).ne',
    Real.log_rpow hlp, hint]
  field_simp at he ⊢
  nlinarith [he]

/-- Positive logarithmic Stieltjes representation for every physical scalar mode.
The logarithmic integrand is integrable even for `|l| = 1`; no order is removed
from the interval `0 < α < 1`. -/
theorem stieltjes_representation {α l : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hl : |l| ≤ 1) :
    IntegrableOn (fun x => renyiWeight α x * Real.log (1 - l ^ 2 * x ^ 2)) (Ioo 0 1) ∧
      renyiFunction α l = Real.log 2 +
        ∫ x in Ioo (0 : ℝ) 1, renyiWeight α x * Real.log (1 - l ^ 2 * x ^ 2) := by
  have he := representation_nonneg hα0 hα1 (abs_nonneg l) hl
  rw [sq_abs] at he
  by_cases hl0 : 0 ≤ l
  · simpa only [abs_of_nonneg hl0] using he
  · have heven : renyiFunction α |l| = renyiFunction α l := by
      rw [abs_of_neg (lt_of_not_ge hl0)]
      simp only [renyiFunction, sub_eq_add_neg, neg_neg, add_comm]
    simpa only [heven] using he

end

end D5.S3.Quantum.Analysis.FermionicRenyiStieltjes.PositiveKernel
