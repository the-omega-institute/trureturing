/- GID: D5/S3/Analytic/ShiftedXiPoisson/NymanCubicRootDisplacement
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/NymanCubicRootDisplacement
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Compare the actual two-gap balance with its moving-depth quadratic truncation. -/

import D5.S3.Analytic.ShiftedXiPoisson.GapAsymptotics.NymanCorrectedBalance
import D5.S3.Analytic.ShiftedXiPoisson.NymanDepthRemainderComparison
import D5.S3.Analytic.ShiftedXiPoisson.NymanCubicGapDefect
import D5.S3.Analytic.ShiftedXiPoisson.NymanTruncatedBalanceDisplacement
import D5.S3.Analytic.ShiftedXiPoisson.NymanVaryingEndpointThresholdCorrection

/-! The cubic term in the finite-gap integral can be read in the exact two-gap balance. -/

set_option autoImplicit false

open MeasureTheory Set
open scoped BigOperators Topology

namespace D5.S3.Analytic.ShiftedXiPoisson.NymanCubicRootDisplacement

open NymanFiniteGapMovingDepth
  (depthRemainder depthRemainderMass depthWeightedMass depthQuadraticDefect
    depth_remainder_expansion positiveRemainder reciprocalProduct)
open NymanMovingDepthResolventCorrection
  (smoothFactor firstFactor centeredRemainder movingDepth_integral_identity)
open NymanTruncatedBalanceDisplacement (gapNormalizer truncatedIntegral truncatedIntegral_eq)
open NymanThreeEndpointThresholdScale (scaledIntegral)
open NymanMultipleGapCompensation (nodeFactor)
open NymanQuantitativeGapError
  (gapDefectMass gapDefect cauchyTail cauchyTail_integrable cauchyTail_mass)
open NymanCubicGapDefect (cubicGapMass cubic_quartic_bound)

private theorem first_remainder_at_zero (m : ℕ) (a : ℝ) :
    depthRemainder m 1 a 0 = firstFactor m a 0 := by
  have hz (rates : List ℝ) : positiveRemainder rates 0 0 = 1 := by
    rw [positiveRemainder]
    simp [reciprocalProduct]
  have hr (n : ℕ) : positiveRemainder (List.replicate n a⁻¹) 1 0 = (n : ℝ) * a⁻¹ := by
    induction n with
    | zero => simp [positiveRemainder]
    | succ n ih =>
      rw [List.replicate_succ, positiveRemainder, ih, hz, Nat.cast_succ]
      ring
  change (a ^ m)⁻¹ * positiveRemainder (1 :: 1 :: List.replicate m a⁻¹) 1 0 =
    2 * ((1 + 0 : ℝ)⁻¹)^3 * ((a + 0)⁻¹)^m +
    (m : ℝ) * ((1 + 0 : ℝ)⁻¹)^2 * ((a + 0)⁻¹)^(m+1)
  have hprod (rates : List ℝ) : reciprocalProduct rates 0 = 1 := by
    simp [reciprocalProduct]
  simp only [positiveRemainder, hprod, Nat.zero_add, one_mul]
  rw [hr]
  simp only [add_zero, inv_one, one_pow, mul_one, ← inv_pow, pow_succ]
  ring

private theorem centered_remainder_eq (m : ℕ) {a s : ℝ} (ha : 0 < a) (hs : 0 < s) :
    centeredRemainder m a s = depthRemainder m 2 a s := by
  have h0 := depth_remainder_expansion m 0 ha (s := 0) le_rfl
  simp only [Finset.range_zero, Finset.sum_empty, pow_zero, one_mul, zero_add] at h0
  have h2 := depth_remainder_expansion m 2 ha hs.le
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    one_mul, pow_one, ← h0, first_remainder_at_zero, neg_sq] at h2
  unfold centeredRemainder
  apply (div_eq_iff (pow_ne_zero 2 hs.ne')).2
  linear_combination h2

theorem centered_integral_eq (k : ℕ) {p q x : ℝ} (hp : 0 < p) (hpq : p < q)
    (hx : x ≤ 1 / 2) :
    (gapNormalizer p q * scaledIntegral p q k (1, x) -
        truncatedIntegral (k + 1) (p * q) x) / gapNormalizer p q =
      depthWeightedMass (k + 1) 2 (1 - x) (![p, q] : Fin 2 → ℝ) := by
  have ha : 0 < 1 - x := by linarith
  rw [truncatedIntegral_eq]
  calc
    _ = (4 / Real.pi) * ∫ u : ℝ in Ioi 0,
        (u^4 / ((u^2+p^2)*(u^2+q^2))) * centeredRemainder (k+1) (1-x) (u^2) := by
      rw [← movingDepth_integral_identity k hp hpq hx]
      unfold gapNormalizer
      ring
    _ = _ := by
      unfold depthWeightedMass
      congr 1
      apply setIntegral_congr_fun measurableSet_Ioi
      intro u hu
      dsimp only
      rw [centered_remainder_eq _ ha (sq_pos_of_pos (mem_Ioi.mp hu))]
      congr 1
      simp only [nodeFactor, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        div_mul_div_comm]
      ring

noncomputable def gapCorrection (m : ℕ) (p q a : ℝ) : ℝ :=
  depthRemainderMass m 2 a -
    (2 * gapDefectMass (![p, q] : Fin 2 → ℝ)) * depthRemainder m 2 a 0 +
    (p ^ 2 + q ^ 2) * depthRemainderMass m 3 a

/-- Retain the constant, linear and quadratic parts at the actual depth. -/
noncomputable def quadraticGapIntegral (k : ℕ) (p q x : ℝ) : ℝ :=
  truncatedIntegral (k + 1) (p * q) x + gapNormalizer p q * gapCorrection (k + 1) p q (1 - x)

/-- The quadratic approximation at each depth has a cubic main error and a quartic bound. -/
theorem quadratic_gap_integral_error (k : ℕ) {p q x : ℝ} (hp : 0 < p) (hpq : p < q)
    (hx : x ≤ 1 / 2) :
    let a := 1 - x
    let I := scaledIntegral p q k (1, x)
    let N := gapNormalizer p q
    let K := cubicGapMass (![p, q] : Fin 2 → ℝ)
    let E := depthRemainder (k + 1) 3 a 0 * K - (quadraticGapIntegral k p q x - N * I) / N
    0 ≤ E ∧ E ≤ depthRemainderMass (k + 1) 4 a * (p ^ 2 + q ^ 2)^2 := by
  dsimp only
  have ha : 0 < 1 - x := by linarith
  let gaps : Fin 2 → ℝ := ![p, q]
  let N := gapNormalizer p q
  have hN : N ≠ 0 := by
    dsimp [N, gapNormalizer]
    exact (mul_pos (mul_pos hp (hp.trans hpq)) (add_pos hp (hp.trans hpq))).ne'
  have hI := (div_eq_iff hN).mp (centered_integral_eq k hp hpq hx)
  have hsub : (quadraticGapIntegral k p q x - N * scaledIntegral p q k (1, x)) / N =
      depthRemainderMass (k + 1) 3 (1 - x) * (p ^ 2 + q ^ 2) -
        depthQuadraticDefect (k + 1) (1 - x) gaps := by
    apply (div_eq_iff hN).2
    unfold quadraticGapIntegral gapCorrection depthQuadraticDefect
    linear_combination -hI
  rw [hsub]
  have h := cubic_quartic_bound (k + 1) 1 ha gaps
  dsimp only at h
  have hsum : (∑ i : Fin 2, (gaps i) ^ 2) = p ^ 2 + q ^ 2 := by
    simp only [gaps, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hsum] at h
  exact h


open Filter
open NymanThreeEndpointThresholdScale (clusterDepth derivative scaledPole scaled_balance)
open NymanVaryingEndpointThresholdCorrection (odd_of_eligible_root root_tendsto_zero)
open NymanDepthRemainderComparison
  (depthRemainder_depth_lipschitz depthRemainderMass_compare)
private theorem two_gap_residual_eq {p q u : ℝ} (hp : 0 ≤ p) (hpq : p < q)
    (hu : 0 < u) :
    (∑ i : Fin 2, ((![p, q] : Fin 2 → ℝ) i) ^ 2) -
      gapDefect (![p, q] : Fin 2 → ℝ) u * u ^ 2 =
      (q ^ 4 * cauchyTail q u - p ^ 4 * cauchyTail p u) / (q ^ 2 - p ^ 2) := by
  have hq : 0 < q := hp.trans_lt hpq
  have hpden : 0 < u ^ 2 + p ^ 2 := by positivity
  have hqden : 0 < u ^ 2 + q ^ 2 := by positivity
  have hden : 0 < q ^ 2 - p ^ 2 := by
    rw [show q ^ 2 - p ^ 2 = (q - p) * (q + p) by ring]
    exact mul_pos (sub_pos.mpr hpq) (add_pos_of_pos_of_nonneg hq hp)
  simp only [Fin.sum_univ_two, Fin.prod_univ_two, gapDefect, nodeFactor, cauchyTail,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hpden.ne', hqden.ne', hden.ne']
  <;> ring

/-- For distinct ordered nonnegative gaps, the cubic mass is a divided difference. -/
private theorem cubicGapMass_pair {p q : ℝ} (hp : 0 ≤ p) (hpq : p < q) :
    cubicGapMass (![p, q] : Fin 2 → ℝ) = 2 * (q ^ 5 - p ^ 5) / (q ^ 2 - p ^ 2) := by
  unfold cubicGapMass
  change (4 / Real.pi) * (∫ u in Ioi (0 : ℝ),
      (∑ i : Fin 2, ((![p, q] : Fin 2 → ℝ) i) ^ 2) -
        gapDefect (![p, q] : Fin 2 → ℝ) u * u ^ 2) = _
  have hpint : IntegrableOn (fun u => p ^ 4 * cauchyTail p u) (Ioi 0) :=
    ((cauchyTail_integrable p).const_mul (p ^ 4)).integrableOn
  have hqint : IntegrableOn (fun u => q ^ 4 * cauchyTail q u) (Ioi 0) :=
    ((cauchyTail_integrable q).const_mul (q ^ 4)).integrableOn
  rw [setIntegral_congr_fun measurableSet_Ioi (fun u hu => two_gap_residual_eq hp hpq hu),
    integral_div, integral_sub hqint hpint, integral_const_mul, integral_const_mul,
    cauchyTail_mass, cauchyTail_mass, abs_of_nonneg hp, abs_of_nonneg (hp.trans hpq.le)]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  <;> ring

/-- The two-gap cubic term dominates twice the cube of the larger gap. -/
private theorem two_le_cubicGapMass_pair {p q : ℝ} (hp : 0 ≤ p) (hpq : p < q) :
    2 * q ^ 3 ≤ cubicGapMass (![p, q] : Fin 2 → ℝ) := by
  rw [cubicGapMass_pair hp hpq]
  have hq : 0 < q := hp.trans_lt hpq
  have hden : 0 < q ^ 2 - p ^ 2 := sub_pos.mpr (pow_lt_pow_left₀ hpq hp (by decide))
  apply (le_div_iff₀ hden).mpr
  have h : 0 ≤ (q ^ 3 - p ^ 3) * p ^ 2 :=
    mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hp hpq.le 3)) (sq_nonneg p)
  nlinarith only [h]

private theorem cubically_normalized_quartic {p q : ℝ} (hp : 0 ≤ p) (hpq : p < q) :
    (p ^ 2 + q ^ 2) ^ 2 / cubicGapMass (![p, q] : Fin 2 → ℝ) ≤ 2 * q := by
  have hq := hp.trans_lt hpq
  have hK := two_le_cubicGapMass_pair hp hpq
  have hK0 : 0 < cubicGapMass (![p, q] : Fin 2 → ℝ) :=
    (show 0 < 2 * q ^ 3 by positivity).trans_le hK
  apply (div_le_iff₀ hK0).2
  calc
    _ ≤ (2 * q ^ 2) ^ 2 := by
      apply pow_le_pow_left₀ (by positivity)
      have h := pow_le_pow_left₀ hp hpq.le 2
      linarith
    _ = (2 * q) * (2 * q ^ 3) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hK (by positivity)

/-- At the actual zero, the pole imbalance after quadratic truncation has the cubic coefficient. -/
theorem cubic_gap_balance_limit (k : ℕ) (p q z : ℝ → ℝ)
    (hq : Tendsto q (𝓝[>] 0) (𝓝 0))
    (hpq : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < p t ∧ p t < q t)
    (hz : ∀ᶠ t in 𝓝[>] (0 : ℝ), z t ∈ Ioo 0 (clusterDepth (q t) 1) ∧
      derivative (p t) (q t) k 1 (z t) = 0) :
    let N (t : ℝ) := gapNormalizer (p t) (q t)
    let K (t : ℝ) := cubicGapMass (![p t, q t] : Fin 2 → ℝ)
    Tendsto (fun t =>
      (quadraticGapIntegral k (p t) (q t) (z t) -
        N t * (scaledPole (p t) (q t) k (1, z t) / (z t) ^ (k + 2))) / (N t * K t))
      (𝓝[>] 0) (𝓝 (depthRemainder (k + 1) 3 1 0)) := by
  dsimp only
  let N (t : ℝ) := gapNormalizer (p t) (q t)
  let K (t : ℝ) := cubicGapMass (![p t, q t] : Fin 2 → ℝ)
  let a (t : ℝ) := 1 - z t
  let C (v : ℝ) := depthRemainder (k + 1) 3 v 0
  let E (t : ℝ) := C (a t) * K t - (quadraticGapIntegral k (p t) (q t) (z t) -
    N t * scaledIntegral (p t) (q t) k (1, z t)) / N t
  let bound := depthRemainderMass (k + 1) 4 (1 / 2)
  obtain ⟨e, he, hze⟩ := (hpq.and hz).exists
  have hk : Odd k := odd_of_eligible_root he.1 he.2 k hze.1 hze.2
  have hz0 := root_tendsto_zero k hk p q z hq hpq hz
  have ha : Tendsto a (𝓝[>] 0) (𝓝 1) := by
    simpa only [a, sub_zero] using tendsto_const_nhds.sub hz0
  have hband : ∀ᶠ t in 𝓝[>] (0 : ℝ), a t ∈ Icc (1 / 2 : ℝ) (3 / 2) :=
    (ha.eventually (Ioo_mem_nhds (by norm_num) (by norm_num))).mono
      (fun _ ht => Ioo_subset_Icc_self ht)
  have hC : Tendsto (fun t => C (a t)) (𝓝[>] 0) (𝓝 (C 1)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    let L := (((k + 1 + 3 : ℕ) : ℝ) *
      C (1 / 2) / (1 / 2))
    have ht := (tendsto_iff_dist_tendsto_zero.mp ha).const_mul L
    rw [mul_zero] at ht
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ ht
    filter_upwards [hband] with t ht'
    simpa only [Real.dist_eq, C, L] using
      (depthRemainder_depth_lipschitz (k + 1) 3 (by norm_num : (0 : ℝ) < 1 / 2)
        (le_rfl : (0 : ℝ) ≤ 0) ht'.1 (by norm_num : (1 / 2 : ℝ) ≤ 1))
  have hE : Tendsto (fun t => E t / K t) (𝓝[>] 0) (𝓝 0) := by
    have ht := hq.const_mul (bound * 2)
    rw [mul_zero] at ht
    have hbest : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ E t / K t ∧
        E t / K t ≤ bound * 2 * q t := by
      filter_upwards [hband, hpq] with t ht' htq
      have hzsmall : z t ≤ 1 / 2 := by have := ht'.1; dsimp [a] at this; linarith
      have hqpos := htq.1.trans htq.2
      have hK0 : 0 < K t := (show 0 < 2 * q t ^ 3 by positivity).trans_le
        (two_le_cubicGapMass_pair htq.1.le htq.2)
      have herr := quadratic_gap_integral_error k htq.1 htq.2 hzsmall
      have hb := depthRemainderMass_compare (by norm_num : (0 : ℝ) < 1 / 2) ht'.1 (k + 1) 3
      have hb0 : 0 ≤ bound := (depthRemainderMass_compare
        (by norm_num : (0 : ℝ) < 1 / 2) le_rfl (k + 1) 3).1
      refine ⟨div_nonneg herr.1 hK0.le, ?_⟩
      calc
        _ ≤ depthRemainderMass (k + 1) 4 (a t) *
            (((p t) ^ 2 + (q t) ^ 2) ^ 2 / K t) := by
          rw [← mul_div_assoc]
          exact div_le_div_of_nonneg_right herr.2 hK0.le
        _ ≤ bound * (2 * q t) := mul_le_mul hb.2.1
          (cubically_normalized_quartic htq.1.le htq.2) (by positivity) hb0
        _ = _ := by ring
    exact squeeze_zero' (hbest.mono fun _ h => h.1) (hbest.mono fun _ h => h.2) ht
  have hlim := hC.sub hE
  rw [sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [hpq, hz] with t htq hzt
  have hqpos : 0 < q t := htq.1.trans htq.2
  have hN0 : N t ≠ 0 :=
    (mul_pos (mul_pos htq.1 hqpos) (add_pos htq.1 hqpos)).ne'
  have hK0 : K t ≠ 0 := ((show 0 < 2 * q t ^ 3 by positivity).trans_le
    (two_le_cubicGapMass_pair htq.1.le htq.2)).ne'
  have hbal := scaled_balance htq.1 htq.2 zero_lt_one k hk hzt.1
  simp only [hzt.2, one_pow, one_mul, mul_zero] at hbal
  have hfac : (k.factorial : ℝ) ≠ 0 := by positivity
  have hread := sub_eq_zero.mp ((mul_eq_zero.mp hbal.symm).resolve_left hfac)
  have hpole : scaledPole (p t) (q t) k (1, z t) / (z t) ^ (k + 2) =
      scaledIntegral (p t) (q t) k (1, z t) :=
    (div_eq_iff (pow_ne_zero _ hzt.1.1.ne')).2 (hread.trans (mul_comm _ _))
  rw [hpole]
  change C (a t) - E t / K t =
    (quadraticGapIntegral k (p t) (q t) (z t) - N t * scaledIntegral (p t) (q t) k (1, z t)) /
      (N t * K t)
  dsimp only [E]
  field_simp [hN0, hK0]
  ring


open NymanFiniteGapMovingDepth (depthRemainder)
open NymanDepthRemainderComparison
  (depthRemainder_compare depthRemainderMass_depth_lipschitz)
open NymanQuantitativeGapError (gap_defect_mass_properties)

private theorem abs_gap_combination_le
    (x y z r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    |x - r * y + s * z| ≤ |x| + r * |y| + s * |z| := by
  calc
    _ ≤ |x - r * y| + |s * z| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul, abs_of_nonneg hs]
      gcongr
      exact (abs_sub _ _).trans_eq (by rw [abs_mul, abs_of_nonneg hr])

theorem uniform_gap_correction (m : ℕ) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      ∀ {p q : ℝ}, |p| ≤ 1 → |q| ≤ 1 →
      ∀ {a b : ℝ}, a ∈ Icc (1 / 2 : ℝ) (3 / 2) → b ∈ Icc (1 / 2 : ℝ) (3 / 2) →
        |gapCorrection m p q a| ≤ A ∧
        |gapCorrection m p q a - gapCorrection m p q b| ≤ B * |a - b| := by
  let lo : ℝ := 1 / 2
  let J₂ := depthRemainderMass m 2
  let J₃ := depthRemainderMass m 3
  let C₂ (a : ℝ) := depthRemainder m 2 a 0
  let w₂ := ((m + 2 : ℕ) : ℝ) / lo
  let w₃ := ((m + 3 : ℕ) : ℝ) / lo
  let A := J₂ lo + 4 * C₂ lo + 2 * J₃ lo
  let B := w₂ * J₂ lo + 4 * (w₂ * C₂ lo) + 2 * (w₃ * J₃ lo)
  have hlo : 0 < lo := by norm_num [lo]
  have hJ₂₀ : 0 ≤ J₂ lo := (depthRemainderMass_compare hlo le_rfl m 1).1
  have hJ₃₀ : 0 ≤ J₃ lo := (depthRemainderMass_compare hlo le_rfl m 2).1
  have hC₂₀ : 0 ≤ C₂ lo := (depthRemainder_compare hlo le_rfl le_rfl m 2).1
  have hw₂ : 0 ≤ w₂ := by dsimp [w₂, lo]; positivity
  have hw₃ : 0 ≤ w₃ := by dsimp [w₃, lo]; positivity
  refine ⟨A, B, by dsimp [A]; positivity, by dsimp [B]; positivity, ?_⟩
  intro p q hp hq a b ha hb
  let M := gapDefectMass (![p, q] : Fin 2 → ℝ)
  let S := p ^ 2 + q ^ 2
  have hm := gap_defect_mass_properties 1 (![p, q] : Fin 2 → ℝ)
  have hsum : (∑ i : Fin 2, |(![p, q] : Fin 2 → ℝ) i|) = |p| + |q| := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hm.2.1 0)
  have hM : M ≤ 2 := by
    have h := hm.2.2.1
    rw [hsum] at h
    linarith
  have hS0 : 0 ≤ S := by dsimp [S]; positivity
  have hS : S ≤ 2 := by
    have hp' := (sq_le_one_iff_abs_le_one p).2 hp
    have hq' := (sq_le_one_iff_abs_le_one q).2 hq
    change p ^ 2 + q ^ 2 ≤ 2
    linarith
  have hJ₂ : 0 ≤ J₂ a ∧ J₂ a ≤ J₂ lo :=
    ⟨(depthRemainderMass_compare hlo ha.1 m 1).1,
      (depthRemainderMass_compare hlo ha.1 m 1).2.1⟩
  have hJ₃ : 0 ≤ J₃ a ∧ J₃ a ≤ J₃ lo :=
    ⟨(depthRemainderMass_compare hlo ha.1 m 2).1,
      (depthRemainderMass_compare hlo ha.1 m 2).2.1⟩
  have hC₂ : 0 ≤ C₂ a ∧ C₂ a ≤ C₂ lo :=
    ⟨(depthRemainder_compare hlo ha.1 le_rfl m 2).1,
      (depthRemainder_compare hlo ha.1 le_rfl m 2).2.1⟩
  constructor
  · change |J₂ a - (2 * M) * C₂ a + S * J₃ a| ≤ A
    refine (abs_gap_combination_le _ _ _ _ _ (by positivity) hS0).trans ?_
    rw [abs_of_nonneg hJ₂.1, abs_of_nonneg hC₂.1, abs_of_nonneg hJ₃.1]
    dsimp only [A]
    exact add_le_add (add_le_add hJ₂.2 (mul_le_mul (by linarith : 2 * M ≤ 4)
      hC₂.2 hC₂.1 (by norm_num))) (mul_le_mul hS hJ₃.2 hJ₃.1 (by norm_num))
  · have hJ₂lip : |J₂ a - J₂ b| ≤ (w₂ * J₂ lo) * |a - b| := by
      have h := depthRemainderMass_depth_lipschitz m 1 hlo ha.1 hb.1
      dsimp only at h
      convert h using 1
      dsimp [w₂, J₂]
      ring
    have hJ₃lip : |J₃ a - J₃ b| ≤ (w₃ * J₃ lo) * |a - b| := by
      have h := depthRemainderMass_depth_lipschitz m 2 hlo ha.1 hb.1
      dsimp only at h
      convert h using 1
      dsimp [w₃, J₃]
      ring
    have hC₂lip : |C₂ a - C₂ b| ≤ (w₂ * C₂ lo) * |a - b| := by
      have h := depthRemainder_depth_lipschitz m 2 hlo (le_rfl : (0 : ℝ) ≤ 0) ha.1 hb.1
      dsimp only at h
      convert h using 1
      dsimp [w₂, C₂]
      ring
    change |(J₂ a - (2 * M) * C₂ a + S * J₃ a) -
      (J₂ b - (2 * M) * C₂ b + S * J₃ b)| ≤ B * |a - b|
    rw [show (J₂ a - (2 * M) * C₂ a + S * J₃ a) -
      (J₂ b - (2 * M) * C₂ b + S * J₃ b) =
        (J₂ a - J₂ b) - (2 * M) * (C₂ a - C₂ b) + S * (J₃ a - J₃ b) by ring]
    calc
      _ ≤ |J₂ a - J₂ b| + (2 * M) * |C₂ a - C₂ b| + S * |J₃ a - J₃ b| :=
        abs_gap_combination_le _ _ _ _ _ (by positivity) hS0
      _ ≤ (w₂ * J₂ lo) * |a - b| +
          4 * ((w₂ * C₂ lo) * |a - b|) + 2 * ((w₃ * J₃ lo) * |a - b|) := by
        gcongr
        linarith
      _ = _ := by dsimp only [B]; ring


open NymanTruncatedBalanceDisplacement (limitScale limitScale_pos)
open GapAsymptotics.NymanCorrectedBalance

private noncomputable def gapBalanceCorrection (k : ℕ) (p q l y : ℝ) : ℝ :=
  y ^ (k + 2) * gapCorrection (k + 1) p q (1 - l * y)

private theorem bounded_gapBalanceCorrection (k : ℕ) :
    let c := limitScale k
    let band := Icc (c / 2) (3 * c / 2)
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      ∀ {p q l : ℝ}, |p| ≤ 1 → |q| ≤ 1 → 0 ≤ l → l ≤ 1 → l * (3 * c / 2) ≤ 1 / 2 →
      ∀ {x y : ℝ}, x ∈ band → y ∈ band →
        |gapBalanceCorrection k p q l x| ≤ A ∧
        |gapBalanceCorrection k p q l x - gapBalanceCorrection k p q l y| ≤ B * |x - y| := by
  exact bounded_rescaledGapCorrection (gapCorrection (k + 1))
    (uniform_gap_correction (k + 1)) k


open NymanTruncatedBalanceDisplacement
  (gapScale gapScale_pos gap_limits limitScale_pow truncatedBalance
    truncatedBalance_tendsto truncatedBalance_hasDerivAt balance_secant
    eventually_uniform_balance_slope)

/-- The quadratic truncation keeps the pole exactly and applies the correction at the actual depth. -/
noncomputable def quadraticGapBalance (k : ℕ) (p q l y : ℝ) : ℝ :=
  truncatedBalance k p q l y + gapNormalizer p q * gapBalanceCorrection k p q l y

private theorem eventually_uniform_gapBalanceCorrection (k : ℕ) (p q : ℝ → ℝ)
    (hq : Tendsto q (𝓝[>] 0) (𝓝 0)) (hpq : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < p t ∧ p t < q t) :
    let l := fun t => gapScale k (p t) (q t)
    let c := limitScale k
    let band := Icc (c / 2) (3 * c / 2)
    let g t := gapBalanceCorrection k (p t) (q t) (l t)
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x ∈ band, ∀ y ∈ band,
      |g t x| ≤ A ∧ |g t x - g t y| ≤ B * |x - y| := by
  exact eventually_uniform_rescaledGapCorrection (gapCorrection (k + 1))
    (uniform_gap_correction (k + 1)) k p q hq hpq

private theorem quadratic_gap_balance_on_band (k : ℕ) (p q : ℝ → ℝ)
    (hq : Tendsto q (𝓝[>] 0) (𝓝 0)) (hpq : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < p t ∧ p t < q t) :
    let l := fun t => gapScale k (p t) (q t)
    let c := limitScale k
    let band := Icc (c / 2) (3 * c / 2)
    let f t := quadraticGapBalance k (p t) (q t) (l t)
    (∀ᶠ t in 𝓝[>] (0 : ℝ), ContinuousOn (f t) band ∧ StrictMonoOn (f t) band) ∧
    (∀ v ∈ band, Tendsto (fun t => f t v) (𝓝[>] 0)
      (𝓝 (2 * v ^ (k + 2) - 4 * ((k : ℝ) + 1)))) := by
  exact corrected_gap_balance_on_band (gapCorrection (k + 1))
    (uniform_gap_correction (k + 1)) k p q hq hpq

/-- The exact-pole quadratic truncation eventually has one root in the rescaled band. -/
theorem eventually_unique_quadratic_gap_root (k : ℕ) (p q : ℝ → ℝ)
    (hq : Tendsto q (𝓝[>] 0) (𝓝 0))
    (hpq : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < p t ∧ p t < q t) :
    let c := limitScale k
    let f t := quadraticGapBalance k (p t) (q t) (gapScale k (p t) (q t))
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ y ∈ Ioo (c / 2) (3 * c / 2), f t y = 0 ∧
      ∀ z ∈ Icc (c / 2) (3 * c / 2), f t z = 0 → z = y := by
  exact eventually_unique_corrected_gap_root (gapCorrection (k + 1))
    (uniform_gap_correction (k + 1)) k p q hq hpq

open NymanTruncatedBalanceDisplacement
  (gapScale_pow balanceSlope slope_continuousAt slope_at_origin tendsto_of_nonneg_power)

private theorem quadratic_gap_root_tendsto (k : ℕ) (p q w : ℝ → ℝ)
    (hq : Tendsto q (𝓝[>] 0) (𝓝 0)) (hpq : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < p t ∧ p t < q t)
    (hw : ∀ᶠ t in 𝓝[>] (0 : ℝ), w t ∈ Icc (limitScale k / 2) (3 * limitScale k / 2) ∧
      quadraticGapBalance k (p t) (q t) (gapScale k (p t) (q t)) (w t) = 0) :
    Tendsto w (𝓝[>] 0) (𝓝 (limitScale k)) := by
  exact corrected_gap_root_tendsto (gapCorrection (k + 1))
    (uniform_gap_correction (k + 1)) k p q w hq hpq hw

/-- The signed displacement from the quadratic truncation, at the cubic gap scale. -/
theorem cubic_gap_root_displacement (k : ℕ) (p q z w : ℝ → ℝ)
    (hq : Tendsto q (𝓝[>] 0) (𝓝 0)) (hpq : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < p t ∧ p t < q t)
    (hz : ∀ᶠ t in 𝓝[>] (0 : ℝ), z t ∈ Ioo 0 (clusterDepth (q t) 1) ∧
      derivative (p t) (q t) k 1 (z t) = 0)
    (hw : ∀ᶠ t in 𝓝[>] (0 : ℝ), w t ∈ Icc (limitScale k / 2) (3 * limitScale k / 2) ∧
      quadraticGapBalance k (p t) (q t) (gapScale k (p t) (q t)) (w t) = 0) :
    let l t := gapScale k (p t) (q t)
    let N t := gapNormalizer (p t) (q t)
    let K t := cubicGapMass (![p t, q t] : Fin 2 → ℝ)
    Tendsto (fun t => (z t - l t * w t) / (l t * N t * K t)) (𝓝[>] 0)
      (𝓝 (limitScale k * depthRemainder (k + 1) 3 1 0 / (2 * ((k : ℝ) + 2)))) := by
  let c := limitScale k
  let l t := gapScale k (p t) (q t)
  let N t := gapNormalizer (p t) (q t)
  let K t := cubicGapMass (![p t, q t] : Fin 2 → ℝ)
  let y t := z t / l t
  let C := depthRemainder (k + 1) 3 1 0
  let F t := quadraticGapBalance k (p t) (q t) (l t)
  have hc : 0 < c := limitScale_pos k
  obtain ⟨e, he, hze⟩ := (hpq.and hz).exists
  have hk : Odd k := odd_of_eligible_root he.1 he.2 k hze.1 hze.2
  have hzPow := NymanVaryingEndpointThresholdScale.varying_threshold_scale k p q hq hpq hk z
    (by simpa only [clusterDepth, NymanThreeEndpointThresholdScale.derivative,
      NymanThreeEndpointThresholdScale.cluster, one_pow, one_mul] using hz)
  have hy : Tendsto y (𝓝[>] 0) (𝓝 c) := by
    apply tendsto_of_nonneg_power k
    · filter_upwards [hpq, hz] with t ht hzt
      exact div_nonneg hzt.1.1.le (gapScale_pos k ht.1 ht.2).le
    · refine hzPow.congr' ?_
      filter_upwards [hpq] with t ht
      dsimp only [y, l]
      rw [div_pow, gapScale_pow k ht.1 ht.2, gapNormalizer]
  have hF : Tendsto (fun t => F t (y t) / (N t * K t)) (𝓝[>] 0)
      (𝓝 (c ^ (k + 2) * C)) := by
    refine ((hy.pow (k + 2)).mul (cubic_gap_balance_limit k p q z hq hpq hz)).congr' ?_
    filter_upwards [hpq, hz] with t ht hzt
    have hx : l t * y t = z t := mul_div_cancel₀ _ (gapScale_pos k ht.1 ht.2).ne'
    have hpow : y t ^ (k + 2) * N t = z t ^ (k + 2) := by
      have hlPow : l t ^ (k + 2) = N t := gapScale_pow k ht.1 ht.2
      rw [← hlPow, ← mul_pow, mul_comm, hx]
    have hpole : y t ^ (k + 2) *
        (N t * (scaledPole (p t) (q t) k (1, z t) / z t ^ (k + 2))) =
        scaledPole (p t) (q t) k (1, z t) := by
      rw [← mul_assoc, hpow, mul_div_cancel₀ _ (pow_ne_zero _ hzt.1.1.ne')]
    change y t ^ (k + 2) * ((_ - _) / (N t * K t)) = F t (y t) / (N t * K t)
    rw [← mul_div_assoc, mul_sub, hpole]
    unfold F quadraticGapBalance truncatedBalance gapBalanceCorrection quadraticGapIntegral
    rw [hx]
    congr 1
    ring
  have hquot := corrected_gap_displacement (gapCorrection (k + 1))
    (uniform_gap_correction (k + 1)) k p q y w (fun t => N t * K t) (c ^ (k + 2) * C)
    hq hpq hy hw hF
  have hconst : c ^ (k + 2) * C / (2 * ((k : ℝ) + 2) * c ^ (k + 1)) =
      c * C / (2 * ((k : ℝ) + 2)) := by
    rw [show k + 2 = (k + 1) + 1 by omega, pow_succ]
    field_simp [hc.ne']
  rw [show limitScale k = c from rfl, hconst] at hquot
  refine hquot.congr' ?_
  filter_upwards [hpq] with t ht
  have hl0 : l t ≠ 0 := (gapScale_pos k ht.1 ht.2).ne'
  have hscale : l t * (y t - w t) = z t - l t * w t := by
    rw [mul_sub, mul_div_cancel₀ _ hl0]
  change (y t - w t) / (N t * K t) = _
  rw [← hscale, mul_assoc (l t), mul_div_mul_left _ _ hl0]

end D5.S3.Analytic.ShiftedXiPoisson.NymanCubicRootDisplacement
