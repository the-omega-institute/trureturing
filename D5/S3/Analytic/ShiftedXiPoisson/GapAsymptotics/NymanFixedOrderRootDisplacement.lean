/- GID: D5/S3/Analytic/ShiftedXiPoisson/GapAsymptotics/NymanFixedOrderRootDisplacement
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/GapAsymptotics/NymanFixedOrderRootDisplacement
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Transfer finite integral truncations to the signed three-node root displacement. -/

import D5.S3.Analytic.ShiftedXiPoisson.NymanHigherGapCorrections
import D5.S3.Analytic.ShiftedXiPoisson.NymanQuantitativeGapError
import D5.S3.Analytic.ShiftedXiPoisson.NymanDepthRemainderComparison
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import D5.S3.Analytic.ShiftedXiPoisson.GapAsymptotics.NymanCorrectedBalance
import D5.S3.Analytic.ShiftedXiPoisson.NymanCubicRootDisplacement

/-! Finite Nyman truncations and their root displacement at each fixed order. -/

set_option autoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.GapAsymptotics.NymanFixedOrderRootDisplacement

open Filter Set MeasureTheory
open scoped Topology
open D5.S3.Analytic.ShiftedXiPoisson
open NymanHigherGapCorrections NymanQuantitativeGapError
open NymanMultipleGapCompensation (nodeFactor)

private theorem gapRemainder_tendsto (r : ℕ) (p q : ℝ) :
    Tendsto (gapRemainder r 1 (![p,q] : Fin 2 → ℝ)) atTop
      (𝓝 (gapMoment r 1 (![p,q] : Fin 2 → ℝ))) := by
  let gaps : Fin 2 → ℝ := ![p,q]
  let h := gapMoment r 1 gaps
  let H := gapRemainder r 1 gaps
  have hinv : Tendsto (fun u : ℝ => u⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have htop : Tendsto (fun u : ℝ => h - gapMoment (r+1) 1 gaps / u^2) atTop (𝓝 h) := by
    simpa only [div_eq_mul_inv, inv_pow, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero] using
      tendsto_const_nhds.sub ((hinv.pow 2).const_mul (gapMoment (r+1) 1 gaps))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' htop tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    have hb := (gapRemainder_bounds (r+1) 1 gaps hu).2
    have hadj := gapRemainder_adjacent r 1 gaps hu
    rw [← hadj] at hb
    have hle : gapMoment r 1 gaps - gapRemainder r 1 gaps u ≤
        gapMoment (r+1) 1 gaps / u^2 :=
      (le_div_iff₀ (pow_pos hu 2)).2 ((mul_comm _ _).trans_le hb)
    dsimp [h]
    linarith
  · exact (eventually_gt_atTop (0 : ℝ)).mono fun _ hu => (gapRemainder_bounds r 1 gaps hu).2

private theorem complementCauchy_tendsto (a : ℝ) :
    Tendsto (fun u : ℝ => 1 - cauchyTail a u) atTop (𝓝 1) := by
  have hd : Tendsto (fun u : ℝ => u ^ 2 + a ^ 2) atTop atTop :=
    tendsto_atTop_mono (fun u => le_add_of_nonneg_right (sq_nonneg a)) (tendsto_pow_atTop (by decide))
  simpa only [sub_zero, cauchyTail] using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hd)

private theorem pairRemainder_formula {p q : ℝ} (hp : 0 ≤ p) (hpq : p < q) (r : ℕ) :
    ∀ u > 0, gapRemainder r 1 (![p,q] : Fin 2 → ℝ) u =
      (q ^ (2*r+2) * (1 - cauchyTail q u) - p ^ (2*r+2) * (1 - cauchyTail p u)) /
        (q ^ 2 - p ^ 2) := by
  let gaps : Fin 2 → ℝ := ![p,q]
  have hden : 0 < q^2-p^2 := sub_pos.mpr (pow_lt_pow_left₀ hpq hp (by decide))
  induction r with
  | zero =>
      intro u hu
      rw [gapRemainder_zero 1 gaps hu]
      change nodeFactor gaps u = _
      have hpden : 0 < u^2 + p^2 := by positivity
      have hqden : 0 < u^2 + q^2 := by positivity
      simp only [gaps, Fin.prod_univ_two, nodeFactor, Matrix.cons_val_zero,
        Matrix.cons_val_one, Nat.mul_zero, zero_add, cauchyTail]
      field_simp [hpden.ne', hqden.ne', hden.ne']
      ring
  | succ r mind =>
      have hformula : Tendsto (gapRemainder r 1 gaps) atTop
          (𝓝 ((q ^ (2*r+2) - p ^ (2*r+2)) / (q ^ 2 - p ^ 2))) := by
        have h := (((complementCauchy_tendsto q).const_mul (q ^ (2*r+2))).sub
          ((complementCauchy_tendsto p).const_mul (p ^ (2*r+2)))).div_const (q^2-p^2)
        simp only [mul_one] at h
        exact h.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun u hu => (mind u hu).symm)
      have hmoment := tendsto_nhds_unique (gapRemainder_tendsto r p q) hformula
      intro u hu
      rw [← gapRemainder_adjacent r 1 gaps hu, hmoment, mind u hu]
      have hpden : 0 < u^2 + p^2 := by positivity
      have hqden : 0 < u^2 + q^2 := by positivity
      have he : 2 * (r + 1) + 2 = (2 * r + 2) + 2 := by omega
      rw [he, pow_add, pow_add]
      simp only [cauchyTail]
      field_simp [hpden.ne', hqden.ne', hden.ne']
      ring

/-- The normalized integer moment is a two-point divided difference. -/
theorem pairMoment_formula {p q : ℝ} (hp : 0 ≤ p) (hpq : p < q) (r : ℕ) :
    gapMoment r 1 (![p,q] : Fin 2 → ℝ) =
      (q ^ (2*r+2) - p ^ (2*r+2)) / (q^2-p^2) := by
  have h := (((complementCauchy_tendsto q).const_mul (q ^ (2*r+2))).sub
      ((complementCauchy_tendsto p).const_mul (p ^ (2*r+2)))).div_const (q^2-p^2)
  simp only [mul_one] at h
  exact tendsto_nhds_unique (gapRemainder_tendsto r p q)
    (h.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun u hu =>
      (pairRemainder_formula hp hpq r u hu).symm))

/-- The signed Cauchy-tail deficit integrates to the next divided difference. -/
theorem pairHalfIntegerMass_formula {p q : ℝ} (hp : 0 ≤ p) (hpq : p < q) (r : ℕ) :
    gapHalfIntegerMass r 1 (![p,q] : Fin 2 → ℝ) =
      2 * (q ^ (2*r+3) - p ^ (2*r+3)) / (q^2-p^2) := by
  have hq := hp.trans_lt hpq
  have hden : 0 < q^2-p^2 := sub_pos.mpr (pow_lt_pow_left₀ hpq hp (by decide))
  have hpoint (u : ℝ) (hu : u ∈ Ioi (0 : ℝ)) :
      gapMoment r 1 (![p,q] : Fin 2 → ℝ) - gapRemainder r 1 (![p,q] : Fin 2 → ℝ) u =
        (q ^ (2*r+2) * cauchyTail q u - p ^ (2*r+2) * cauchyTail p u) / (q^2-p^2) := by
    rw [pairMoment_formula hp hpq r, pairRemainder_formula hp hpq r u hu, ← sub_div]
    congr 1
    ring
  have hpint := ((cauchyTail_integrable p).const_mul (p ^ (2*r+2))).integrableOn (s := Ioi 0)
  have hqint := ((cauchyTail_integrable q).const_mul (q ^ (2*r+2))).integrableOn (s := Ioi 0)
  change (4 / Real.pi) * (∫ u in Ioi (0 : ℝ),
      gapMoment r 1 (![p,q] : Fin 2 → ℝ) - gapRemainder r 1 (![p,q] : Fin 2 → ℝ) u) = _
  rw [setIntegral_congr_fun measurableSet_Ioi hpoint, integral_div,
    integral_sub hqint hpint, integral_const_mul, integral_const_mul,
    cauchyTail_mass, cauchyTail_mass, abs_of_nonneg hp, abs_of_pos hq]
  rw [show 2*r+3 = (2*r+2)+1 by omega, pow_succ, pow_succ]
  field_simp [Real.pi_ne_zero, hden.ne']
  ring

private theorem twoGapPowerRatio (n : ℕ) (hn : 0 < n) {p q : ℝ} (hp : 0 ≤ p) (hpq : p < q) :
    2 * (q ^ (n + 1) - p ^ (n + 1)) / (q ^ n - p ^ n) ≤ 2 * (n + 1 : ℕ) / n * q := by
  have hf (x : ℝ) : HasDerivAt (fun s : ℝ => s ^ (n + 1))
      (((n + 1 : ℕ) : ℝ) * x ^ n) x := by
    simpa using hasDerivAt_pow (n + 1) x
  obtain ⟨w, hw, h⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
    (fun x : ℝ => x ^ (n + 1)) (fun x => ((n + 1 : ℕ) : ℝ) * x ^ n)
    hpq (continuous_id.pow _).continuousOn (fun x _ => hf x)
    (fun x : ℝ => x ^ n) (fun x => (n : ℝ) * x ^ (n - 1))
    (continuous_id.pow _).continuousOn (fun x _ => hasDerivAt_pow n x)
  have hd : 0 < q ^ n - p ^ n := sub_pos.mpr (pow_lt_pow_left₀ hpq hp hn.ne')
  have hw0 : 0 < w := hp.trans_lt hw.1
  have hw' : w ^ n = w ^ (n - 1) * w := by
    rw [← pow_succ, Nat.sub_add_cancel hn]
  rw [hw'] at h
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn
  have hcancel : (q ^ n - p ^ n) * (((n + 1 : ℕ) : ℝ) * w) =
      (q ^ (n + 1) - p ^ (n + 1)) * (n : ℝ) := by
    apply mul_right_cancel₀ (pow_pos hw0 (n - 1)).ne'
    linear_combination h
  calc
    _ = 2 * (n + 1 : ℕ) / n * w := by
      rw [div_mul_eq_mul_div]
      apply (div_eq_div_iff hd.ne' hn0.ne').2
      calc
        (2 * (q ^ (n + 1) - p ^ (n + 1))) * (n : ℝ) =
            2 * ((q ^ (n + 1) - p ^ (n + 1)) * (n : ℝ)) := by ring
        _ = 2 * ((q ^ n - p ^ n) * (((n + 1 : ℕ) : ℝ) * w)) := by rw [hcancel]
        _ = (2 * ((n + 1 : ℕ) : ℝ) * w) * (q ^ n - p ^ n) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hw.2.le (by positivity)

open NymanFiniteGapMovingDepth (depthRemainder depthRemainderMass)
open NymanDepthRemainderComparison (depthRemainder_compare depthRemainderMass_compare)

private noncomputable def partialGapCorrection (m r : ℕ) (p q a : ℝ) : ℝ :=
  let gaps : Fin 2 → ℝ := ![p,q]
  ∑ j ∈ Finset.range r, (gapMoment j 1 gaps * depthRemainderMass m (j+2) a -
    depthRemainder m (j+2) a 0 * gapHalfIntegerMass j 1 gaps)

private theorem partialGapCorrection_eq (m r : ℕ) {p q a : ℝ} (ha : 0 < a) :
    let gaps : Fin 2 → ℝ := ![p,q]
    partialGapCorrection m r p q a + higherRemainderMass m r 1 a gaps =
      higherRemainderMass m 0 1 a gaps := by
  dsimp only
  let gaps : Fin 2 → ℝ := ![p,q]
  induction r with
  | zero => simp [partialGapCorrection]
  | succ r ih =>
      have h := higherRemainderMass_recurrence m r 1 ha gaps
      have hj : 1 + r + 1 = r + 2 := by omega
      rw [hj] at h
      unfold partialGapCorrection at *
      rw [Finset.sum_range_succ]
      change (_ + _) + higherRemainderMass m (r+1) 1 a gaps =
        higherRemainderMass m 0 1 a gaps
      rw [add_assoc, ← h, ih]

/-- Coalescing squared gaps permit a uniform bound at each fixed order. -/
theorem pairResidual_bound (m r : ℕ) (hr : 0 < r) {p q a : ℝ}
    (ha : 0 < a) (hp : 0 ≤ p) (hpq : p < q) :
    let gaps : Fin 2 → ℝ := ![p,q]
    let h := gapMoment r 1 gaps
    let A := higherRemainderMass m r 1 a gaps
    let C := depthRemainder m (r+2) a 0
    let J := depthRemainderMass m (r+2) a
    0 ≤ J - A/h ∧ J - A/h ≤ C * (2 * ((2*r+3 : ℕ) : ℝ) / (2*r+2 : ℕ) * q) := by
  dsimp only
  let gaps : Fin 2 → ℝ := ![p,q]
  let h := gapMoment r 1 gaps
  let A := higherRemainderMass m r 1 a gaps
  let C := depthRemainder m (r+2) a 0
  let J := depthRemainderMass m (r+2) a
  let K := gapHalfIntegerMass r 1 gaps
  have hpow : 0 < q ^ (2*r+2) - p ^ (2*r+2) :=
    sub_pos.mpr (pow_lt_pow_left₀ hpq hp (by omega))
  have hden : 0 < q^2-p^2 := sub_pos.mpr (pow_lt_pow_left₀ hpq hp (by decide))
  have hh : 0 < h := by
    rw [show h = (q ^ (2*r+2) - p ^ (2*r+2))/(q^2-p^2) from pairMoment_formula hp hpq r]
    exact div_pos hpow hden
  have hC : 0 ≤ C := (depthRemainder_compare ha le_rfl le_rfl m (r+2)).1
  have hk : K/h ≤ 2 * ((2*r+3 : ℕ) : ℝ) / (2*r+2 : ℕ) * q := by
    dsimp [K,h]
    rw [pairHalfIntegerMass_formula hp hpq r, pairMoment_formula hp hpq r,
      div_div_div_cancel_right₀ hden.ne']
    exact twoGapPowerRatio (2*r+2) (by omega) hp hpq
  have hrec := (higher_gap_recurrence m 1 ha gaps).2
  have hA : A ≤ h * J := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
    have hindex : 1 + (j + 1) + 1 = (j + 1) + 2 := by omega
    have hb := (hrec j).2.2
    rw [hindex] at hb
    exact hb
  have hre := higherRemainderMass_recurrence m r 1 ha gaps
  rw [show 1 + r + 1 = r + 2 by omega] at hre
  change A = h*J-C*K+higherRemainderMass m (r+1) 1 a gaps at hre
  have he : h*J-A ≤ C*K := by linarith [(hrec r).2.1]
  change 0 ≤ J-A/h ∧ J-A/h ≤ _
  rw [show J-A/h = (h*J-A)/h by field_simp [hh.ne']]
  exact ⟨div_nonneg (sub_nonneg.mpr hA) hh.le,
    ((div_le_div_of_nonneg_right he hh.le).trans_eq (mul_div_assoc C K h)).trans
      (mul_le_mul_of_nonneg_left hk hC)⟩


private theorem pairMoment_bounded {p q : ℝ} (hp : 0 ≤ p) (hpq : p < q)
    (hq : q ≤ 1) (r : ℕ) :
    0 ≤ gapMoment r 1 (![p,q] : Fin 2 → ℝ) ∧
      gapMoment r 1 (![p,q] : Fin 2 → ℝ) ≤ (r+1 : ℕ) := by
  rw [pairMoment_formula hp hpq r]
  have hden : 0 < q^2-p^2 := sub_pos.mpr (pow_lt_pow_left₀ hpq hp (by decide))
  rw [show 2*r+2 = 2*(r+1) by omega, pow_mul, pow_mul, ← geom_sum₂_mul (q^2) (p^2)]
  rw [mul_div_cancel_right₀ _ hden.ne']
  constructor
  · exact Finset.sum_nonneg fun i _ => by positivity
  · calc
      _ ≤ ∑ _i ∈ Finset.range (r+1), (1:ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        have hq2 : q ^ 2 ≤ 1 := by nlinarith [hp.trans hpq.le]
        have hp2 : p ^ 2 ≤ 1 := by nlinarith [hpq.le.trans hq]
        have hx : (q^2)^i ≤ 1 := pow_le_one₀ (sq_nonneg q) hq2
        have hy : (p^2)^(r+1-1-i) ≤ 1 := pow_le_one₀ (sq_nonneg p) hp2
        exact (mul_le_mul_of_nonneg_right hx (by positivity)).trans
          (by simpa only [one_mul] using hy)
      _ = _ := by simp

private theorem pairCoefficients_bounded {p q : ℝ} (hp : 0 ≤ p) (hpq : p < q)
    (hq : q ≤ 1) (r : ℕ) :
    |gapMoment r 1 (![p,q] : Fin 2 → ℝ)| ≤ (r+1 : ℕ) ∧
      |gapHalfIntegerMass r 1 (![p,q] : Fin 2 → ℝ)| ≤ (2*r+3 : ℕ) := by
  obtain ⟨hm0, hm⟩ := pairMoment_bounded hp hpq hq r
  let M := gapMoment r 1 (![p,q] : Fin 2 → ℝ)
  let K := gapHalfIntegerMass r 1 (![p,q] : Fin 2 → ℝ)
  have hden : 0 < q^2-p^2 := sub_pos.mpr (pow_lt_pow_left₀ hpq hp (by decide))
  have hl : 0 < q^(2*r+2)-p^(2*r+2) := sub_pos.mpr (pow_lt_pow_left₀ hpq hp (by omega))
  have hM : 0 < M := by
    dsimp [M]
    rw [pairMoment_formula hp hpq r]
    exact div_pos hl hden
  have hK : 0 ≤ K := by
    dsimp [K]
    rw [pairHalfIntegerMass_formula hp hpq r]
    exact div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr
      (pow_le_pow_left₀ hp hpq.le _))) hden.le
  change |M| ≤ _ ∧ |K| ≤ _
  rw [abs_of_nonneg hm0, abs_of_nonneg hK]
  refine ⟨hm, ?_⟩
  have hbound : K/M ≤ 2 * ((2*r+3 : ℕ) : ℝ) / (2*r+2 : ℕ) * q := by
    dsimp [K,M]
    rw [pairHalfIntegerMass_formula hp hpq r, pairMoment_formula hp hpq r,
      div_div_div_cancel_right₀ hden.ne']
    exact twoGapPowerRatio (2*r+2) (by omega) hp hpq
  have hrel := (div_le_iff₀ hM).1 hbound
  calc
    K ≤ _ := hrel
    _ ≤ (2 * ((2*r+3 : ℕ) : ℝ) / (2*r+2 : ℕ)) * 1 * ((r+1 : ℕ) : ℝ) := by
      gcongr
    _ = _ := by
      have hh : (0 : ℝ) < (r : ℝ)+1 := by positivity
      push_cast
      field_simp

open GapAsymptotics.NymanCorrectedBalance (HasUniformGapCorrectionBound)
open NymanDepthRemainderComparison
  (depthRemainder_depth_lipschitz depthRemainderMass_depth_lipschitz)

private noncomputable def orderedGapCorrection (m r : ℕ) (p q a : ℝ) : ℝ :=
  if 0 ≤ p ∧ p < q then partialGapCorrection m r p q a else 0

private theorem uniform_partialGapCorrection (m r : ℕ) :
    HasUniformGapCorrectionBound (orderedGapCorrection m r) := by
  let lo : ℝ := 1 / 2
  let mass (j : ℕ) := depthRemainderMass m (j+2)
  let coefficient (j : ℕ) (a : ℝ) := depthRemainder m (j+2) a 0
  let weight (j : ℕ) : ℝ := ((m+j+2 : ℕ) : ℝ) / lo
  let bound (j : ℕ) : ℝ :=
    ((j+1 : ℕ) : ℝ) * mass j lo + ((2*j+3 : ℕ) : ℝ) * coefficient j lo
  have hlo : 0 < lo := by norm_num [lo]
  have hm₀ (j : ℕ) : 0 ≤ mass j lo := by
    simpa only [mass, Nat.add_assoc] using (depthRemainderMass_compare hlo le_rfl m (j+1)).1
  have hc₀ (j : ℕ) : 0 ≤ coefficient j lo :=
    (depthRemainder_compare hlo le_rfl le_rfl m (j+2)).1
  have hb₀ (j : ℕ) : 0 ≤ bound j := by
    dsimp only [bound]
    exact add_nonneg (mul_nonneg (by positivity) (hm₀ j))
      (mul_nonneg (by positivity) (hc₀ j))
  have hw₀ (j : ℕ) : 0 ≤ weight j := by dsimp [weight]; positivity
  have hA : 0 ≤ ∑ j ∈ Finset.range r, bound j := Finset.sum_nonneg fun j _ => hb₀ j
  have hB : 0 ≤ ∑ j ∈ Finset.range r, weight j * bound j :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hw₀ j) (hb₀ j)
  refine ⟨_, _, hA, hB, ?_⟩
  intro p q _ hq a b ha hb
  by_cases hg : 0 ≤ p ∧ p < q
  · have hq1 := (abs_le.mp hq).2
    let gaps : Fin 2 → ℝ := ![p,q]
    let term (j : ℕ) (x : ℝ) :=
      gapMoment j 1 gaps * mass j x - coefficient j x * gapHalfIntegerMass j 1 gaps
    have hterm (j : ℕ) : |term j a| ≤ bound j := by
      obtain ⟨hM, hK⟩ := pairCoefficients_bounded hg.1 hg.2 hq1 j
      have hma := depthRemainderMass_compare hlo ha.1 m (j+1)
      have hca := depthRemainder_compare hlo ha.1 le_rfl m (j+2)
      change |gapMoment j 1 gaps * mass j a - coefficient j a * gapHalfIntegerMass j 1 gaps| ≤ bound j
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hma.1, abs_of_nonneg hca.1, mul_comm (coefficient j a)]
      unfold bound
      exact add_le_add (mul_le_mul hM hma.2.1 hma.1 (by positivity))
        (mul_le_mul hK hca.2.1 hca.1 (by positivity))
    have hdiff (j : ℕ) : |term j a - term j b| ≤ (weight j * bound j) * |a-b| := by
      obtain ⟨hM, hK⟩ := pairCoefficients_bounded hg.1 hg.2 hq1 j
      have hma : |mass j a - mass j b| ≤ (weight j * mass j lo) * |a-b| := by
        have hh := depthRemainderMass_depth_lipschitz m (j+1) hlo ha.1 hb.1
        dsimp only at hh
        simpa only [mass, weight, Nat.add_assoc, div_mul_eq_mul_div] using hh
      have hca : |coefficient j a - coefficient j b| ≤
          (weight j * coefficient j lo) * |a-b| := by
        have hh := depthRemainder_depth_lipschitz m (j+2) hlo
          (le_rfl : (0 : ℝ) ≤ 0) ha.1 hb.1
        dsimp only at hh
        simpa only [coefficient, weight, Nat.add_assoc, div_mul_eq_mul_div] using hh
      rw [show term j a - term j b = gapMoment j 1 gaps * (mass j a - mass j b) -
        gapHalfIntegerMass j 1 gaps * (coefficient j a - coefficient j b) by dsimp [term]; ring]
      calc
        _ ≤ |gapMoment j 1 gaps| * |mass j a - mass j b| +
            |gapHalfIntegerMass j 1 gaps| * |coefficient j a - coefficient j b| := by
          simpa only [abs_mul] using abs_sub
            (gapMoment j 1 gaps * (mass j a - mass j b))
            (gapHalfIntegerMass j 1 gaps * (coefficient j a - coefficient j b))
        _ ≤ ((j+1 : ℕ) : ℝ) * ((weight j * mass j lo) * |a-b|) +
            ((2*j+3 : ℕ) : ℝ) * ((weight j * coefficient j lo) * |a-b|) :=
          add_le_add (mul_le_mul hM hma (abs_nonneg _) (by positivity))
            (mul_le_mul hK hca (abs_nonneg _) (by positivity))
        _ = _ := by unfold bound; ring
    simp only [orderedGapCorrection, hg]
    change |∑ j ∈ Finset.range r, term j a| ≤ _ ∧
      |(∑ j ∈ Finset.range r, term j a) - (∑ j ∈ Finset.range r, term j b)| ≤ _
    refine ⟨(Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hterm j), ?_⟩
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hdiff j)
  · simp only [orderedGapCorrection, hg, ite_false, sub_self, abs_zero]
    exact ⟨hA, mul_nonneg hB (abs_nonneg _)⟩

open NymanTruncatedBalanceDisplacement
open GapAsymptotics.NymanCorrectedBalance
open NymanThreeEndpointThresholdScale (clusterDepth derivative scaledIntegral scaledPole scaled_balance)
open NymanVaryingEndpointThresholdCorrection (odd_of_eligible_root root_tendsto_zero)

private theorem pairResidual_tendsto {ι : Type*} {l : Filter ι} (m r : ℕ) (hr : 0 < r)
    (p q a : ι → ℝ) {a₀ : ℝ} (ha₀ : 0 < a₀) (ha : Tendsto a l (𝓝 a₀))
    (hq : Tendsto q l (𝓝 0)) (hpq : ∀ᶠ t in l, 0 ≤ p t ∧ p t < q t) :
    Tendsto (fun t => higherRemainderMass m r 1 (a t) (![p t,q t] : Fin 2 → ℝ) /
      gapMoment r 1 (![p t,q t] : Fin 2 → ℝ)) l (𝓝 (depthRemainderMass m (r+2) a₀)) := by
  let lo := a₀ / 2
  let J := depthRemainderMass m (r+2)
  let C (x : ℝ) := depthRemainder m (r+2) x 0
  let L : ℝ := ((m + r + 2 : ℕ) : ℝ) * J lo / lo
  let E t := J (a t) - higherRemainderMass m r 1 (a t) (![p t,q t] : Fin 2 → ℝ) /
    gapMoment r 1 (![p t,q t] : Fin 2 → ℝ)
  let M : ℝ := 2 * ((2*r+3 : ℕ) : ℝ) / (2*r+2 : ℕ)
  have hlo : 0 < lo := by dsimp [lo]; positivity
  have ha₀' : lo ≤ a₀ := by dsimp [lo]; linarith
  have hea : ∀ᶠ t in l, lo ≤ a t :=
    (ha.eventually (Ioi_mem_nhds (show lo < a₀ by dsimp [lo]; linarith))).mono
      fun _ ht => le_of_lt ht
  have hdiff : Tendsto (fun t => a t - a₀) l (𝓝 0) := by
    simpa only [sub_self] using ha.sub (tendsto_const_nhds (x := a₀))
  have hL : Tendsto (fun t => L * |a t - a₀|) l (𝓝 0) := by
    simpa only [abs_zero, mul_zero] using hdiff.abs.const_mul L
  have hJdiff : Tendsto (fun t => J (a t) - J a₀) l (𝓝 0) := by
    apply squeeze_zero_norm' ?_ hL
    filter_upwards [hea] with t ht
    rw [Real.norm_eq_abs]
    have h := depthRemainderMass_depth_lipschitz m (r+1) hlo ht ha₀'
    simpa only [J,L, Nat.add_assoc] using h
  have hJ : Tendsto (fun t => J (a t)) l (𝓝 (J a₀)) := by
    simpa only [sub_add_cancel, zero_add] using hJdiff.add (tendsto_const_nhds (x := J a₀))
  have hMq : Tendsto (fun t => C lo * M * q t) l (𝓝 0) := by
    simpa only [mul_zero] using hq.const_mul (C lo * M)
  have hbound : ∀ᶠ t in l, 0 ≤ E t ∧ E t ≤ C lo * M * q t := by
    filter_upwards [hea, hpq] with t hat hpt
    have he := pairResidual_bound m r hr (hlo.trans_le hat) hpt.1 hpt.2
    refine ⟨he.1, he.2.trans ?_⟩
    have hc := (depthRemainder_compare hlo hat le_rfl m (r+2)).2.1
    rw [mul_assoc]
    have hM : 0 ≤ M := by dsimp [M]; positivity
    exact mul_le_mul_of_nonneg_right hc (mul_nonneg hM (hpt.1.trans hpt.2.le))
  have hE := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hMq
    (hbound.mono fun _ ht => ht.1) (hbound.mono fun _ ht => ht.2)
  exact (by
    simpa only [sub_zero, E, sub_sub_cancel] using hJ.sub hE)

private noncomputable def higherTruncatedIntegral (k r : ℕ) (p q x : ℝ) : ℝ :=
  truncatedIntegral (k+1) (p*q) x + gapNormalizer p q * orderedGapCorrection (k+1) r p q (1-x)

private theorem higher_truncated_integral_exact (k r : ℕ) {p q x : ℝ}
    (hp : 0 < p) (hpq : p < q) (hx : x ≤ 1/2) :
    higherTruncatedIntegral k r p q x - gapNormalizer p q * scaledIntegral p q k (1,x) =
      -(gapNormalizer p q * higherRemainderMass (k+1) r 1 (1-x) (![p,q] : Fin 2 → ℝ)) := by
  have ha : 0 < 1-x := by linarith
  let gaps : Fin 2 → ℝ := ![p,q]
  let N := gapNormalizer p q
  have hN : N ≠ 0 :=
    (mul_pos (mul_pos hp (hp.trans hpq)) (add_pos hp (hp.trans hpq))).ne'
  have hI := (div_eq_iff hN).mp (NymanCubicRootDisplacement.centered_integral_eq k hp hpq hx)
  have hA := partialGapCorrection_eq (k+1) r (p := p) (q := q) ha
  dsimp only at hA
  rw [(higher_gap_recurrence (k+1) 1 ha gaps).1] at hA
  unfold higherTruncatedIntegral orderedGapCorrection
  rw [ite_eq_left ⟨hp.le, hpq⟩]
  linear_combination -hI + N * hA


noncomputable def higherTruncatedBalance (k r : ℕ) (p q l y : ℝ) : ℝ :=
  correctedGapBalance (orderedGapCorrection (k+1) r) k p q l y

/-- The finite truncation eventually has one root on the rescaled band. -/
theorem eventually_unique_higher_truncated_gap_root (k r : ℕ) (p q : ℝ → ℝ)
    (hq : Tendsto q (𝓝[>] 0) (𝓝 0)) (hpq : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < p t ∧ p t < q t) :
    let c := limitScale k
    let f t := higherTruncatedBalance k r (p t) (q t) (gapScale k (p t) (q t))
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ y ∈ Ioo (c/2) (3*c/2), f t y = 0 ∧
      ∀ w ∈ Icc (c/2) (3*c/2), f t w = 0 → w = y :=
  eventually_unique_corrected_gap_root (orderedGapCorrection (k+1) r)
    (uniform_partialGapCorrection (k+1) r) k p q hq hpq

/-- The finite truncation has a signed displacement from each eligible actual zero. -/
theorem higher_gap_root_displacement (k r : ℕ) (hr : 0 < r) (p q z w : ℝ → ℝ)
    (hq : Tendsto q (𝓝[>] 0) (𝓝 0)) (hpq : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < p t ∧ p t < q t)
    (hz : ∀ᶠ t in 𝓝[>] (0 : ℝ), z t ∈ Ioo 0 (clusterDepth (q t) 1) ∧
      derivative (p t) (q t) k 1 (z t) = 0)
    (hw : ∀ᶠ t in 𝓝[>] (0 : ℝ), w t ∈ Icc (limitScale k / 2) (3 * limitScale k / 2) ∧
      higherTruncatedBalance k r (p t) (q t) (gapScale k (p t) (q t)) (w t) = 0) :
    let l t := gapScale k (p t) (q t)
    let N t := gapNormalizer (p t) (q t)
    let H t := gapMoment r 1 (![p t,q t] : Fin 2 → ℝ)
    Tendsto (fun t => (z t - l t * w t) / (l t * N t * H t)) (𝓝[>] 0)
      (𝓝 (limitScale k * (-depthRemainderMass (k+1) (r+2) 1) / (2*((k : ℝ)+2)))) := by
  let c := limitScale k
  let l t := gapScale k (p t) (q t)
  let N t := gapNormalizer (p t) (q t)
  let H t := gapMoment r 1 (![p t,q t] : Fin 2 → ℝ)
  let y t := z t / l t
  let C := -depthRemainderMass (k+1) (r+2) 1
  let F t := higherTruncatedBalance k r (p t) (q t) (l t)
  obtain ⟨e, he, hze⟩ := (hpq.and hz).exists
  have hk : Odd k := odd_of_eligible_root he.1 he.2 k hze.1 hze.2
  have hz0 := root_tendsto_zero k hk p q z hq hpq hz
  have hdepth : Tendsto (fun t => 1-z t) (𝓝[>] 0) (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1:ℝ))).sub hz0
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
  have hA := pairResidual_tendsto (k+1) r hr p q (fun t => 1-z t) (by norm_num)
    hdepth hq (hpq.mono fun _ ht => ⟨ht.1.le, ht.2⟩)
  have hF : Tendsto (fun t => F t (y t) / (N t * H t)) (𝓝[>] 0)
      (𝓝 (c ^ (k+2) * C)) := by
    refine ((hy.pow (k+2)).mul hA.neg).congr' ?_
    have hsmall := hz0.eventually (Iio_mem_nhds (by norm_num : (0:ℝ) < 1/2))
    filter_upwards [hpq, hz, hsmall] with t ht hzt hxt
    have hq0 := ht.1.trans ht.2
    have hN : N t ≠ 0 := (mul_pos (mul_pos ht.1 hq0) (add_pos ht.1 hq0)).ne'
    have hx : l t * y t = z t := mul_div_cancel₀ _ (gapScale_pos k ht.1 ht.2).ne'
    have hpow : y t ^ (k+2) * N t = z t ^ (k+2) := by
      have hlPow : l t ^ (k+2) = N t := gapScale_pow k ht.1 ht.2
      rw [← hlPow, ← mul_pow, mul_comm, hx]
    have hbal := scaled_balance ht.1 ht.2 zero_lt_one k hk hzt.1
    simp only [hzt.2, one_pow, one_mul, mul_zero] at hbal
    have hfac : (k.factorial : ℝ) ≠ 0 := by positivity
    have hread := sub_eq_zero.mp ((mul_eq_zero.mp hbal.symm).resolve_left hfac)
    have hrewrite : F t (y t) = y t^(k+2) *
        (higherTruncatedIntegral k r (p t) (q t) (z t) -
          N t * scaledIntegral (p t) (q t) k (1,z t)) := by
      rw [mul_sub, ← mul_assoc, hpow, ← hread]
      unfold F higherTruncatedBalance correctedGapBalance rescaledGapCorrection
        truncatedBalance higherTruncatedIntegral
      rw [hx]
      ring
    rw [hrewrite, higher_truncated_integral_exact k r ht.1 ht.2 hxt.le]
    change y t^(k+2) * (-(higherRemainderMass (k+1) r 1 (1-z t)
      (![p t,q t] : Fin 2 → ℝ) / H t)) = _
    rw [← neg_div, ← mul_div_assoc, mul_neg, neg_div, mul_neg, neg_div]
    apply congrArg Neg.neg
    rw [← mul_assoc, mul_comm (y t^(k+2)) (gapNormalizer (p t) (q t)),
      mul_assoc (gapNormalizer (p t) (q t))]
    exact (mul_div_mul_left _ _ hN).symm
  have hquot := corrected_gap_displacement (orderedGapCorrection (k+1) r)
    (uniform_partialGapCorrection (k+1) r) k p q y w (fun t => N t * H t) (c^(k+2)*C)
    hq hpq hy hw hF
  have hc : 0 < c := limitScale_pos k
  have hconst : c ^ (k+2) * C / (2*((k : ℝ)+2)*c^(k+1)) =
      c*C/(2*((k : ℝ)+2)) := by
    rw [show k+2 = (k+1)+1 by omega, pow_succ]
    field_simp [hc.ne']
  rw [show limitScale k = c from rfl, hconst] at hquot
  refine hquot.congr' ?_
  filter_upwards [hpq] with t ht
  have hl0 : l t ≠ 0 := (gapScale_pos k ht.1 ht.2).ne'
  have hscale : l t * (y t - w t) = z t - l t*w t := by
    rw [mul_sub, mul_div_cancel₀ _ hl0]
  change (y t-w t)/(N t*H t) = _
  rw [← hscale, mul_assoc (l t), mul_div_mul_left _ _ hl0]

end D5.S3.Analytic.ShiftedXiPoisson.GapAsymptotics.NymanFixedOrderRootDisplacement
