/- GID: D5/S3/Analytic/ShiftedXiPoisson/MultiplicityFixedMean
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/MultiplicityFixedMean
   mirror-E: none(waiver:analytic-stability-estimate-without-executable-mirror)
   anchors: [mathlib/module/Mathlib.Algebra.Ring.GeomSum]
   utility: none
   digest: Classify the attainable first moments under the multiplicity moment constraint. -/

import D5.S3.Analytic.ShiftedXiPoisson.MultiplicityMomentInstability
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredMultiplicitySamples
import Mathlib.Algebra.Ring.GeomSum

/-! The first and higher moments of probability weights on positive integral multiplicities. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace D5.S3.Analytic.ShiftedXiPoisson.MultiplicityFixedMean

open Finset
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredMultiplicitySamples
  (coefficient_add coefficient_smul finiteMultiplicityWeights)
open D5.S3.Analytic.ShiftedXiPoisson.MultiplicityInversion (multiplicityCoefficient)
open D5.S3.Analytic.ShiftedXiPoisson.MultiplicityMomentInstability
  (bounded_moment_coefficient_instability)
open scoped BigOperators

private theorem power_secant_multiplicity (q n : ℕ) (hq : 2 ≤ q) :
    1 + (n : ℝ) * ((2 : ℝ) ^ q - 1) ≤ (n + 1 : ℝ) ^ q ∧
    (1 + (n : ℝ) * ((2 : ℝ) ^ q - 1) = (n + 1 : ℝ) ^ q ↔ n ≤ 1) := by
  by_cases hn : n ≤ 1
  · obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
    · simp
    · simp [show (1 : ℝ) + 1 = 2 by norm_num]
  · have hn₂ : 2 ≤ n := by omega
    have hx : (2 : ℝ) < (n + 1 : ℝ) := by
      have h : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn₂
      linarith
    have hsum : ∑ j ∈ range q, (2 : ℝ)^j < ∑ j ∈ range q, (n + 1 : ℝ)^j := by
      apply Finset.sum_lt_sum
      · intro j _
        exact pow_le_pow_left₀ (by norm_num) hx.le _
      · refine ⟨1, Finset.mem_range.mpr (by omega), ?_⟩
        simpa only [pow_one] using hx
    have hpow := geom_sum_mul (n + 1 : ℝ) q
    have htwo := geom_sum_mul (2 : ℝ) q
    have hmul := mul_lt_mul_of_pos_right hsum (show 0 < (n : ℝ) by positivity)
    rw [show (n : ℝ) + 1 - 1 = n by ring] at hpow
    norm_num at htwo
    rw [hpow, htwo] at hmul
    have hstrict : 1 + (n : ℝ) * ((2 : ℝ) ^ q - 1) < (n + 1 : ℝ) ^ q := by linarith
    exact ⟨hstrict.le, iff_of_false hstrict.ne hn⟩


private theorem secant_mean_interval (q : ℕ) (hq : 2 ≤ q) {w : ℕ → ℝ} {s : ℝ}
    (hw : ∀ n, 0 ≤ w n) (hMass : HasSum w 1)
    (hMean : HasSum (fun n : ℕ => (n + 1 : ℝ) * w n) s)
    (hMoment : Summable (fun n : ℕ => (n + 1 : ℝ) ^ q * w n))
    (hCap : (∑' n : ℕ, (n + 1 : ℝ) ^ q * w n) ≤ 2) :
    1 ≤ s ∧ s ≤ 1 + (2^q - 1)⁻¹ := by
  let a : ℝ := 2^q - 1
  have ha : 0 < a := sub_pos.mpr (one_lt_pow₀ (by norm_num) (by omega : q ≠ 0))
  have hExcess : HasSum (fun n : ℕ => (n : ℝ) * w n) (s - 1) :=
    (hMean.sub hMass).congr_fun (fun n => by ring)
  have hLeft : 0 ≤ s - 1 := by
    rw [← hExcess.tsum_eq]
    exact tsum_nonneg (fun n => mul_nonneg (Nat.cast_nonneg n) (hw n))
  have hAffine : HasSum (fun n : ℕ => (1 + (n : ℝ) * a) * w n) (1 + a * (s - 1)) :=
    (hMass.add (hExcess.mul_left a)).congr_fun (fun n => by ring)
  have hAffLe : 1 + a * (s - 1) ≤ 2 := by
    rw [← hAffine.tsum_eq]
    exact (hAffine.summable.tsum_le_tsum
      (fun n => mul_le_mul_of_nonneg_right (power_secant_multiplicity q n hq).1 (hw n)) hMoment).trans hCap
  refine ⟨by linarith, ?_⟩
  have hb : s - 1 ≤ a⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ ha]
    linarith
  change s ≤ 1 + a⁻¹
  linarith


private theorem secant_endpoint_support (q : ℕ) (hq : 2 ≤ q) {w : ℕ → ℝ}
    (hw : ∀ n, 0 ≤ w n) (hMass : HasSum w 1)
    (hMean : HasSum (fun n : ℕ => (n + 1 : ℝ) * w n) (1 + (2^q - 1)⁻¹))
    (hMoment : Summable (fun n : ℕ => (n + 1 : ℝ) ^ q * w n))
    (hCap : (∑' n : ℕ, (n + 1 : ℝ) ^ q * w n) ≤ 2) :
    ∀ n, 2 ≤ n → w n = 0 := by
  let a : ℝ := 2^q - 1
  have ha : 0 < a := sub_pos.mpr (one_lt_pow₀ (by norm_num) (by omega : q ≠ 0))
  change HasSum _ (1 + a⁻¹) at hMean
  have hExcess : HasSum (fun n : ℕ => (n : ℝ) * w n) a⁻¹ := by
    have h := (hMean.sub hMass).congr_fun (g := fun n : ℕ => (n : ℝ) * w n) (fun n => by ring)
    rwa [add_sub_cancel_left] at h
  have hAffine : HasSum (fun n : ℕ => (1 + (n : ℝ) * a) * w n) 2 := by
    have h := (hMass.add (hExcess.mul_left a)).congr_fun
      (g := fun n : ℕ => (1 + (n : ℝ) * a) * w n) (fun n => by ring)
    rw [mul_inv_cancel₀ ha.ne', show (1 : ℝ) + 1 = 2 by norm_num] at h
    exact h
  intro n hn
  by_contra hzero
  have hle (j : ℕ) : (1 + (j : ℝ) * a) * w j ≤ (j + 1 : ℝ) ^ q * w j :=
    mul_le_mul_of_nonneg_right (power_secant_multiplicity q j hq).1 (hw j)
  have hlt : (1 + (n : ℝ) * a) * w n < (n + 1 : ℝ) ^ q * w n := by
    obtain ⟨hl, he⟩ := power_secant_multiplicity q n hq
    exact mul_lt_mul_of_pos_right (lt_of_le_of_ne hl (fun h => by have hd := he.mp h; omega)) (lt_of_le_of_ne (hw n) (Ne.symm hzero))
  have h := hAffine.summable.tsum_lt_tsum hle hlt hMoment
  rw [hAffine.tsum_eq] at h
  exact (not_lt_of_ge hCap) h


private theorem fixed_mean_normalized_mixture {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1) :
    ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧ τ = min t (1 - t) / 2 ∧
      ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
        ∃ b : ℝ, 0 ≤ b ∧ b ≤ 1 ∧ (1 - τ) * b + τ * u = t ∧
          (1 - τ) * (1 + b) + 2 * τ ≤ 2 - (1 - t) / 2 := by
  let τ := min t (1 - t) / 2
  have hτ : 0 < τ := div_pos (lt_min ht₀ (sub_pos.mpr ht₁)) (by norm_num)
  have hτt : τ ≤ t := (div_le_self (le_min ht₀.le (by linarith)) (by norm_num)).trans (min_le_left _ _)
  have hτhalf : τ ≤ (1 - t) / 2 :=
    div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have hτr : τ ≤ 1 - t := hτhalf.trans (div_le_self (by linarith) (by norm_num))
  have hτ₁ : τ < 1 := hτt.trans_lt ht₁
  refine ⟨τ, hτ, hτ₁, rfl, fun u hu₀ hu₁ => ?_⟩
  let b := (t - τ * u) / (1 - τ)
  have hden : 0 < 1 - τ := sub_pos.mpr hτ₁
  have hTu := mul_nonneg hτ.le hu₀
  have hTule : τ * u ≤ τ := mul_le_of_le_one_right hτ.le hu₁
  have hb₀ : 0 ≤ b := div_nonneg (sub_nonneg.mpr (hTule.trans hτt)) hden.le
  have hb₁ : b ≤ 1 := (div_le_one hden).2 (by linarith)
  have hEq : (1 - τ) * b + τ * u = t := by
    dsimp [b]
    field_simp
    ring
  refine ⟨b, hb₀, hb₁, hEq, ?_⟩
  rw [mul_add, mul_one]
  linarith


private def twoPointWeights (s : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 2 - s else if n = 1 then s - 1 else 0

private theorem sum_supported_at_first_two {f : ℕ → ℝ} (h : ∀ n, 2 ≤ n → f n = 0) :
    (∑' n, f n) = f 0 + f 1 := by
  rw [tsum_eq_sum (s := range 2) (fun n hn => h n (Nat.le_of_not_gt (fun hlt => hn (mem_range.mpr hlt))))]
  simp [sum_range_succ]

private theorem summable_supported_at_first_two {f : ℕ → ℝ} (h : ∀ n, 2 ≤ n → f n = 0) :
    Summable f :=
  summable_of_ne_finset_zero (s := range 2) (fun n hn => h n (Nat.le_of_not_gt (fun hlt => hn (mem_range.mpr hlt))))

private theorem twoPointWeights_nonneg {s : ℝ} (hs₀ : 1 ≤ s) (hs₁ : s ≤ 2) :
    ∀ n, 0 ≤ twoPointWeights s n := by
  intro n
  unfold twoPointWeights
  split_ifs <;> linarith

private theorem twoPointWeights_cutoff {s : ℝ} {n : ℕ} (hn : 2 ≤ n) :
    twoPointWeights s n = 0 := by
  simp [twoPointWeights, show n ≠ 0 by omega, show n ≠ 1 by omega]

private theorem twoPointWeights_moments (s : ℝ) (q : ℕ) :
    HasSum (twoPointWeights s) 1 ∧
      HasSum (fun n : ℕ => (n + 1 : ℝ) * twoPointWeights s n) s ∧
      HasSum (fun n : ℕ => (n + 1 : ℝ) ^ q * twoPointWeights s n)
        (1 + ((2 : ℝ) ^ q - 1) * (s - 1)) := by
  have h₀ : ∀ n, 2 ≤ n → twoPointWeights s n = 0 := fun _ => twoPointWeights_cutoff
  have h₁ (n : ℕ) (hn : 2 ≤ n) : (n + 1 : ℝ) * twoPointWeights s n = 0 := by
    rw [h₀ n hn, mul_zero]
  have hq (n : ℕ) (hn : 2 ≤ n) : (n + 1 : ℝ) ^ q * twoPointWeights s n = 0 := by
    rw [h₀ n hn, mul_zero]
  have hSum₀ : (∑' n, twoPointWeights s n) = 1 := by
    rw [sum_supported_at_first_two h₀]
    norm_num [twoPointWeights]
  have hSum₁ : (∑' n : ℕ, (n + 1 : ℝ) * twoPointWeights s n) = s := by
    rw [sum_supported_at_first_two h₁]
    norm_num [twoPointWeights]
    ring
  have hSumq : (∑' n : ℕ, (n + 1 : ℝ) ^ q * twoPointWeights s n) =
      1 + ((2 : ℝ) ^ q - 1) * (s - 1) := by
    rw [sum_supported_at_first_two hq]
    norm_num [twoPointWeights]
    ring
  refine ⟨?_, ?_, ?_⟩
  · simpa only [hSum₀] using (summable_supported_at_first_two h₀).hasSum
  · simpa only [hSum₁] using (summable_supported_at_first_two h₁).hasSum
  · simpa only [hSumq] using (summable_supported_at_first_two hq).hasSum

/-- Probability weights with a prescribed first moment and a bounded q-th moment. -/
def admissibleAtMean (q : ℕ) (s : ℝ) (w : ℕ → ℝ) : Prop :=
  (∀ n, 0 ≤ w n) ∧ HasSum w 1 ∧ HasSum (fun n : ℕ => (n + 1 : ℝ) * w n) s ∧
    ∃ m ≤ 2, HasSum (fun n : ℕ => (n + 1 : ℝ) ^ q * w n) m

private theorem twoPoint_admissible {q : ℕ} (hq : 2 ≤ q) {s : ℝ}
    (hs₀ : 1 ≤ s) (hs₁ : s ≤ 1 + ((2 : ℝ) ^ q - 1)⁻¹) :
    admissibleAtMean q s (twoPointWeights s) := by
  let a : ℝ := 2^q - 1
  have ha : 1 < a := by
    have hpow : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ q := pow_le_pow_right₀ (by norm_num) hq
    norm_num at hpow
    dsimp [a]
    linarith
  have hsa : s - 1 ≤ a⁻¹ := by
    change s ≤ 1 + a⁻¹ at hs₁
    linarith
  have ha₀ : 0 < a := by linarith
  have hsa₁ : s ≤ 2 := by
    have hInv := inv_le_one_of_one_le₀ ha.le
    linarith
  have hcap : 1 + a * (s - 1) ≤ 2 := by
    have hprod := mul_le_mul_of_nonneg_left hsa ha₀.le
    rw [mul_inv_cancel₀ ha₀.ne'] at hprod
    linarith
  obtain ⟨hMass, hMean, hMoment⟩ := twoPointWeights_moments s q
  exact ⟨twoPointWeights_nonneg hs₀ hsa₁, hMass, hMean, _, hcap, hMoment⟩

/-- The realizable first moments of probability weights with bounded higher moments. -/
theorem admissible_mean_iff (q : ℕ) (hq : 2 ≤ q) (s : ℝ) :
    (∃ w, admissibleAtMean q s w) ↔ s ∈ Set.Icc 1 (1 + ((2 : ℝ) ^ q - 1)⁻¹) := by
  constructor
  · rintro ⟨w, hw, hMass, hMean, m, hCap, hMoment⟩
    exact secant_mean_interval q hq hw hMass hMean hMoment.summable (by rwa [hMoment.tsum_eq])
  · intro hs
    exact ⟨twoPointWeights s, twoPoint_admissible hq hs.1 hs.2⟩


private theorem unit_mean_support {w : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n)
    (hMass : HasSum w 1) (hMean : HasSum (fun n : ℕ => (n + 1 : ℝ) * w n) 1) :
    ∀ n, 1 ≤ n → w n = 0 := by
  have hExcess : HasSum (fun n : ℕ => (n : ℝ) * w n) 0 := by
    simpa only [sub_self] using
      (hMean.sub hMass).congr_fun (g := fun n : ℕ => (n : ℝ) * w n) (fun n => by ring)
  intro n hn
  by_contra hne
  have hwp : 0 < w n := lt_of_le_of_ne (hw n) (Ne.symm hne)
  have hpos : 0 < ∑' j : ℕ, (j : ℝ) * w j :=
    hExcess.summable.tsum_pos (fun j => mul_nonneg (Nat.cast_nonneg j) (hw j)) n
      (mul_pos (by exact_mod_cast (show 0 < n by omega)) hwp)
  rw [hExcess.tsum_eq] at hpos
  exact lt_irrefl 0 hpos

private theorem supported_weights_eq {w : ℕ → ℝ} {s : ℝ}
    (hMass : HasSum w 1) (hMean : HasSum (fun n : ℕ => (n + 1 : ℝ) * w n) s)
    (hCutoff : ∀ n, 2 ≤ n → w n = 0) : w = twoPointWeights s := by
  have hFinMass := (sum_supported_at_first_two hCutoff).symm.trans hMass.tsum_eq
  have hCutoffMean (n : ℕ) (hn : 2 ≤ n) : (n + 1 : ℝ) * w n = 0 := by
    rw [hCutoff n hn, mul_zero]
  have hFinMean := (sum_supported_at_first_two hCutoffMean).symm.trans hMean.tsum_eq
  norm_num at hFinMean
  funext n
  by_cases hzero : n = 0
  · subst n
    simp [twoPointWeights]
    linarith
  by_cases hone : n = 1
  · subst n
    simp [twoPointWeights]
    linarith
  rw [hCutoff n (by omega)]
  simp [twoPointWeights, hzero, hone]

/-- The admissible distribution is unique at either endpoint of the first-moment interval. -/
theorem admissible_endpoint_unique (q : ℕ) (hq : 2 ≤ q) (s : ℝ)
    (hs : s = 1 ∨ s = 1 + ((2 : ℝ) ^ q - 1)⁻¹) :
    ∃! w, admissibleAtMean q s w := by
  have ha : 0 < (2 : ℝ) ^ q - 1 :=
    sub_pos.mpr (one_lt_pow₀ (by norm_num) (by omega : q ≠ 0))
  have hspan : 0 ≤ ((2 : ℝ) ^ q - 1)⁻¹ := inv_nonneg.mpr ha.le
  have ⟨hs₀, hs₁⟩ : 1 ≤ s ∧ s ≤ 1 + ((2 : ℝ) ^ q - 1)⁻¹ := by
    rcases hs with rfl | rfl <;> constructor <;> linarith
  refine ⟨twoPointWeights s, twoPoint_admissible hq hs₀ hs₁, ?_⟩
  rintro w ⟨hw, hMass, hMean, m, hCap, hMoment⟩
  apply supported_weights_eq hMass hMean
  rcases hs with rfl | rfl
  · exact fun n hn => unit_mean_support hw hMass hMean n (by omega)
  · exact secant_endpoint_support q hq hw hMass hMean hMoment.summable
      (by rwa [hMoment.tsum_eq])


private def mixWeights (τ : ℝ) (p w : ℕ → ℝ) (i : ℕ) : ℝ :=
  (1 - τ) * p i + τ * w i

private theorem mixWeights_nonneg {τ : ℝ} (hτ₀ : 0 ≤ τ) (hτ₁ : τ ≤ 1) {p w : ℕ → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hw : ∀ i, 0 ≤ w i) : ∀ i, 0 ≤ mixWeights τ p w i :=
  fun i => add_nonneg (mul_nonneg (sub_nonneg.mpr hτ₁) (hp i)) (mul_nonneg hτ₀ (hw i))

private theorem hasSum_weighted_mix {p w : ℕ → ℝ} {a b : ℝ} {d : ℕ → ℝ}
    (hp : HasSum (fun i => d i * p i) a) (hw : HasSum (fun i => d i * w i) b) (τ : ℝ) :
    HasSum (fun i => d i * mixWeights τ p w i) ((1 - τ) * a + τ * b) :=
  ((hp.mul_left (1 - τ)).add (hw.mul_left τ)).congr_fun fun i => by
    simp only [mixWeights]
    ring

private theorem finite_coefficient_mix {M : ℕ} {p w : ℕ → ℝ}
    (hp : ∀ i, M ≤ i → p i = 0) (hw : ∀ i, M ≤ i → w i = 0) (τ k : ℝ) :
    multiplicityCoefficient (mixWeights τ p w) k =
      (1 - τ) * multiplicityCoefficient p k + τ * multiplicityCoefficient w k := by
  let pFin : Fin M → ℝ := fun i => p i
  let wFin : Fin M → ℝ := fun i => w i
  have hFP : finiteMultiplicityWeights pFin = p := by
    funext i
    by_cases hi : i < M
    · simp [finiteMultiplicityWeights, hi, pFin]
    · simp [finiteMultiplicityWeights, hi, hp i (Nat.le_of_not_gt hi)]
  have hFW : finiteMultiplicityWeights wFin = w := by
    funext i
    by_cases hi : i < M
    · simp [finiteMultiplicityWeights, hi, wFin]
    · simp [finiteMultiplicityWeights, hi, hw i (Nat.le_of_not_gt hi)]
  have hMix : finiteMultiplicityWeights ((1 - τ) • pFin + τ • wFin) = mixWeights τ p w := by
    funext i
    by_cases hi : i < M
    · simp [finiteMultiplicityWeights, hi, pFin, wFin, mixWeights, Pi.smul_apply, smul_eq_mul]
    · simp [finiteMultiplicityWeights, hi, hp i (Nat.le_of_not_gt hi),
        hw i (Nat.le_of_not_gt hi), mixWeights]
  rw [← hMix, coefficient_add, coefficient_smul, coefficient_smul, hFP, hFW]

private theorem hasSum_from_finite_support {M : ℕ} {w : ℕ → ℝ}
    (hw : ∀ i, M ≤ i → w i = 0) (d : ℕ → ℝ) :
    HasSum (fun i => d i * w i) (∑' i, d i * w i) := by
  apply Summable.hasSum
  apply summable_of_ne_finset_zero (s := range M)
  intro i hi
  rw [hw i (Nat.le_of_not_gt (fun hlt => hi (mem_range.mpr hlt))), mul_zero]

private theorem mix_weighted_distance {p w v : ℕ → ℝ} {τ : ℝ} (hτ : 0 ≤ τ) :
    (∑' i : ℕ, (i + 1 : ℝ) * |mixWeights τ p w i - mixWeights τ p v i|) =
      τ * (∑' i : ℕ, (i + 1 : ℝ) * |w i - v i|) := by
  have heq (i : ℕ) : mixWeights τ p w i - mixWeights τ p v i = τ * (w i - v i) := by
    simp only [mixWeights]
    ring
  simp_rw [heq, abs_mul, abs_of_nonneg hτ, mul_left_comm _ τ, tsum_mul_left]


/-- Fixing an interior first moment preserves the logarithmic instability witnesses. -/
theorem fixed_mean_coefficient_instability (q : ℕ) (hq : 2 ≤ q) (s : ℝ)
    (hs₀ : 1 < s) (hs₁ : s < 1 + ((2 : ℝ) ^ q - 1)⁻¹) :
    ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧
      τ = min (((2 : ℝ) ^ q - 1) * (s - 1)) (1 - ((2 : ℝ) ^ q - 1) * (s - 1)) / 2 ∧
      ∀ n : ℕ, 2 ≤ n →
      ∃ w v : ℕ → ℝ, admissibleAtMean q s w ∧ admissibleAtMean q s v ∧
        (∑' i : ℕ, (i + 1 : ℝ) ^ q * w i) ≤
          2 - (1 - ((2 : ℝ) ^ q - 1) * (s - 1)) / 2 - τ / ((2 * n : ℕ) : ℝ) ^ q ∧
        (∑' i : ℕ, (i + 1 : ℝ) ^ q * v i) ≤
          2 - (1 - ((2 : ℝ) ^ q - 1) * (s - 1)) / 2 - τ / ((2 * n : ℕ) : ℝ) ^ q ∧
        (∀ i, 2 * n ≤ i → w i = 0 ∧ v i = 0) ∧
        (∑' i : ℕ, (i + 1 : ℝ) * |w i - v i|) = τ * (3 * (n : ℝ) / ((2 * n : ℕ) : ℝ) ^ q) ∧
        ∀ k ∈ Set.Icc (0 : ℝ) 1,
          |multiplicityCoefficient w k - multiplicityCoefficient v k| ≤
            τ * (2 * Real.pi / (((2 * n : ℕ) : ℝ) ^ q * (8 : ℝ) ^ (n - 1))) := by
  let a : ℝ := 2^q - 1
  have ha : 0 < a := sub_pos.mpr (one_lt_pow₀ (by norm_num) (by omega : q ≠ 0))
  have hspan : a * a⁻¹ = 1 := mul_inv_cancel₀ ha.ne'
  let t := a * (s - 1)
  have ht₀ : 0 < t := mul_pos ha (sub_pos.mpr hs₀)
  have ht₁ : t < 1 := by
    change s < 1 + a⁻¹ at hs₁
    have h := mul_lt_mul_of_pos_left (show s - 1 < a⁻¹ by linarith) ha
    rwa [hspan] at h
  obtain ⟨τ, hτ₀, hτ₁, hτ, hMix⟩ := fixed_mean_normalized_mixture ht₀ ht₁
  refine ⟨τ, hτ₀, hτ₁, hτ, fun n hn => ?_⟩
  obtain ⟨w, v, hNonneg, hCut, hMassW, hMassV, hSameMean, hCapW, hCapV, hDist, hCurve⟩ :=
    bounded_moment_coefficient_instability n q hn
  let sN := ∑' i : ℕ, (i + 1 : ℝ) * w i
  let u := a * (sN - 1)
  have hCutW (i : ℕ) (hi : 2 * n ≤ i) := (hCut i hi).1
  have hCutV (i : ℕ) (hi : 2 * n ≤ i) := (hCut i hi).2
  have hMass₁ : HasSum w 1 := by
    simpa only [one_mul, hMassW] using hasSum_from_finite_support hCutW (fun _ => 1)
  have hMass₂ : HasSum v 1 := by
    simpa only [one_mul, hMassV] using hasSum_from_finite_support hCutV (fun _ => 1)
  have hMean₁ : HasSum (fun i : ℕ => (i + 1 : ℝ) * w i) sN :=
    hasSum_from_finite_support hCutW (fun i => (i + 1 : ℝ))
  have hMean₂ : HasSum (fun i : ℕ => (i + 1 : ℝ) * v i) sN := by
    rw [show sN = ∑' i : ℕ, (i + 1 : ℝ) * v i from hSameMean]
    exact hasSum_from_finite_support hCutV (fun i => (i + 1 : ℝ))
  have hMoment₁ := hasSum_from_finite_support hCutW (fun i => (i + 1 : ℝ) ^ q)
  have hMoment₂ := hasSum_from_finite_support hCutV (fun i => (i + 1 : ℝ) ^ q)
  simp_rw [mul_comm (w _)] at hCapW
  simp_rw [mul_comm (v _)] at hCapV
  obtain ⟨hsN₀, hsN₁⟩ := secant_mean_interval q hq (fun i => (hNonneg i).1)
    hMass₁ hMean₁ hMoment₁.summable (hCapW.trans (sub_le_self _ (by positivity)))
  have hu₀ : 0 ≤ u := mul_nonneg ha.le (sub_nonneg.mpr hsN₀)
  have hu₁ : u ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left (show sN - 1 ≤ a⁻¹ by linarith) ha.le
    rwa [hspan] at h
  obtain ⟨b, hb₀, hb₁, hAnchor, hBudget⟩ := hMix u hu₀ hu₁
  let sP := 1 + b / a
  let p := twoPointWeights sP
  have hp₀ : 1 ≤ sP := le_add_of_nonneg_right (div_nonneg hb₀ ha.le)
  have hp₁ : sP ≤ 1 + a⁻¹ := by
    dsimp [sP]
    rw [inv_eq_one_div]
    exact add_le_add le_rfl (div_le_div_of_nonneg_right hb₁ ha.le)
  have hpNonneg := (twoPoint_admissible hq hp₀ hp₁).1
  have hPcut (i : ℕ) (hi : 2 * n ≤ i) : p i = 0 := twoPointWeights_cutoff (by omega)
  obtain ⟨hPMass, hPMean, hPMoment⟩ := twoPointWeights_moments sP q
  have hPmomentEq : 1 + a * (sP - 1) = 1 + b := by
    dsimp [sP]
    rw [add_sub_cancel_left, mul_comm a, div_mul_cancel₀ b ha.ne']
  change HasSum _ (1 + a * (sP - 1)) at hPMoment
  rw [hPmomentEq] at hPMoment
  have hTargetMean : (1 - τ) * sP + τ * sN = s := by
    have hP : a * (sP - 1) = b := by linarith [hPmomentEq]
    dsimp only [t, u] at hAnchor
    have he : a * ((1 - τ) * sP + τ * sN) = a * s := by
      calc
        _ = a + (1 - τ) * (a * (sP - 1)) + τ * (a * (sN - 1)) := by ring
        _ = _ := by rw [hP, add_assoc, hAnchor]; ring
    exact mul_left_cancel₀ ha.ne' he
  have hMixture {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) (hmf : HasSum f 1)
      (hMean : HasSum (fun i : ℕ => (i + 1 : ℝ) * f i) sN) {m : ℝ}
      (hMoment : HasSum (fun i : ℕ => (i + 1 : ℝ) ^ q * f i) m)
      (hm : m ≤ 2 - (((2 * n : ℕ) : ℝ) ^ q)⁻¹) :
      admissibleAtMean q s (mixWeights τ p f) ∧
        (∑' i : ℕ, (i + 1 : ℝ) ^ q * mixWeights τ p f i) ≤
          2 - (1 - t) / 2 - τ / ((2 * n : ℕ) : ℝ) ^ q := by
    have hUnit : HasSum (mixWeights τ p f) ((1 - τ) * 1 + τ * 1) := by
      simpa only [one_mul] using hasSum_weighted_mix (d := fun _ => 1)
        (by simpa only [one_mul] using hPMass) (by simpa only [one_mul] using hmf) τ
    have hWeightedMean := hasSum_weighted_mix hPMean hMean τ
    rw [hTargetMean] at hWeightedMean
    have hNewMoment := hasSum_weighted_mix hPMoment hMoment τ
    have hNewCap : (1 - τ) * (1 + b) + τ * m ≤
        2 - (1 - t) / 2 - τ / ((2 * n : ℕ) : ℝ) ^ q := by
      have hscaled := mul_le_mul_of_nonneg_left hm hτ₀.le
      rw [mul_sub] at hscaled
      rw [div_eq_mul_inv τ]
      linarith
    have hCap : (1 - τ) * (1 + b) + τ * m ≤ 2 :=
      hNewCap.trans ((sub_le_self _ (by positivity)).trans
        (sub_le_self _ (by linarith [ht₁])))
    refine ⟨⟨mixWeights_nonneg hτ₀.le hτ₁.le hpNonneg hf, by simpa using hUnit,
      hWeightedMean, _, hCap, hNewMoment⟩, ?_⟩
    rwa [hNewMoment.tsum_eq]
  obtain ⟨hw, hqw⟩ := hMixture (fun i => (hNonneg i).1) hMass₁ hMean₁ hMoment₁ hCapW
  obtain ⟨hv, hqv⟩ := hMixture (fun i => (hNonneg i).2) hMass₂ hMean₂ hMoment₂ hCapV
  refine ⟨mixWeights τ p w, mixWeights τ p v,
    hw, hv, hqw, hqv, ?_, ?_, ?_⟩
  · intro i hi
    simp [mixWeights, hPcut i hi, hCutW i hi, hCutV i hi]
  · rw [mix_weighted_distance hτ₀.le, hDist]
  · intro k hk
    rw [finite_coefficient_mix hPcut hCutW, finite_coefficient_mix hPcut hCutV]
    have he : (1 - τ) * multiplicityCoefficient p k + τ * multiplicityCoefficient w k -
        ((1 - τ) * multiplicityCoefficient p k + τ * multiplicityCoefficient v k) =
        τ * (multiplicityCoefficient w k - multiplicityCoefficient v k) := by ring
    rw [he, abs_mul, abs_of_nonneg hτ₀.le]
    exact mul_le_mul_of_nonneg_left (hCurve k hk) hτ₀.le

end D5.S3.Analytic.ShiftedXiPoisson.MultiplicityFixedMean
