/- GID: D5/S3/Combinatorics/CrosswordGrid/LewisWonConjecture24/ExceptionalLoss
   generality: I
   mirror-B: none(waiver:covered-by-lewis-won-conjecture-2-4-blueprint)
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Bound the products for lines outside the single-interior-black case. -/

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.Definitions
import D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.WordGeometry

open scoped BigOperators
open D5.S3.Combinatorics.CrosswordRookCounts

namespace D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24
variable {n : ℕ} {W : Finset (Cell n)}

noncomputable def lineLoss (p : ℕ) : ℝ :=
  (1 / 4) ^ (p - 1) * (2 / 3) ^ (p - 2)

private theorem lineLoss_nonneg (p : ℕ) : 0 ≤ lineLoss p := by
  unfold lineLoss
  positivity

private theorem lineLoss_step (p : ℕ) : lineLoss p * (1 / 16) ≤ lineLoss (p + 1) := by
  rcases p with _ | _ | p
  · norm_num [lineLoss]
  · norm_num [lineLoss]
  · have he : lineLoss (p + 2 + 1) = lineLoss (p + 2) * (1 / 6) := by
      unfold lineLoss
      simp only [show p + 2 - 1 = p + 1 by omega, show p + 2 - 2 = p by omega,
        show p + 2 + 1 - 1 = p + 1 + 1 by omega, show p + 2 + 1 - 2 = p + 1 by omega]
      rw [pow_succ (1 / 4 : ℝ) (p + 1), pow_succ (2 / 3 : ℝ) p]
      ring
    rw [he]
    exact mul_le_mul_of_nonneg_left (by norm_num) (lineLoss_nonneg _)

private theorem lineLoss_extend (h l : ℕ) :
    lineLoss h * (1 / 16) ^ l ≤ lineLoss (h + l) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [pow_succ, ← mul_assoc, Nat.add_succ]
    exact (mul_le_mul_of_nonneg_right ih (by norm_num)).trans (lineLoss_step _)

private theorem inv_pow_le_lineLoss (h : ℕ) : (1 / (h : ℝ)) ^ h ≤ lineLoss h := by
  by_cases hs : h < 6
  · interval_cases h <;> norm_num [lineLoss]
  have h6 : (6 : ℝ) ≤ h := by exact_mod_cast (show 6 ≤ h by omega)
  have he : lineLoss h = 9 * (1 / 6 : ℝ) ^ h := by
    obtain ⟨j, rfl⟩ : ∃ j, h = j + 2 := ⟨h - 2, by omega⟩
    unfold lineLoss
    simp only [show j + 2 - 1 = j + 1 by omega, show j + 2 - 2 = j by omega]
    rw [pow_succ (1 / 4 : ℝ) j, pow_add, mul_right_comm, ← mul_pow (1 / 4 : ℝ) (2 / 3 : ℝ)]
    norm_num
    ring
  rw [he]
  exact (pow_le_pow_left₀ (by positivity)
    (one_div_le_one_div_of_le (by norm_num) h6) h).trans
    (le_mul_of_one_le_left (by positivity) (by norm_num))

private theorem prod_le_inverse_card_pow {ι : Type*} (S : Finset ι) (z : ι → ℝ)
    (hz : ∀ i ∈ S, 0 < z i) (hs : ∑ i ∈ S, z i ≤ 1) :
    (∏ i ∈ S, z i) ≤ (1 / (S.card : ℝ)) ^ S.card := by
  by_cases he : S.Nonempty
  · have hc : 0 < (S.card : ℝ) := by exact_mod_cast he.card_pos
    let f (i : ι) := (S.card : ℝ) * z i
    have hf : ∀ i ∈ S, 0 < f i := fun i hi => mul_pos hc (hz i hi)
    have hlog : Real.log (∏ i ∈ S, f i) ≤ 0 := calc
      _ = ∑ i ∈ S, Real.log (f i) := Real.log_prod fun i hi => (hf i hi).ne'
      _ ≤ ∑ i ∈ S, (f i - 1) := Finset.sum_le_sum fun i hi =>
        Real.log_le_sub_one_of_pos (hf i hi)
      _ ≤ 0 := by
        simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
        unfold f
        rw [← Finset.mul_sum]
        nlinarith [mul_le_mul_of_nonneg_left hs hc.le]
    have hprod : ∏ i ∈ S, f i ≤ 1 := by
      have hp := Real.exp_le_exp.mpr hlog
      rwa [Real.exp_log (Finset.prod_pos hf), Real.exp_zero] at hp
    simp only [f, Finset.prod_mul_distrib, Finset.prod_const] at hprod
    rw [div_pow, one_pow, le_div_iff₀ (pow_pos hc _)]
    simpa only [mul_comm] using hprod
  · simp [Finset.not_nonempty_iff_eq_empty.mp he]

private theorem floored_capacity_loss {ι : Type*} (S : Finset ι) (z : ι → ℝ)
    (hz : ∀ i ∈ S, 0 ≤ z i) (hs : ∑ i ∈ S, z i ≤ 1) :
    (∏ i ∈ S, max (1 / 16) (z i)) ≤ lineLoss S.card := by
  classical
  let T := S.filter fun i => 1 / 16 < z i
  have hTS : T ⊆ S := Finset.filter_subset _ _
  have hsum : ∑ i ∈ T, z i ≤ 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hTS fun i hi _ => hz i hi).trans hs
  have hT (i : ι) (hi : i ∈ T) : max (1 / 16) (z i) = z i :=
    max_eq_right (Finset.mem_filter.mp hi).2.le
  have hR (i : ι) (hi : i ∈ S \ T) : max (1 / 16) (z i) = 1 / 16 := by
    refine max_eq_left (le_of_not_gt fun h => (Finset.mem_sdiff.mp hi).2 ?_)
    exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hi).1, h⟩
  have hcard : T.card + (S \ T).card = S.card := by
    rw [Finset.card_sdiff_of_subset hTS]
    exact Nat.add_sub_of_le (Finset.card_le_card hTS)
  calc
    _ = (∏ i ∈ T, z i) * (1 / 16) ^ (S \ T).card := by
      rw [← Finset.prod_sdiff hTS, mul_comm,
        Finset.prod_congr rfl hT, Finset.prod_congr rfl hR, Finset.prod_const]
    _ ≤ lineLoss T.card * (1 / 16) ^ (S \ T).card :=
      mul_le_mul_of_nonneg_right ((prod_le_inverse_card_pow T z
        (fun i hi => lt_trans (by norm_num) (Finset.mem_filter.mp hi).2) hsum).trans
        (inv_pow_le_lineLoss _)) (by positivity)
    _ ≤ lineLoss S.card := hcard ▸ lineLoss_extend T.card (S \ T).card

private theorem degree_factor_le {n k x D : ℝ} (hn : 0 < n) (hk : 0 ≤ k)
    (hsparse : 256 * k ≤ n) (hx : n / 16 ≤ x) (hD₀ : 0 ≤ D) (hD : D ≤ k) :
    Real.sqrt (x ^ 2 + (n * Real.exp (64 * k / n)) * D) ≤
      x * Real.exp (256 * k / n) := by
  have hx₀ : 0 < x := by linarith
  have ht₀ : 0 ≤ 64 * k / n := by positivity
  have ht : 64 * k / n ≤ 1 / 2 := by
    apply (div_le_iff₀ hn).mpr
    linarith
  have hexp : Real.exp (64 * k / n) ≤ 2 :=
    (Real.exp_bound_div_one_sub_of_interval ht₀ (by linarith)).trans
      ((div_le_iff₀ (by linarith)).mpr (by linarith))
  have hQD : (n * Real.exp (64 * k / n)) * D ≤ 2 * n * k := by
    calc
      _ ≤ (n * 2) * k := mul_le_mul (mul_le_mul_of_nonneg_left hexp hn.le) hD hD₀ (by positivity)
      _ = _ := by ring
  have hxSq : n * n ≤ 256 * x ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ 16 * x - n by linarith)
      (show 0 ≤ 16 * x + n by positivity)]
  have hcorr : 2 * n * k ≤ 2 * (256 * k / n) * x ^ 2 := by
    apply (mul_le_mul_iff_left₀ hn).mp
    calc
      (2 * n * k) * n ≤ 2 * k * (256 * x ^ 2) := by
        nlinarith only [mul_le_mul_of_nonneg_left hxSq (show 0 ≤ 2 * k by positivity)]
      _ = (2 * (256 * k / n) * x ^ 2) * n := by field_simp
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, ← Real.exp_nat_mul]
  have hb : 1 + 2 * (256 * k / n) ≤ Real.exp ((2 : ℕ) * (256 * k / n)) := by
    simpa only [Nat.cast_ofNat, add_comm] using Real.add_one_le_exp (2 * (256 * k / n))
  nlinarith only [hQD, hcorr, mul_le_mul_of_nonneg_left hb (sq_nonneg x)]

/-- Product loss for one line with unrestricted ordinary capacities. -/
private theorem exceptional_capacity_product {ι : Type*} (S : Finset ι) (v D : ι → ℝ) {n k : ℝ}
    (hn : 0 < n) (hk : 0 ≤ k) (hsparse : 256 * k ≤ n)
    (hv : ∀ i ∈ S, 0 ≤ v i) (hsum : ∑ i ∈ S, v i ≤ n)
    (hD₀ : ∀ i ∈ S, 0 ≤ D i) (hD : ∀ i ∈ S, D i ≤ k) :
    (∏ i ∈ S, Real.sqrt ((max (n / 16) (v i)) ^ 2 + (n * Real.exp (64 * k / n)) * D i)) ≤
      n ^ S.card * lineLoss S.card * Real.exp (256 * (S.card : ℝ) * k / n) := by
  have hnorm : ∑ i ∈ S, v i / n ≤ 1 := by
    rw [← Finset.sum_div]
    exact (div_le_iff₀ hn).mpr (by simpa using hsum)
  have hcap : (∏ i ∈ S, max (n / 16) (v i)) ≤ n ^ S.card * lineLoss S.card := by
    calc
      _ = ∏ i ∈ S, n * max (1 / 16) (v i / n) := by
        apply Finset.prod_congr rfl
        intro i _
        rw [mul_max_of_nonneg _ _ hn.le]
        congr 1 <;> field_simp
      _ ≤ _ := by
        rw [Finset.prod_mul_distrib, Finset.prod_const]
        exact mul_le_mul_of_nonneg_left
          (floored_capacity_loss S _ (fun i hi => div_nonneg (hv i hi) hn.le) hnorm)
          (by positivity)
  calc
    _ ≤ ∏ i ∈ S, max (n / 16) (v i) * Real.exp (256 * k / n) :=
      Finset.prod_le_prod₀ (fun _ _ => Real.sqrt_nonneg _) fun i hi =>
        degree_factor_le hn hk hsparse (le_max_left _ _) (hD₀ i hi) (hD i hi)
    _ ≤ _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, ← Real.exp_nat_mul]
      have he : (S.card : ℝ) * (256 * k / n) = 256 * (S.card : ℝ) * k / n := by ring
      rw [he]
      exact mul_le_mul_of_nonneg_right hcap (by positivity)

end D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24
