/- GID: D5/S3/Combinatorics/CrosswordGrid/LewisWonConjecture24/CenteredLogLower
   generality: I
   mirror-B: none(waiver:covered-by-lewis-won-conjecture-2-4-blueprint)
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: The centered diagonal gives the matching uniform logarithmic lower bound. -/

import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Factorial.BigOperators
import D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.Definitions
import D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.LogEstimates
import D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.PartitionEstimate

open D5.S3.Combinatorics.CrosswordRookCounts
open scoped BigOperators Nat

set_option autoImplicit false

noncomputable section

open private centralLeft_le centralLeft_le_right card_centered_black diagonalBase_pos from
  D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.DiagonalLower

open private centered_rookCount_ratio_lower from
  D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.PartitionEstimate

open private log_prod_one_sub_lower log_one_add_discounted_lower from
  D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.LogEstimates

namespace D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24

/-- The falling factorial for one side divided by its reference power. -/
def normalizedFalling (n side k : ℕ) : ℝ :=
  (side.descFactorial k : ℝ) / ((n : ℝ) / 2)^k

private def sideDeficit (n side i : ℕ) : ℝ := ((n : ℝ) - 2 * side + 2 * i) / n

variable {n k : ℕ}

private theorem normalizedFalling_eq_prod_one_sub {side : ℕ} (hn : 0 < n) (hs : k ≤ side) :
    normalizedFalling n side k = ∏ i ∈ Finset.range k, (1 - sideDeficit n side i) := by
  unfold normalizedFalling
  rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
  have hpow : (∏ _i ∈ Finset.range k, (n : ℝ) / 2) = ((n : ℝ) / 2)^k := by
    simp only [Finset.prod_const, Finset.card_range]
  rw [← hpow, ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  rw [Nat.cast_sub ((Nat.le_of_lt (Finset.mem_range.mp hi)).trans hs)]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  unfold sideDeficit
  field_simp
  ring

private theorem normalizedFalling_pos {side : ℕ} (hn : 0 < n) (hs : k ≤ side) :
    0 < normalizedFalling n side k := by
  have hf : 0 < (side.descFactorial k : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr hs
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  exact div_pos hf (by positivity)

private theorem centeredScale_pos (hn : 0 < n) : 0 < centeredScale n k := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hf : 0 < ((n - 3 * k)! : ℝ) := by exact_mod_cast Nat.factorial_pos _
  unfold centeredScale
  positivity

/-- Exact normalization of the no-special-intersection count. -/
private theorem diagonalBase_div_centeredScale (hn : 0 < n) :
    (diagonalBase n k : ℝ) / centeredScale n k =
      (normalizedFalling n (centralLeft n k) k *
       normalizedFalling n (centralRight n k) k)^2 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  have hf : ((n - 3 * k)! : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (Nat.factorial_pos _)
  unfold diagonalBase centeredScale normalizedFalling
  push_cast
  rw [show 4 * k = (k + k) + (k + k) by omega]
  simp only [pow_add, div_mul_div_comm, div_pow, pow_two]
  field_simp

/-- The parity offsets are equal and opposite. -/
private theorem central_sides_parity (h : k ≤ n) :
    (2 : ℝ) * centralLeft n k = (n : ℝ) - k - ((n - k) % 2 : ℕ) ∧
    (2 : ℝ) * centralRight n k = (n : ℝ) - k + ((n - k) % 2 : ℕ) := by
  have hL : 2 * centralLeft n k + (n - k) % 2 + k = n := by
    unfold centralLeft
    omega
  have hR : 2 * centralRight n k + k = n + (n - k) % 2 := by
    unfold centralRight centralLeft
    omega
  have hL' : (2 : ℝ) * centralLeft n k + ((n - k) % 2 : ℕ) + k = n := by
    exact_mod_cast hL
  have hR' : (2 : ℝ) * centralRight n k + k = (n : ℝ) + ((n - k) % 2 : ℕ) := by
    exact_mod_cast hR
  exact ⟨by linarith, by linarith⟩

private theorem sum_cast_range_mul_two (k : ℕ) :
    (∑ i ∈ Finset.range k, (i : ℝ)) * 2 = (k : ℝ) * (k - 1) := by
  cases k with
  | zero => simp
  | succ k =>
    have h := congrArg (fun t : ℕ => (t : ℝ)) (Finset.sum_range_id_mul_two (k + 1))
    norm_num [Nat.cast_sum, Nat.cast_succ] at h ⊢
    linarith

/-- The parity-independent logarithmic lower bound on the normalized base count. -/
private theorem log_diagonalBase_div_centeredScale_lower (hk : 0 < k) (h : 16 * k ≤ n) :
    (-8 * (k : ℝ)^2 + 4 * k) / n - 72 * (k : ℝ)^3 / (n : ℝ)^2 ≤
      Real.log ((diagonalBase n k : ℝ) / centeredScale n k) := by
  have hn : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hkn : (16 : ℝ) * k ≤ n := by exact_mod_cast h
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hL : k ≤ centralLeft n k := centralLeft_le (by omega)
  have hR : k ≤ centralRight n k := hL.trans (centralLeft_le_right (by omega))
  let x := sideDeficit n (centralLeft n k)
  let y := sideDeficit n (centralRight n k)
  obtain ⟨hparL, hparR⟩ := central_sides_parity (show k ≤ n by omega)
  have hpar : (↑((n - k) % 2 : ℕ) : ℝ) ≤ 1 := by
    exact_mod_cast (show (n - k) % 2 ≤ 1 by omega)
  have hbound : (3 : ℝ) * k / n ≤ 1 / 2 :=
    (div_le_iff₀ hn').2 (by linarith)
  have hdeficits (i : ℕ) (hi : i ∈ Finset.range k) :
      (0 ≤ x i ∧ x i ≤ 3 * k / n) ∧ (0 ≤ y i ∧ y i ≤ 3 * k / n) := by
    have hi' : (i : ℝ) + 1 ≤ k := by
      exact_mod_cast (show i + 1 ≤ k from Finset.mem_range.mp hi)
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have hpar0 : (0 : ℝ) ≤ ((n - k) % 2 : ℕ) := Nat.cast_nonneg _
    dsimp [x, y, sideDeficit]
    refine ⟨⟨div_nonneg (by linarith) hn'.le, ?_⟩, ⟨div_nonneg (by linarith) hn'.le, ?_⟩⟩
    all_goals exact div_le_div_of_nonneg_right (by linarith) hn'.le
  have hsum :
      ∑ i ∈ Finset.range k, (x i + y i) = (4 * (k : ℝ)^2 - 2 * k) / n := by
    calc
      _ = ∑ i ∈ Finset.range k, (2 * (k : ℝ) + 4 * i) / n := by
        apply Finset.sum_congr rfl
        intro i _
        dsimp [x, y, sideDeficit]
        rw [← add_div]
        congr 1
        linarith
      _ = _ := by
        rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum (a := (4 : ℝ))]
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        congr 1
        linarith [sum_cast_range_mul_two k]
  have hsq (i : ℕ) (hi : i ∈ Finset.range k) :
      x i ^ 2 + y i ^ 2 ≤ 18 * (k : ℝ)^2 / (n : ℝ)^2 := by
    obtain ⟨⟨hx, hx'⟩, ⟨hy, hy'⟩⟩ := hdeficits i hi
    have hxs := pow_le_pow_left₀ hx hx' 2
    have hys := pow_le_pow_left₀ hy hy' 2
    norm_num [div_pow, mul_pow] at hxs hys
    rw [show (18 : ℝ) * (k : ℝ)^2 / (n : ℝ)^2 =
      2 * (9 * (k : ℝ)^2 / (n : ℝ)^2) by ring]
    linarith only [hxs, hys]
  have hsqsum :
      ∑ i ∈ Finset.range k, (x i ^ 2 + y i ^ 2) ≤ 18 * (k : ℝ)^3 / (n : ℝ)^2 := by
    calc
      _ ≤ ∑ _i ∈ Finset.range k, 18 * (k : ℝ)^2 / (n : ℝ)^2 :=
        Finset.sum_le_sum hsq
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring
  have hxlog := log_prod_one_sub_lower (Finset.range k) x
    (fun i hi => (hdeficits i hi).1.2.trans hbound)
  have hylog := log_prod_one_sub_lower (Finset.range k) y
    (fun i hi => (hdeficits i hi).2.2.trans hbound)
  rw [← normalizedFalling_eq_prod_one_sub hn hL] at hxlog
  rw [← normalizedFalling_eq_prod_one_sub hn hR] at hylog
  simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum] at hxlog hylog
  rw [Finset.sum_add_distrib] at hsum hsqsum
  rw [diagonalBase_div_centeredScale hn, Real.log_pow,
    Real.log_mul (normalizedFalling_pos hn hL).ne' (normalizedFalling_pos hn hR).ne']
  push_cast
  linarith [show (-8 * (k : ℝ)^2 + 4 * k) / n =
      -2 * ((4 * (k : ℝ)^2 - 2 * k) / n) by ring,
    show 72 * (k : ℝ)^3 / (n : ℝ)^2 = 4 * (18 * (k : ℝ)^3 / (n : ℝ)^2) by ring]

private theorem cast_diagonalActivity (h : 3 * k ≤ n) :
    ((diagonalActivity n k : ℚ) : ℝ) =
      ((n : ℝ) - 3 * k + 1) / (centralRight n k : ℝ)^2 := by
  unfold diagonalActivity
  simp [Nat.cast_sub h]

private theorem diagonalActivity_bounds (hk : 0 < k) (h : 16 * k ≤ n) :
    0 ≤ ((diagonalActivity n k : ℚ) : ℝ) ∧
    4 / (n : ℝ) - 12 * k / (n : ℝ)^2 ≤ ((diagonalActivity n k : ℚ) : ℝ) ∧
    ((diagonalActivity n k : ℚ) : ℝ) ≤ 5 / (n : ℝ) := by
  have hn : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hkn : (16 : ℝ) * k ≤ n := by exact_mod_cast h
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  let r : ℝ := centralRight n k
  obtain ⟨_, hparR⟩ := central_sides_parity (show k ≤ n by omega)
  have hpar0 : (0 : ℝ) ≤ ((n - k) % 2 : ℕ) := Nat.cast_nonneg _
  have hpar1 : (↑((n - k) % 2 : ℕ) : ℝ) ≤ 1 := by
    exact_mod_cast (show (n - k) % 2 ≤ 1 by omega)
  have hrLower : (15 / 32 : ℝ) * n ≤ r := by dsimp [r]; linarith
  have hrUpper : r ≤ (n : ℝ) / 2 := by dsimp [r]; linarith
  have hr : 0 < r := lt_of_lt_of_le (by positivity) hrLower
  have hnum : 0 ≤ (n : ℝ) - 3 * k + 1 := by linarith
  have hloSq := pow_le_pow_left₀ (show 0 ≤ (15 / 32 : ℝ) * n by positivity) hrLower 2
  have hhiSq := pow_le_pow_left₀ hr.le hrUpper 2
  rw [cast_diagonalActivity (by omega)]
  change 0 ≤ ((n : ℝ) - 3 * k + 1) / r^2 ∧
    4 / (n : ℝ) - 12 * k / (n : ℝ)^2 ≤ ((n : ℝ) - 3 * k + 1) / r^2 ∧
    ((n : ℝ) - 3 * k + 1) / r^2 ≤ 5 / (n : ℝ)
  refine ⟨div_nonneg hnum (sq_nonneg _), ?_, ?_⟩
  · calc
      _ ≤ ((n : ℝ) - 3 * k + 1) / ((n : ℝ) / 2)^2 := by
        field_simp
        nlinarith
      _ ≤ _ := div_le_div_of_nonneg_left hnum (sq_pos_of_pos hr) hhiSq
  · calc
      _ ≤ (n : ℝ) / r^2 := div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
      _ ≤ _ := (div_le_div_iff₀ (sq_pos_of_pos hr) hn').2 (by nlinarith)

/-- The real-valued matching factor from the checked finite lower ratio. -/
def diagonalMatchingFactor (n k : ℕ) : ℝ :=
  let z : ℝ := (diagonalActivity n k : ℚ)
  (1 + z / (1 + z)^(2 * k))^(k * (k - 1))

private theorem diagonalMatchingFactor_pos {n k : ℕ}
    (hz : 0 ≤ ((diagonalActivity n k : ℚ) : ℝ)) :
    0 < diagonalMatchingFactor n k := by
  unfold diagonalMatchingFactor
  positivity

/-- The matching factor restores the linear correction, with a uniform cubic error. -/
private theorem log_diagonalMatchingFactor_lower (hk : 0 < k) (h : 16 * k ≤ n) :
    4 * (k : ℝ) * (k - 1) / n - 87 * (k : ℝ)^3 / (n : ℝ)^2 ≤
      Real.log (diagonalMatchingFactor n k) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  let z : ℝ := (diagonalActivity n k : ℚ)
  obtain ⟨hz, hzLo, hzHi⟩ := diagonalActivity_bounds hk h
  have hsq := pow_le_pow_left₀ hz hzHi 2
  rw [div_pow] at hsq
  have herror : ((2 : ℝ) * k + 1) * z^2 ≤ 75 * (k : ℝ) / (n : ℝ)^2 := by
    calc
      _ ≤ ((2 : ℝ) * k + 1) * (5 ^ 2 / (n : ℝ)^2) :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
      _ ≤ 3 * (k : ℝ) * (5 ^ 2 / (n : ℝ)^2) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring
  have hlog := log_one_add_discounted_lower (2 * k) hz
  push_cast at hlog
  have hper : 4 / (n : ℝ) - 87 * k / (n : ℝ)^2 ≤
      Real.log (1 + z / (1 + z)^(2 * k)) := by
    have heq : 87 * (k : ℝ) / (n : ℝ)^2 =
        12 * (k : ℝ) / (n : ℝ)^2 + 75 * (k : ℝ) / (n : ℝ)^2 := by ring
    rw [heq]
    change 4 / (n : ℝ) - 12 * k / (n : ℝ)^2 ≤ z at hzLo
    change z - ((2 : ℝ) * k + 1) * z^2 ≤ _ at hlog
    linarith only [hzLo, herror, hlog]
  unfold diagonalMatchingFactor
  rw [Real.log_pow]
  push_cast [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hk.ne')]
  have hK : 0 ≤ (k : ℝ) * (k - 1) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hper hK)
  calc
    _ ≤ 4 * (k : ℝ) * (k - 1) / n - 87 * ((k : ℝ) * (k - 1) * k) / (n : ℝ)^2 := by
      have hmono : (k : ℝ) * (k - 1) * k ≤ (k : ℝ)^3 := by
        nlinarith only [sq_nonneg (k : ℝ)]
      exact sub_le_sub_left (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hmono (by norm_num)) (sq_nonneg _)) _
    _ = _ := by ring

/-- The centered board gives the uniform logarithmic lower bound for `1 ≤ k ≤ n/16`. -/
private theorem log_centered_rookCount_div_scale_lower (hk : 0 < k) (h : 16 * k ≤ n) :
    -4 * (k : ℝ)^2 / n - 159 * (k : ℝ)^3 / (n : ℝ)^2 ≤
      Real.log ((rookCount (centeredDiagonal n k) : ℝ) / centeredScale n k) := by
  have h₃ : 3 * k ≤ n := by omega
  have hbase : (0 : ℝ) < diagonalBase n k := by exact_mod_cast diagonalBase_pos h₃
  have hscale : 0 < centeredScale n k := centeredScale_pos (by omega)
  have hnormalized := div_pos hbase hscale
  have hratio : diagonalMatchingFactor n k ≤
      (rookCount (centeredDiagonal n k) : ℝ) / diagonalBase n k := by
    have hc := (Rat.cast_le (K := ℝ)).2 (centered_rookCount_ratio_lower h₃)
    simpa [diagonalMatchingFactor] using hc
  have hfactor := diagonalMatchingFactor_pos (diagonalActivity_bounds hk h).1
  have hlog := Real.strictMonoOn_log.monotoneOn
    (show diagonalMatchingFactor n k ∈ Set.Ioi 0 from hfactor)
    (show (rookCount (centeredDiagonal n k) : ℝ) / diagonalBase n k ∈ Set.Ioi 0 from
      hfactor.trans_le hratio) hratio
  have hs :
      ((rookCount (centeredDiagonal n k) : ℝ) / diagonalBase n k) *
          ((diagonalBase n k : ℝ) / centeredScale n k) =
        (rookCount (centeredDiagonal n k) : ℝ) / centeredScale n k := by
    field_simp
  rw [← hs, Real.log_mul (hfactor.trans_le hratio).ne' hnormalized.ne']
  have heq :
      -4 * (k : ℝ)^2 / n - 159 * (k : ℝ)^3 / (n : ℝ)^2 =
        ((-8 * (k : ℝ)^2 + 4 * k) / n - 72 * (k : ℝ)^3 / (n : ℝ)^2) +
        (4 * (k : ℝ) * (k - 1) / n - 87 * (k : ℝ)^3 / (n : ℝ)^2) := by ring
  rw [heq, add_comm]
  exact add_le_add ((log_diagonalMatchingFactor_lower hk h).trans hlog)
    (log_diagonalBase_div_centeredScale_lower hk h)

end D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24
