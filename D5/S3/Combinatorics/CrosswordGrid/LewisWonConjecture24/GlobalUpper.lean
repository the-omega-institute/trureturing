/- GID: D5/S3/Combinatorics/CrosswordGrid/LewisWonConjecture24/GlobalUpper
   generality: I
   mirror-B: none(waiver:covered-by-lewis-won-conjecture-2-4-blueprint)
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: A uniform upper bound for every board in the sparse window. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.Definitions
import D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.LineAggregation
import D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.DefectAbsorption

open scoped BigOperators Nat
open D5.S3.Combinatorics.CrosswordRookCounts

open private rookCount_univ from
  D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.SparseRooks

open private residual_base_of_word_totals from
  D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.PlacementUpper

open private rookCount_le_ranked_degree_product from
  D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.ChoiceBound

open private blackCount_transpose interval_word_defect from
  D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.Defect

open private special_rows_le_blackCount special_cols_le_blackCount single_rows_le_blackCount across_words_le_blackCount_add_special special_row_words_pos total_across_words_ge_size word_totals_eq_of_rookCount_pos from
  D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.GridTotals

open private across_factors_le down_factors_eq_transpose from
  D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.LineAggregation

open private absorb_line_defects from
  D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.DefectAbsorption

namespace D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24

variable {n : ℕ}

private theorem factorial_le_base_mul_pow {m q n : ℕ} (hq : q ≤ m) (hm : m ≤ n) :
    (m ! : ℝ) ≤ (q ! : ℝ) * (n : ℝ) ^ (m - q) := by
  have h (t : ℕ) (ht : q + t ≤ n) : (q + t)! ≤ q ! * n ^ t := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [← Nat.add_assoc, Nat.factorial_succ, pow_succ, ← mul_assoc]
      exact (Nat.mul_le_mul (show q + t + 1 ≤ n by omega) (ih (by omega))).trans_eq (by ring)
  exact_mod_cast (show m ! ≤ q ! * n ^ (m - q) from by
    simpa only [Nat.add_sub_of_le hq] using h (m - q) (by omega))

private theorem normalize_word_powers {n k d : ℕ} (hn : 0 < n) (hd : d ≤ k) :
    (n : ℝ) ^ (3 * k + d) * (1 / 4 : ℝ) ^ (2 * d) =
      ((n : ℝ) / 2) ^ (4 * k) * (16 / (n : ℝ)) ^ (k - d) := by
  let δ := k - d
  have hexp : 4 * k = (3 * k + d) + δ := by omega
  have htwo : (2 : ℝ) ^ (4 * k) = 4 ^ (2 * d) * 16 ^ δ := by
    have h4 : (2 : ℝ) ^ 2 = 4 := by norm_num
    have h16 : (2 : ℝ) ^ 4 = 16 := by norm_num
    rw [← h16, ← h4, ← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    omega
  have hnum : (n : ℝ) ^ (4 * k) = (n : ℝ) ^ (3 * k + d) * (n : ℝ) ^ δ := by
    rw [hexp, pow_add]
  change _ = ((n : ℝ) / 2) ^ (4 * k) * (16 / (n : ℝ)) ^ δ
  simp only [div_pow, one_pow, htwo, hnum]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

private theorem rookCount_sparse_upper_of_pos (W : Finset (Cell n)) (k : ℕ)
    (hblack : blackCount W = k) (hk : 0 < k) (hs : 4096 * k ≤ n) :
    (rookCount W : ℝ) ≤ ((n : ℝ) / 2) ^ (4 * k) * ((n - 3 * k)! : ℝ) *
      Real.exp (-4 * (k : ℝ)^2 / n + 904 * (k : ℝ)^3 / (n : ℝ)^2) := by
  have hn : 0 < n := by omega
  by_cases hzero : rookCount W = 0
  · rw [hzero, Nat.cast_zero]
    positivity
  let T := transposeGrid W
  have hbT : blackCount T = k := (blackCount_transpose W).trans hblack
  have htr : ordinaryRows T = ordinaryCols W := by ext i; simp [T]
  have htc : ordinaryCols T = ordinaryRows W := by ext i; simp [T]
  have htw : Fintype.card (AcrossWords T) = Fintype.card (DownWords W) :=
    (Fintype.card_congr (downWordTranspose W)).symm
  let r := ((ordinaryRows W)ᶜ).card
  let c := ((ordinaryCols W)ᶜ).card
  let A := Fintype.card (AcrossWords W)
  let D := Fintype.card (DownWords W)
  have hr : r ≤ k := hblack ▸ special_rows_le_blackCount W
  have hc : c ≤ k := hblack ▸ special_cols_le_blackCount W
  have hr' : (ordinaryRows W).card + r = n := by simp [r]
  have hc' : (ordinaryCols W).card + c = n := by simp [c]
  have hA' : A ≤ k + r := hblack ▸ across_words_le_blackCount_add_special W
  have hD' : D ≤ k + c := by
    simpa only [htr, htw, hbT] using across_words_le_blackCount_add_special T
  have hge := total_across_words_ge_size W (by omega)
  have he := word_totals_eq_of_rookCount_pos W (Nat.pos_of_ne_zero hzero)
  let d := (ordinaryRows W).card + A - n
  have hA : (ordinaryRows W).card + A = n + d := by dsimp [d, A]; omega
  have hD : (ordinaryCols W).card + D = n + d := by exact he.symm.trans hA
  have hDT : (ordinaryRows T).card + Fintype.card (AcrossWords T) = n + d := by
    rwa [htr, htw]
  obtain ⟨hd, hdef, hP⟩ := interval_word_defect W d hA hD
  rw [hblack] at hd hdef hP
  let a := (singleRows W).card
  let b := (singleRows T).card
  let J := rowExcess W + rowExcess T
  let P := exceptionalWords W + exceptionalWords T
  let m := n - r - c - d
  let q := n - 3 * k
  have ha : a ≤ k := hblack ▸ single_rows_le_blackCount W
  have hb : b ≤ k := hbT ▸ single_rows_le_blackCount T
  have hm : q ≤ m := by dsimp [q, m]; omega
  have hmn : m ≤ n := by dsimp [m]; omega
  have hpow : m - q + A + D = 3 * k + d := by dsimp [m, q]; omega
  have hs' : 256 * k ≤ n := by omega
  obtain ⟨hrow, hcol⟩ := residual_base_of_word_totals W d hA hD (by change r + c + d ≤ n; omega)
  have hcount := rookCount_le_ranked_degree_product W m k hn hrow hcol
    (by change A ≤ 2 * k; omega) (by change D ≤ 2 * k; omega)
  dsimp only at hcount
  rw [down_factors_eq_transpose] at hcount
  change (rookCount W : ℝ) ≤ (m ! : ℝ) * (∏ w, acrossFactor W k w) *
    (∏ w, acrossFactor T k w) at hcount
  have hAcross := across_factors_le W hn hs' ha hc hA
    (fun _ hi => special_row_words_pos W (by omega) hi)
  have hDown := across_factors_le T hn hs' hb (by rwa [htc]) hDT
    (fun _ hi => special_row_words_pos T (by omega) hi)
  dsimp only at hAcross hDown
  rw [htw] at hDown
  let L := -2 * (a : ℝ)^2 / n + 452 * (a : ℝ) * ((k : ℝ) / n)^2 +
    256 * (exceptionalWords W : ℝ) * k / n
  let R := -2 * (b : ℝ)^2 / n + 452 * (b : ℝ) * ((k : ℝ) / n)^2 +
    256 * (exceptionalWords T : ℝ) * k / n
  let x := -2 * ((a : ℝ)^2 + (b : ℝ)^2) / n +
    452 * ((a : ℝ) + b) * ((k : ℝ) / n)^2 + 256 * (P : ℝ) * k / n
  have hx : L + R = x := by dsimp [L, R, x, P]; push_cast; ring
  have hfactor (V : Finset (Cell n)) : 0 ≤ ∏ w, acrossFactor V k w :=
    Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _
  have hcombine := mul_le_mul (mul_le_mul (factorial_le_base_mul_pow hm hmn)
      hAcross (hfactor W) (by positivity)) hDown (hfactor T) (by positivity)
  let B := ((n : ℝ) / 2) ^ (4 * k) * (q ! : ℝ)
  calc
    _ ≤ ((q ! : ℝ) * (n : ℝ) ^ (m - q)) *
          ((n : ℝ) ^ A * (1 / 4) ^ d * (2 / 3) ^ rowExcess W * Real.exp L) *
          ((n : ℝ) ^ D * (1 / 4) ^ d * (2 / 3) ^ rowExcess T * Real.exp R) :=
      hcount.trans hcombine
    _ = B * ((16 / (n : ℝ)) ^ (k - d) * (2 / 3) ^ J * Real.exp x) := by
      calc
        _ = (q ! : ℝ) * ((n : ℝ) ^ (m - q + A + D) * (1 / 4) ^ (d + d)) *
              (2 / 3) ^ J * Real.exp (L + R) := by
          rw [show J = rowExcess W + rowExcess T from rfl, Real.exp_add L R]
          simp only [pow_add]
          ring
        _ = _ := by
          rw [hpow, show d + d = 2 * d by omega, normalize_word_powers hn hd, hx]
          unfold B
          ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (absorb_line_defects hk hs ha hb hdef hP) (by dsimp [B]; positivity)

/-- With no black cells the count is exactly the factorial of the board size. -/
private theorem rookCount_of_blackCount_zero (W : Finset (Cell n)) (h : blackCount W = 0) :
    rookCount W = n ! := by
  have he : Wᶜ = ∅ := Finset.card_eq_zero.mp h
  have hW : W = Finset.univ := by simpa using congrArg (fun s : Finset (Cell n) => sᶜ) he
  rw [hW, rookCount_univ]

/-- Upper bound uniform over boards with k black cells, including boards with no placement. -/
private theorem rookCount_sparse_upper (W : Finset (Cell n)) (k : ℕ)
    (hblack : blackCount W = k) (hs : 4096 * k ≤ n) :
    (rookCount W : ℝ) ≤ ((n : ℝ) / 2) ^ (4 * k) * ((n - 3 * k)! : ℝ) *
      Real.exp (-4 * (k : ℝ)^2 / n + 904 * (k : ℝ)^3 / (n : ℝ)^2) := by
  obtain rfl | hk := Nat.eq_zero_or_pos k
  · simp [rookCount_of_blackCount_zero W hblack]
  · exact rookCount_sparse_upper_of_pos W k hblack hk hs

/-- The paper's proposed upper bound is strict for positive k in this range. -/
private theorem rookCount_sparse_lt_baseline (W : Finset (Cell n)) (k : ℕ)
    (hblack : blackCount W = k) (hk : 0 < k) (hs : 4096 * k ≤ n) :
    (rookCount W : ℝ) < ((n : ℝ) / 2) ^ (4 * k) * ((n - 3 * k)! : ℝ) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hq : (0 : ℝ) < ((n - 3 * k)! : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hs' : 4096 * (k : ℝ) ≤ n := by exact_mod_cast hs
  have hneg : -4 * (k : ℝ)^2 / n + 904 * (k : ℝ)^3 / (n : ℝ)^2 < 0 := by
    apply (lt_of_mul_lt_mul_right · (sq_nonneg (n : ℝ)))
    have he : (-4 * (k : ℝ)^2 / n + 904 * (k : ℝ)^3 / (n : ℝ)^2) * (n : ℝ)^2 =
        (k : ℝ)^2 * (904 * (k : ℝ) - 4 * n) := by
      field_simp
      ring
    rw [he, zero_mul]
    exact mul_neg_of_pos_of_neg (sq_pos_of_pos hk') (by linarith)
  exact (rookCount_sparse_upper W k hblack hs).trans_lt (by
    simpa only [mul_one] using
      mul_lt_mul_of_pos_left (Real.exp_lt_one_iff.mpr hneg)
        (show 0 < ((n : ℝ) / 2) ^ (4 * k) * ((n - 3 * k)! : ℝ) by positivity))

/-- Logarithmic form for boards that admit a complete placement. -/
private theorem log_rookCount_sparse_upper (W : Finset (Cell n)) (k : ℕ)
    (hblack : blackCount W = k) (hk : 0 < k) (hs : 4096 * k ≤ n)
    (hcount : 0 < rookCount W) :
    Real.log ((rookCount W : ℝ) / (((n : ℝ) / 2) ^ (4 * k) * ((n - 3 * k)! : ℝ))) ≤
      -4 * (k : ℝ)^2 / n + 904 * (k : ℝ)^3 / (n : ℝ)^2 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hq : (0 : ℝ) < ((n - 3 * k)! : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hden : 0 < ((n : ℝ) / 2) ^ (4 * k) * ((n - 3 * k)! : ℝ) := by positivity
  rw [← Real.log_exp (-4 * (k : ℝ)^2 / n + 904 * (k : ℝ)^3 / (n : ℝ)^2)]
  apply Real.log_le_log (div_pos (by exact_mod_cast hcount) hden)
  exact (div_le_iff₀ hden).2 ((rookCount_sparse_upper W k hblack hs).trans_eq (mul_comm _ _))

end D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24
