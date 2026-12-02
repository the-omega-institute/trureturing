/- GID: D5/S3/ArithSums/ShiftedFloorProductGrowth
   generality: G
   mirror-B: D5/B/S3/ArithSums/ShiftedFloorProductGrowth
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Logarithmic growth and generating-function radii for shifted floor products. -/

import D5.S3.ArithSums.A400361PillaiMean
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.RadiusLiminf

/-! # Shifted floor products and their exponential growth -/

namespace D5.S3.ArithSums.ShiftedFloorProductGrowth

open Filter Finset Topology
open scoped BigOperators NNReal ENNReal

/-- The A207645 entry, with zero extension beyond the row. -/
def triangle (r k : ℕ) : ℕ :=
  ∏ i ∈ range k, (r / (i + 1) - 1)

/-- The right border of A207645. -/
def fullRow (r : ℕ) : ℕ := triangle r (r / 2)

/-- The source weight at index `j = i + 2`. -/
noncomputable def beta (i : ℕ) : ℝ :=
  Real.log ((i : ℝ) + 2) - Real.log ((i : ℝ) + 1)

/-- The source exponential growth constant in logarithmic coordinates. -/
noncomputable def d : ℝ := ∑' i : ℕ, beta i / ((i : ℝ) + 3)

private theorem factor_pos (r k i : ℕ) (hk : k ≤ r / 2) (hi : i < k) :
    0 < r / (i + 1) - 1 := by
  have hq : 2 ≤ r / (i + 1) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  omega

private theorem triangle_pos (r k : ℕ) (hk : k ≤ r / 2) :
    0 < triangle r k :=
  prod_pos fun i hi => factor_pos r k i hk (mem_range.mp hi)

private theorem triangle_eq_zero (r k : ℕ) (hk : r / 2 < k) : triangle r k = 0 := by
  have hq : ¬ 2 ≤ r / (r / 2 + 1) := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    omega
  unfold triangle
  exact prod_eq_zero (mem_range.mpr hk) (by omega)

private theorem sum_beta (q : ℕ) :
    (∑ i ∈ range q, beta i) = Real.log ((q : ℝ) + 1) := by
  simpa [beta, Nat.cast_add, add_assoc, one_add_one_eq_two] using
    (sum_range_sub (fun i : ℕ => Real.log ((i : ℝ) + 1)) q)

private theorem log_layers (r k : ℕ) (hk : k ≤ r / 2) :
    Real.log (triangle r k : ℝ) =
      ∑ i ∈ range r, ((min k (r / (i + 3)) : ℕ) : ℝ) * beta i := by
  rw [triangle, Nat.cast_prod (R := ℝ) (fun i : ℕ => r / (i + 1) - 1) (range k),
    Real.log_prod]
  · calc
      _ = ∑ j ∈ range k, ∑ i ∈ range r,
              if i + 3 ≤ r / (j + 1) then beta i else 0 := by
        apply sum_congr rfl
        intro j hj
        have hq := factor_pos r k j hk (mem_range.mp hj)
        have hqr := Nat.div_le_self r (j + 1)
        have hs : (range r).filter (fun i => i + 3 ≤ r / (j + 1)) =
            range (r / (j + 1) - 2) := by
          ext i
          simp only [mem_filter, mem_range]
          omega
        rw [← sum_filter, hs, sum_beta]
        have he : r / (j + 1) - 2 + 1 = r / (j + 1) - 1 := by omega
        rw [← he, Nat.cast_add, Nat.cast_one]
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro i _
        have hs : (range k).filter (fun j => i + 3 ≤ r / (j + 1)) =
            range (min k (r / (i + 3))) := by
          ext j
          simp only [mem_filter, mem_range, lt_min_iff]
          have he : j < r / (i + 3) ↔ j + 1 ≤ r / (i + 3) := by omega
          rw [he, Nat.le_div_iff_mul_le (by omega : 0 < j + 1),
            Nat.le_div_iff_mul_le (by omega : 0 < i + 3), mul_comm (i + 3)]
        rw [← sum_filter, hs]
        simp
  · intro j hj
    exact Nat.cast_ne_zero.mpr (factor_pos r k j hk (mem_range.mp hj)).ne'

private theorem layer_summable (r k : ℕ) :
    Summable (fun i : ℕ => ((min k (r / (i + 3)) : ℕ) : ℝ) * beta i) := by
  apply summable_of_ne_finset_zero (s := range r)
  intro i hi
  simp only [mem_range, not_lt] at hi
  simp [Nat.div_eq_of_lt (show r < i + 3 by omega)]

/-- Count the factors that reach each successive logarithmic weight. -/
theorem log_identity (r k : ℕ) (hk : k ≤ r / 2) :
    Real.log (triangle r k : ℝ) =
      ∑' i : ℕ, ((min k (r / (i + 3)) : ℕ) : ℝ) * beta i := by
  rw [log_layers r k hk, tsum_eq_sum (s := range r)]
  intro i hi
  simp only [mem_range, not_lt] at hi
  simp [Nat.div_eq_of_lt (show r < i + 3 by omega)]

private theorem beta_bounds (i : ℕ) : 0 ≤ beta i ∧ beta i ≤ 1 / ((i : ℝ) + 1) := by
  constructor
  · exact sub_nonneg.mpr (Real.log_le_log (by positivity) (by linarith))
  · have h := Real.log_le_sub_one_of_pos
      (show 0 < ((i : ℝ) + 2) / ((i : ℝ) + 1) by positivity)
    rw [Real.log_div (by positivity) (by positivity)] at h
    have he : ((i : ℝ) + 2) / ((i : ℝ) + 1) - 1 = 1 / ((i : ℝ) + 1) := by
      field_simp
      ring
    rwa [he] at h

private theorem beta_kernel_bound (i : ℕ) :
    beta i / ((i : ℝ) + 3) ≤ 1 / (((i : ℝ) + 1) * ((i : ℝ) + 2)) := by
  calc
    _ ≤ (1 / ((i : ℝ) + 1)) / ((i : ℝ) + 3) :=
      div_le_div_of_nonneg_right (beta_bounds i).2 (by positivity)
    _ ≤ (1 / ((i : ℝ) + 1)) / ((i : ℝ) + 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    _ = _ := by rw [div_div]

private theorem summable_d : Summable (fun i : ℕ => beta i / ((i : ℝ) + 3)) :=
  A400361PillaiMean.hasSum_kernel_one.summable.of_norm_bounded fun i => by
    rw [Real.norm_of_nonneg (div_nonneg (beta_bounds i).1 (by positivity))]
    exact beta_kernel_bound i

private theorem layer_le_third (r i : ℕ) : r / (i + 3) ≤ r / 3 := by
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 3)).mpr
  calc
    r / (i + 3) * 3 ≤ r / (i + 3) * (i + 3) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ r := Nat.div_mul_le_self _ _

private theorem fullRow_log (r : ℕ) :
    Real.log (fullRow r : ℝ) = ∑' i : ℕ, ((r / (i + 3) : ℕ) : ℝ) * beta i := by
  rw [fullRow, log_identity r (r / 2) le_rfl]
  apply tsum_congr
  intro i
  rw [min_eq_right ((layer_le_third r i).trans (by omega))]

private theorem floor_le (r i : ℕ) : ((r / (i + 3) : ℕ) : ℝ) ≤ (r : ℝ) / ((i : ℝ) + 3) := by
  apply (le_div_iff₀ (by positivity)).mpr
  exact_mod_cast Nat.div_mul_le_self r (i + 3)

private theorem layer_le (r k i : ℕ) :
    ((min k (r / (i + 3)) : ℕ) : ℝ) * beta i ≤ (r : ℝ) * (beta i / ((i : ℝ) + 3)) := by
  have hmin : ((min k (r / (i + 3)) : ℕ) : ℝ) ≤ ((r / (i + 3) : ℕ) : ℝ) := by
    exact_mod_cast min_le_right k (r / (i + 3))
  calc
    _ ≤ ((r : ℝ) / ((i : ℝ) + 3)) * beta i :=
      mul_le_mul_of_nonneg_right (hmin.trans (floor_le r i)) (beta_bounds i).1
    _ = _ := by ring

private theorem triangle_log_upper (r k : ℕ) (hk : k ≤ r / 2) :
    Real.log (triangle r k : ℝ) ≤ (r : ℝ) * d := by
  rw [log_identity r k hk, d, ← tsum_mul_left]
  exact (layer_summable r k).tsum_le_tsum (layer_le r k) (summable_d.mul_left _)

private theorem fullRow_limit :
    Tendsto (fun r : ℕ => Real.log (fullRow r : ℝ) / r) atTop (𝓝 d) := by
  let term (r i : ℕ) : ℝ := ((r / (i + 3) : ℕ) : ℝ) / (r : ℝ) * beta i
  have hpoint (i : ℕ) : Tendsto (fun r : ℕ => term r i) atTop
      (𝓝 (beta i / ((i : ℝ) + 3))) := by
    convert (A400361PillaiMean.quotient_ratio_limit (i + 3)).mul_const (beta i) using 1
    simp only [Nat.cast_add, Nat.cast_ofNat]
    ring
  have hbound : ∀ᶠ r : ℕ in atTop, ∀ i : ℕ,
      ‖term r i‖ ≤ 1 / (((i : ℝ) + 1) * ((i : ℝ) + 2)) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with r hr i
    have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
    have hnonneg := (beta_bounds i).1
    rw [Real.norm_of_nonneg (show 0 ≤ term r i from by dsimp [term]; positivity)]
    refine le_trans ?_ (beta_kernel_bound i)
    calc
      term r i ≤ ((r : ℝ) / ((i : ℝ) + 3)) / (r : ℝ) * beta i :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (floor_le r i) hr'.le) hnonneg
      _ = _ := by field_simp
  have ht := tendsto_tsum_of_dominated_convergence
    A400361PillaiMean.hasSum_kernel_one.summable hpoint hbound
  have he (r : ℕ) : (∑' i : ℕ, term r i) = Real.log (fullRow r : ℝ) / r := by
    rw [fullRow_log, ← tsum_div_const]
    apply tsum_congr
    intro i
    dsimp [term]
    ring
  simpa only [he, d] using ht

/-- The defining series converges, bounds the border logarithms, and is their normalized limit. -/
theorem fullRow_growth :
    HasSum (fun i : ℕ => beta i / ((i : ℝ) + 3)) d ∧
      (∀ r : ℕ, Real.log (fullRow r : ℝ) ≤ (r : ℝ) * d) ∧
      Tendsto (fun r : ℕ => Real.log (fullRow r : ℝ) / r) atTop (𝓝 d) :=
  ⟨summable_d.hasSum, fun r => triangle_log_upper r (r / 2) le_rfl, fullRow_limit⟩

/-- A207643, the sum along row `n`. -/
def rowSum (n : ℕ) : ℕ := ∑ k ∈ range (n / 2 + 1), triangle n k

/-- A207644, with row and column indices satisfying `r + k = n + 1`
and the source's upper column bound `n / 2`. -/
def antidiagonalSum (n : ℕ) : ℕ :=
  ∑ k ∈ range (n / 2 + 1), triangle (n + 1 - k) k

private theorem d_nonneg : 0 ≤ d :=
  tsum_nonneg fun i => div_nonneg (beta_bounds i).1 (by positivity)

private theorem beta_zero : beta 0 = Real.log 2 := by simp [beta]

private theorem tail_le_log_two : d - Real.log 2 / 3 ≤ Real.log 2 := by
  let w (i : ℕ) := beta i / ((i : ℝ) + 3)
  let g (i : ℕ) : ℝ := 1 / (((i : ℝ) + 1) * ((i : ℝ) + 2))
  have hw : Summable w := summable_d
  have hg : HasSum g 1 := A400361PillaiMean.hasSum_kernel_one
  have hs := ((summable_nat_add_iff 1).mpr hw).tsum_le_tsum
    (fun i => beta_kernel_bound (i + 1)) ((summable_nat_add_iff 1).mpr hg.summable)
  change (∑' i : ℕ, w (i + 1)) ≤ ∑' i : ℕ, g (i + 1) at hs
  have hew : d = w 0 + ∑' i : ℕ, w (i + 1) := hw.tsum_eq_zero_add
  have heg : (1 : ℝ) = g 0 + ∑' i : ℕ, g (i + 1) := hg.tsum_eq ▸ hg.summable.tsum_eq_zero_add
  have hlog := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
  have hw0 : w 0 = Real.log 2 / 3 := by simp [w, beta_zero]
  have hg0 : g 0 = 1 / 2 := by norm_num [g]
  rw [hw0] at hew
  rw [hg0] at heg
  norm_num at hlog
  linarith only [hew, heg, hlog, hs]

private theorem antidiagonal_log_upper (n k : ℕ) (hkn : k ≤ n / 2)
    (hk : k ≤ (n + 1 - k) / 2) :
    Real.log (triangle (n + 1 - k) k : ℝ) ≤ (3 / 4) * ((n : ℝ) + 1) * d := by
  let r := n + 1 - k
  change Real.log (triangle r k : ℝ) ≤ _
  have hsum : (r : ℝ) + (k : ℝ) = (n : ℝ) + 1 := by
    exact_mod_cast Nat.sub_add_cancel (show k ≤ n + 1 by omega)
  by_cases hr : (r : ℝ) ≤ (3 / 4) * ((n : ℝ) + 1)
  · exact (triangle_log_upper r k hk).trans (mul_le_mul_of_nonneg_right hr d_nonneg)
  · have hr' : 0 ≤ (r : ℝ) - (3 / 4) * ((n : ℝ) + 1) := sub_nonneg.mpr (le_of_not_ge hr)
    have hw := mul_le_mul_of_nonneg_left tail_le_log_two hr'
    rw [log_identity r k hk, (layer_summable r k).tsum_eq_zero_add]
    have hzero : ((min k (r / (0 + 3)) : ℕ) : ℝ) * beta 0 ≤ (k : ℝ) * Real.log 2 := by
      rw [beta_zero]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_left k (r / (0 + 3)))
        (Real.log_nonneg (by norm_num))
    have htail := ((summable_nat_add_iff 1).mpr (layer_summable r k)).tsum_le_tsum
      (fun i => layer_le r k (i + 1)) ((summable_nat_add_iff 1).mpr (summable_d.mul_left (r : ℝ)))
    rw [tsum_mul_left] at htail
    have hd : d = beta 0 / ((0 : ℝ) + 3) +
        ∑' i : ℕ, beta (i + 1) / (((i + 1 : ℕ) : ℝ) + 3) := by
      simpa only [d, Nat.cast_zero] using summable_d.tsum_eq_zero_add
    rw [beta_zero, zero_add] at hd
    nlinarith [congrArg (fun x : ℝ => x * Real.log 2) hsum]

private def diagonalColumn (n : ℕ) : ℕ := (n + 2) / 4

private def diagonalRow (n : ℕ) : ℕ := n + 1 - diagonalColumn n

private theorem diagonal_log_eq (n : ℕ) :
    Real.log (triangle (diagonalRow n) (diagonalColumn n) : ℝ) =
      Real.log (fullRow (diagonalRow n) : ℝ) := by
  unfold diagonalRow diagonalColumn
  rw [log_identity _ _ (by omega), fullRow_log]
  apply tsum_congr
  intro i
  rw [min_eq_right ((layer_le_third _ i).trans (by omega))]

private theorem sum_pos {n : ℕ} {f : ℕ → ℕ} (h : 0 < f 0) :
    0 < ∑ k ∈ range (n / 2 + 1), f k :=
  h.trans_le (single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega)))

private theorem rowSum_pos (n : ℕ) : 0 < rowSum n :=
  sum_pos (triangle_pos n 0 (Nat.zero_le _))

private theorem antidiagonalSum_pos (n : ℕ) : 0 < antidiagonalSum n :=
  sum_pos (triangle_pos (n + 1 - 0) 0 (Nat.zero_le _))

private theorem log_sum_upper {n : ℕ} {f : ℕ → ℕ} {x : ℝ}
    (hf : 0 < ∑ k ∈ range (n / 2 + 1), f k)
    (h : ∀ k ≤ n / 2, f k ≠ 0 → Real.log (f k : ℝ) ≤ x) :
    Real.log (((∑ k ∈ range (n / 2 + 1), f k : ℕ)) : ℝ) ≤
      x + Real.log ((n : ℝ) + 1) := by
  have hs : ((∑ k ∈ range (n / 2 + 1), f k : ℕ) : ℝ) ≤ ((n : ℝ) + 1) * Real.exp x := by
    rw [Nat.cast_sum]
    calc
      _ ≤ ∑ _ ∈ range (n / 2 + 1), Real.exp x := by
        apply sum_le_sum
        intro k hk
        by_cases hz : f k = 0
        · simp [hz, (Real.exp_pos x).le]
        have hpos : 0 < f k := Nat.pos_of_ne_zero hz
        exact (Real.log_le_iff_le_exp (by exact_mod_cast hpos)).mp
          (h k (by have := mem_range.mp hk; omega) hz)
      _ ≤ _ := by
        simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        gcongr
        exact_mod_cast Nat.div_le_self n 2
  have hl := Real.log_le_log (by exact_mod_cast hf) hs
  rw [Real.log_mul (by positivity) (Real.exp_ne_zero x), Real.log_exp] at hl
  exact (add_comm (Real.log ((n : ℝ) + 1)) x) ▸ hl

private theorem additive_ratio (c : ℕ) :
    Tendsto (fun n : ℕ => ((n : ℝ) + c) / n) atTop (𝓝 1) := by
  have ht := (tendsto_const_nhds (x := (1 : ℝ))).add
    ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (c : ℝ))
  simp only [mul_zero, add_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  rw [add_div, div_self (by positivity)]
  ring

private theorem log_error_limit :
    Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) / n) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, Nat.cast_add, Nat.cast_one] using
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have ht := h.mul (additive_ratio 1)
  simp only [zero_mul, Nat.cast_one] at ht
  apply ht.congr'
  exact Eventually.of_forall fun n => by
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp

private theorem rowSum_log_limit :
    Tendsto (fun n : ℕ => Real.log (rowSum n : ℝ) / n) atTop (𝓝 d) := by
  have hu := (tendsto_const_nhds (x := d)).add log_error_limit
  simp only [add_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' fullRow_growth.2.2 hu
  · exact Eventually.of_forall fun n => by
      refine div_le_div_of_nonneg_right (Real.log_le_log ?_ ?_) (by positivity)
      · exact_mod_cast triangle_pos n (n / 2) le_rfl
      · exact_mod_cast (single_le_sum (f := triangle n) (fun _ _ => Nat.zero_le _)
          (mem_range.mpr (Nat.lt_succ_self (n / 2))))
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hu := log_sum_upper (rowSum_pos n)
      (fun k hk _ => triangle_log_upper n k hk)
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    calc
      _ ≤ ((n : ℝ) * d + Real.log ((n : ℝ) + 1)) / n :=
        div_le_div_of_nonneg_right hu hn'.le
      _ = _ := by rw [add_div]; field_simp

private theorem diagonalRow_ratio :
    Tendsto (fun n : ℕ => (diagonalRow n : ℝ) / n) atTop (𝓝 (3 / 4 : ℝ)) := by
  have hc := (A400361PillaiMean.quotient_ratio_limit 4).comp (tendsto_add_atTop_nat 2)
  have h := (additive_ratio 1).sub (hc.mul (additive_ratio 2))
  norm_num at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hk : diagonalColumn n ≤ n + 1 := by unfold diagonalColumn; omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  dsimp [Function.comp_def] at *
  rw [diagonalRow, Nat.cast_sub hk, Nat.cast_add, Nat.cast_one, sub_div]
  unfold diagonalColumn
  field_simp

private theorem diagonalRow_atTop : Tendsto diagonalRow atTop atTop :=
  tendsto_atTop_mono (f := fun n : ℕ => n / 2)
    (fun n => by unfold diagonalRow diagonalColumn; omega) (Nat.tendsto_div_const_atTop (by decide))

private theorem antidiagonalSum_log_limit :
    Tendsto (fun n : ℕ => Real.log (antidiagonalSum n : ℝ) / n) atTop (𝓝 ((3 / 4) * d)) := by
  have hl := (fullRow_growth.2.2.comp diagonalRow_atTop).mul diagonalRow_ratio
  have hu := ((additive_ratio 1).const_mul ((3 / 4) * d)).add log_error_limit
  rw [mul_comm d] at hl
  simp only [mul_one, add_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · exact Eventually.of_forall fun n => by
      have hpos : (diagonalRow n : ℝ) ≠ 0 := by
        exact_mod_cast (show diagonalRow n ≠ 0 by unfold diagonalRow diagonalColumn; omega)
      change Real.log (fullRow (diagonalRow n) : ℝ) / (diagonalRow n : ℝ) *
        ((diagonalRow n : ℝ) / n) ≤ _
      rw [div_mul_div_cancel₀ hpos, ← diagonal_log_eq]
      refine div_le_div_of_nonneg_right (Real.log_le_log ?_ ?_) (by positivity)
      · exact_mod_cast triangle_pos (diagonalRow n) (diagonalColumn n)
          (by unfold diagonalRow diagonalColumn; omega)
      · exact_mod_cast (single_le_sum (f := fun k => triangle (n + 1 - k) k)
          (fun _ _ => Nat.zero_le _)
          (mem_range.mpr (show diagonalColumn n < n / 2 + 1 by unfold diagonalColumn; omega)))
  · exact Eventually.of_forall fun n => by
      have hu := log_sum_upper (antidiagonalSum_pos n) (fun k hk hz => by
        apply antidiagonal_log_upper n k hk
        exact le_of_not_gt fun h => hz (triangle_eq_zero _ _ h))
      change Real.log (antidiagonalSum n : ℝ) / n ≤
        ((3 / 4) * d) * (((n : ℝ) + (1 : ℕ)) / n) + Real.log ((n : ℝ) + 1) / n
      calc
        _ ≤ ((3 / 4) * ((n : ℝ) + 1) * d + Real.log ((n : ℝ) + 1)) / n :=
          div_le_div_of_nonneg_right hu (Nat.cast_nonneg n)
        _ = _ := by rw [Nat.cast_one]; ring

private theorem root_limit {a : ℕ → ℕ} {l : ℝ} (hpos : ∀ n, 0 < a n)
    (h : Tendsto (fun n : ℕ => Real.log (a n : ℝ) / n) atTop (𝓝 l)) :
    Tendsto (fun n : ℕ => (a n : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 (Real.exp l)) := by
  apply (Real.continuous_exp.continuousAt.tendsto.comp h).congr'
  exact Eventually.of_forall fun n => by
    simp only [Function.comp_apply]
    rw [Real.rpow_def_of_pos (by exact_mod_cast hpos n)]
    congr 1
    ring

private theorem border_log_limit (e : ℕ) :
    Tendsto (fun n : ℕ => Real.log (fullRow (2 * n + e) : ℝ) / n) atTop (𝓝 (2 * d)) := by
  have ht : Tendsto (fun n : ℕ => 2 * n + e) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun n => by simp only [id_eq]; omega) tendsto_id
  have hratio : Tendsto (fun n : ℕ => ((2 * n + e : ℕ) : ℝ) / n) atTop (𝓝 2) := by
    have h := (tendsto_const_nhds (x := (2 : ℝ))).add
      (tendsto_one_div_atTop_nhds_zero_nat.const_mul (e : ℝ))
    simp only [mul_zero, add_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    push_cast
    field_simp
  have h := (fullRow_growth.2.2.comp ht).mul hratio
  rw [mul_comm d] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  simp only [Function.comp_apply]
  have hn' : ((2 * n + e : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (show 2 * n + e ≠ 0 by omega)
  rw [div_mul_div_cancel₀ hn']

private theorem radius_eq {a : ℕ → ℕ} {l : ℝ}
    (h : Tendsto (fun n : ℕ => (a n : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 (Real.exp l))) :
    (FormalMultilinearSeries.ofScalars ℝ (fun n => (a n : ℝ))).radius =
      ENNReal.ofReal (Real.exp (-l)) := by
  let p := FormalMultilinearSeries.ofScalars ℝ (fun n => (a n : ℝ))
  have h' : Tendsto (fun n => ((‖p n‖₊ ^ (1 / (n : ℝ)) : ℝ≥0) : ℝ≥0∞)) atTop
      (𝓝 (ENNReal.ofReal (Real.exp l))) := by
    apply (ENNReal.tendsto_ofReal h).congr'
    exact Eventually.of_forall fun n => by
      have hn : (‖p n‖₊ : ℝ) = (a n : ℝ) := by
        rw [coe_nnnorm]
        change ‖FormalMultilinearSeries.ofScalars ℝ (fun m => (a m : ℝ)) n‖ = _
        rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_of_nonneg (Nat.cast_nonneg _)]
      change ENNReal.ofReal ((a n : ℝ) ^ (1 / (n : ℝ))) =
        ((‖p n‖₊ ^ (1 / (n : ℝ)) : ℝ≥0) : ℝ≥0∞)
      calc
        _ = ENNReal.ofReal ((‖p n‖₊ ^ (1 / (n : ℝ)) : ℝ≥0) : ℝ) := by
          rw [NNReal.coe_rpow, hn]
        _ = _ := ENNReal.ofReal_coe_nnreal
  have he := p.radius_inv_eq_limsup.trans h'.limsup_eq
  rw [← inv_inv p.radius, he, Real.exp_neg, ENNReal.ofReal_inv_of_pos (Real.exp_pos l)]

/-- The radii of the row and antidiagonal generating functions of A207645. -/
theorem generating_function_radii :
    (FormalMultilinearSeries.ofScalars ℝ (fun n => (rowSum n : ℝ))).radius =
      ENNReal.ofReal (Real.exp (-d)) ∧
    (FormalMultilinearSeries.ofScalars ℝ (fun n => (antidiagonalSum n : ℝ))).radius =
      ENNReal.ofReal (Real.exp (-((3 / 4) * d))) :=
  ⟨radius_eq (root_limit rowSum_pos rowSum_log_limit),
    radius_eq (root_limit antidiagonalSum_pos antidiagonalSum_log_limit)⟩

/-- Both right-border subsequences have root limit `exp (2 * d)`. -/
theorem border_root_limits :
    Tendsto (fun n : ℕ => (fullRow (2 * n) : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 (Real.exp (2 * d))) ∧
    Tendsto (fun n : ℕ => (fullRow (2 * n + 1) : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 (Real.exp (2 * d))) := by
  constructor
  · have h := root_limit (a := fun n => fullRow (2 * n + 0))
      (fun n => triangle_pos (2 * n + 0) ((2 * n + 0) / 2) le_rfl) (border_log_limit 0)
    simpa only [add_zero] using h
  · exact root_limit (a := fun n => fullRow (2 * n + 1))
      (fun n => triangle_pos (2 * n + 1) ((2 * n + 1) / 2) le_rfl) (border_log_limit 1)

end D5.S3.ArithSums.ShiftedFloorProductGrowth
