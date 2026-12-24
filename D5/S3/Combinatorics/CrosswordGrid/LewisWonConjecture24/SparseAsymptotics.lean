/- GID: D5/S3/Combinatorics/CrosswordGrid/LewisWonConjecture24/SparseAsymptotics
   generality: I
   mirror-B: none(waiver:covered-by-lewis-won-conjecture-2-4-blueprint)
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Derive ratio limits and the square-root boundary from the finite bounds. -/

import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.Definitions
import D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.Endpoint

open D5.S3.Combinatorics.CrosswordRookCounts
open Filter Asymptotics
open scoped Nat Topology

set_option autoImplicit false

noncomputable section

open private rookCount_of_blackCount_zero rookCount_sparse_lt_baseline from
  D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.GlobalUpper

open private rookCount_centered_zero from
  D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.DiagonalLower

open private centeredScale_pos log_centered_rookCount_div_scale_lower from
  D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.CenteredLogLower

open private mem_boards centered_mem_boards rookCount_le_M centered_rookCount_pos M_zero log_M_div_scale_bounds from
  D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.Endpoint

namespace D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24

private theorem cubicScale_eq (n k : ℕ) :
    cubicScale n k = quadraticScale n k * ((k : ℝ) / n) := by
  simp only [quadraticScale, cubicScale, div_mul_div_comm]
  ring

@[simp] private theorem maxRatio_zero (n : ℕ) : maxRatio n 0 = 1 := by
  simp [maxRatio, M_zero, centeredScale, (Nat.factorial_pos n).ne']

@[simp] private theorem centeredRatio_zero (n : ℕ) : centeredRatio n 0 = 1 := by
  simp [centeredRatio, rookCount_centered_zero, centeredScale, (Nat.factorial_pos n).ne']

variable {n k : ℕ}

private theorem centeredRatio_pos (hs : 4096 * k ≤ n) : 0 < centeredRatio n k := by
  obtain rfl | hk := Nat.eq_zero_or_pos k
  · simp
  · exact div_pos (by exact_mod_cast centered_rookCount_pos (n := n) (k := k) (by omega))
      (centeredScale_pos (by omega))

private theorem centeredRatio_le_maxRatio (hs : 4096 * k ≤ n) : centeredRatio n k ≤ maxRatio n k := by
  obtain rfl | hk := Nat.eq_zero_or_pos k
  · simp
  · apply div_le_div_of_nonneg_right _ (centeredScale_pos (n := n) (k := k) (by omega)).le
    exact_mod_cast rookCount_le_M (mem_boards.mp (centered_mem_boards (by omega)))

/-- Both the centered witness and the maximum are squeezed, including at k = 0. -/
private theorem sparse_log_ratio_sandwich (hs : 4096 * k ≤ n) :
    -4 * quadraticScale n k - 159 * cubicScale n k ≤ Real.log (centeredRatio n k) ∧
      Real.log (centeredRatio n k) ≤ Real.log (maxRatio n k) ∧
      Real.log (maxRatio n k) ≤ -4 * quadraticScale n k + 904 * cubicScale n k := by
  obtain rfl | hk := Nat.eq_zero_or_pos k
  · simp [quadraticScale, cubicScale]
  · refine ⟨?_, Real.log_le_log (centeredRatio_pos hs) (centeredRatio_le_maxRatio hs), ?_⟩
    · simpa only [centeredRatio, quadraticScale, cubicScale, mul_div_assoc] using
        log_centered_rookCount_div_scale_lower (n := n) hk (by omega)
    · simpa only [maxRatio, quadraticScale, cubicScale, mul_div_assoc] using
        (log_M_div_scale_bounds hk hs).2

private theorem log_maxRatio_le_neg_three (hs : 4096 * k ≤ n) :
    Real.log (maxRatio n k) ≤ -3 * quadraticScale n k := by
  have hq : 0 ≤ quadraticScale n k := by unfold quadraticScale; positivity
  have hs' : 4096 * (k : ℝ) ≤ n := by exact_mod_cast hs
  have hsmall : (k : ℝ) / n ≤ 1 / 4096 := by
    obtain rfl | hn := Nat.eq_zero_or_pos n
    · simp
    · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      apply (div_le_iff₀ hn').2
      linarith
  have hc : cubicScale n k ≤ quadraticScale n k * (1 / 4096) := by
    rw [cubicScale_eq]
    exact mul_le_mul_of_nonneg_left hsmall hq
  have hu := (sparse_log_ratio_sandwich hs).2.2
  linarith

variable {K : ℕ → ℕ}

private theorem eventually_sparse_window (hK : (fun n => (K n : ℝ)) =o[atTop] (fun n => (n : ℝ))) :
    ∀ᶠ n in atTop, 4096 * K n ≤ n := by
  have hsmall := (tendsto_order.mp hK.tendsto_div_nhds_zero).2
    (1 / 4096 : ℝ) (by norm_num)
  filter_upwards [hsmall, eventually_ge_atTop (1 : ℕ)] with n hn hn1
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hh : (K n : ℝ) / n < 1 / 4096 := hn
  have hcast : (4096 : ℝ) * K n ≤ n := by
    have := (div_lt_iff₀ hn').1 hh
    linarith
  exact_mod_cast hcast

/-- Eventual bound for every board along any sparse sequence. -/
private theorem eventually_rookCount_le_scale_of_sparse
    (hK : (fun n => (K n : ℝ)) =o[atTop] (fun n => (n : ℝ))) :
    ∀ᶠ n in atTop, ∀ W : Finset (Cell n), blackCount W = K n →
      (rookCount W : ℝ) ≤ centeredScale n (K n) := by
  filter_upwards [eventually_sparse_window hK] with n hs W hW
  by_cases hk : K n = 0
  · rw [hk] at hW
    simp [hk, centeredScale, rookCount_of_blackCount_zero W hW]
  · exact (rookCount_sparse_lt_baseline W (K n) hW (Nat.pos_of_ne_zero hk) hs).le

/-- If k²/n has a finite limit along a sparse sequence, both ratios have the same limit. -/
private theorem tendsto_ratios_of_quadraticScale
    (hK : (fun n => (K n : ℝ)) =o[atTop] (fun n => (n : ℝ))) {q : ℝ}
    (hq : Tendsto (fun n => quadraticScale n (K n)) atTop (𝓝 q)) :
    Tendsto (fun n => maxRatio n (K n)) atTop (𝓝 (Real.exp (-4 * q))) ∧
      Tendsto (fun n => centeredRatio n (K n)) atTop (𝓝 (Real.exp (-4 * q))) := by
  have hc : Tendsto (fun n => cubicScale n (K n)) atTop (𝓝 0) := by
    simpa only [cubicScale_eq, mul_zero] using hq.mul hK.tendsto_div_nhds_zero
  have hlo : Tendsto (fun n => -4 * quadraticScale n (K n) - 159 * cubicScale n (K n))
      atTop (𝓝 (-4 * q)) := by
    simpa using (hq.const_mul (-4)).sub (hc.const_mul 159)
  have hhi : Tendsto (fun n => -4 * quadraticScale n (K n) + 904 * cubicScale n (K n))
      atTop (𝓝 (-4 * q)) := by
    simpa using (hq.const_mul (-4)).add (hc.const_mul 904)
  have hwindow := eventually_sparse_window hK
  have hbounds := hwindow.mono fun _ hn => sparse_log_ratio_sandwich hn
  have hexp {f : ℕ → ℝ} (hf : ∀ᶠ n in atTop, 0 < f n)
      (hlog : Tendsto (fun n => Real.log (f n)) atTop (𝓝 (-4 * q))) :
      Tendsto f atTop (𝓝 (Real.exp (-4 * q))) :=
    hlog.rexp.congr' (hf.mono fun _ hn => Real.exp_log hn)
  constructor
  · apply hexp (hwindow.mono fun _ hn => (centeredRatio_pos hn).trans_le (centeredRatio_le_maxRatio hn))
    exact hlo.squeeze' hhi (hbounds.mono fun _ h => h.1.trans h.2.1)
      (hbounds.mono fun _ h => h.2.2)
  · apply hexp (hwindow.mono fun _ hn => centeredRatio_pos hn)
    exact hlo.squeeze' hhi (hbounds.mono fun _ h => h.1)
      (hbounds.mono fun _ h => h.2.1.trans h.2.2)

private theorem div_sqrt_sq (n k : ℕ) :
    ((k : ℝ) / Real.sqrt n)^2 = quadraticScale n k := by
  rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n), quadraticScale]

private theorem isLittleO_sqrt_iff_quadraticScale_tendsto_zero :
    ((fun n => (K n : ℝ)) =o[atTop] (fun n => Real.sqrt (n : ℝ))) ↔
      Tendsto (fun n => quadraticScale n (K n)) atTop (𝓝 0) := by
  constructor
  · intro h
    simpa only [div_sqrt_sq, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      h.tendsto_div_nhds_zero.pow 2
  · intro h
    apply isLittleO_of_tendsto'
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn hnzero
      have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      exact ((Real.sqrt_pos.2 hn').ne' hnzero).elim
    · rw [← Real.sqrt_zero]
      exact h.sqrt.congr (fun n => by
        rw [← div_sqrt_sq, Real.sqrt_sq (by positivity)])

/-- Within sparse sequences, asymptotic equality occurs exactly below the square-root scale. -/
private theorem tendsto_maxRatio_one_iff
    (hK : (fun n => (K n : ℝ)) =o[atTop] (fun n => (n : ℝ))) :
    Tendsto (fun n => maxRatio n (K n)) atTop (𝓝 1) ↔
      ((fun n => (K n : ℝ)) =o[atTop] (fun n => Real.sqrt (n : ℝ))) := by
  rw [isLittleO_sqrt_iff_quadraticScale_tendsto_zero]
  constructor
  · intro h
    have hlog : Tendsto (fun n => Real.log (maxRatio n (K n))) atTop (𝓝 0) := by
      simpa only [Real.log_one] using h.log one_ne_zero
    have hupper : Tendsto (fun n => Real.log (maxRatio n (K n)) / (-3)) atTop (𝓝 0) := by
      simpa only [zero_div] using hlog.div_const (-3)
    apply tendsto_const_nhds.squeeze' hupper
    · exact Eventually.of_forall fun n => by unfold quadraticScale; positivity
    · exact (eventually_sparse_window hK).mono fun _ hs =>
        (le_div_iff_of_neg (by norm_num : (-3 : ℝ) < 0)).2
          (by simpa only [mul_comm] using log_maxRatio_le_neg_three hs)
  · intro h
    simpa using (tendsto_ratios_of_quadraticScale hK h).1

private theorem tendsto_centeredRatio_one_of_littleO_sqrt
    (hK : (fun n => (K n : ℝ)) =o[atTop] (fun n => (n : ℝ)))
    (h : (fun n => (K n : ℝ)) =o[atTop] (fun n => Real.sqrt (n : ℝ))) :
    Tendsto (fun n => centeredRatio n (K n)) atTop (𝓝 1) := by
  simpa using (tendsto_ratios_of_quadraticScale hK
    (isLittleO_sqrt_iff_quadraticScale_tendsto_zero.mp h)).2

private theorem tendsto_div_sqrt_natSqrt :
    Tendsto (fun n : ℕ => (Nat.sqrt n : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 1) := by
  simpa only [Function.comp_def, Real.nat_floor_real_sqrt_eq_nat_sqrt] using
    (tendsto_nat_floor_div_atTop (R := ℝ)).comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

private theorem natSqrt_sparse :
    (fun n : ℕ => (Nat.sqrt n : ℝ)) =o[atTop] (fun n => (n : ℝ)) := by
  apply isLittleO_of_tendsto'
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn hnzero
    have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    exact (hn'.ne' hnzero).elim
  have hinv := tendsto_inv_atTop_zero.comp
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have h := tendsto_div_sqrt_natSqrt.mul hinv
  rw [mul_zero] at h
  exact h.congr (fun n => by
    simp only [Function.comp_apply, ← div_eq_mul_inv, div_div,
      Real.mul_self_sqrt (Nat.cast_nonneg n)])

private theorem tendsto_ratios_natSqrt :
    Tendsto (fun n => maxRatio n (Nat.sqrt n)) atTop (𝓝 (Real.exp (-4))) ∧
      Tendsto (fun n => centeredRatio n (Nat.sqrt n)) atTop (𝓝 (Real.exp (-4))) := by
  have ht : Tendsto (fun n => quadraticScale n (Nat.sqrt n)) atTop (𝓝 1) := by
    simpa only [div_sqrt_sq, one_pow] using tendsto_div_sqrt_natSqrt.pow 2
  simpa only [mul_one] using tendsto_ratios_of_quadraticScale natSqrt_sparse ht

/-- The centered boards with `k = ⌊√(⌊√n⌋)⌋` attain the baseline asymptotically. -/
private theorem centered_quarterPower_witness :
    let K : ℕ → ℕ := fun n => n.sqrt.sqrt
    Tendsto K atTop atTop ∧
      (fun n => (K n : ℝ)) =o[atTop] (fun n => (n : ℝ)) ∧
      (fun n => (K n : ℝ)) =o[atTop] (fun n => Real.sqrt (n : ℝ)) ∧
      (∀ n, blackCount (centeredDiagonal n (K n)) = K n) ∧
      Tendsto (fun n => centeredRatio n (K n)) atTop (𝓝 1) := by
  dsimp only
  have hsqrt : Tendsto Nat.sqrt atTop atTop := by
    refine tendsto_atTop.mpr fun b => (eventually_ge_atTop (b * b)).mono fun _ hn => ?_
    exact Nat.le_sqrt.mpr hn
  have hsmall := natSqrt_sparse.tendsto_div_nhds_zero
  have hK : (fun n : ℕ => (n.sqrt.sqrt : ℝ)) =o[atTop] (fun n => (n : ℝ)) := by
    apply isLittleO_of_tendsto'
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn hnzero
      have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      exact (hn'.ne' hnzero).elim
    · exact tendsto_const_nhds.squeeze hsmall (fun _ => by positivity) (fun n =>
        div_le_div_of_nonneg_right
          (Nat.cast_le.mpr (Nat.sqrt_le_self n.sqrt)) (Nat.cast_nonneg n))
  have hq : Tendsto (fun n : ℕ => quadraticScale n n.sqrt.sqrt) atTop (𝓝 0) := by
    apply tendsto_const_nhds.squeeze hsmall
    · intro n
      unfold quadraticScale
      positivity
    · intro n
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
      exact_mod_cast Nat.sqrt_le' n.sqrt
  refine ⟨hsqrt.comp hsqrt, hK, isLittleO_sqrt_iff_quadraticScale_tendsto_zero.mpr hq, fun n => mem_boards.mp
    (centered_mem_boards ((Nat.sqrt_le_self n.sqrt).trans (Nat.sqrt_le_self n))), ?_⟩
  simpa using (tendsto_ratios_of_quadraticScale hK hq).2

end D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24
