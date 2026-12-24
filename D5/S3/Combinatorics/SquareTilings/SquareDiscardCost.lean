/- GID: D5/S3/Combinatorics/SquareTilings/SquareDiscardCost
   generality: G
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:symbolic-square-tiling-proof)
   anchors: []
   utility: none
   digest: Develop square discard cost for the enumeration of square tilings of the binary cube. -/

import D5.S3.Combinatorics.SquareTilings.SquarePackingAsymptotics

/-! Develop square discard cost for the enumeration of square tilings of the binary cube. -/

namespace GKW

open Filter Topology
open scoped BigOperators

namespace GKWSquareStage

theorem squareDiscardChoices_pos (d : ℕ) : 0 < squareDiscardChoices d := by
  unfold squareDiscardChoices
  exact Finset.card_pos.mpr ⟨∅, by simp [possibleDiscarded]⟩

theorem squareEdges_card_le {d : ℕ} :
    (Fintype.card {B : Set (GKWPoint 2 d) // gkwCube B 2} : ℝ) ≤ (2 : ℝ)^d * (d : ℝ)^2 := by
  have h := sum_star_card (squareVertices d) Finset.univ (fun _ => Finset.subset_univ _)
  simp only [squareVertices_degree, squareVertices_size, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Fintype.card_fin] at h
  rw [show Fintype.card (GKWPoint 2 d) = 2^d by simp [GKWPoint]] at h
  have he : (2 : ℝ)^d * (d.choose 2 : ℝ) =
      (Fintype.card {B : Set (GKWPoint 2 d) // gkwCube B 2} : ℝ) * 4 := by exact_mod_cast h
  have hD : (d.choose 2 : ℝ) ≤ (d : ℝ)^2 := by
    rw [Nat.cast_choose_two]
    nlinarith only [Nat.cast_nonneg (α := ℝ) d]
  have hLe := mul_le_mul_of_nonneg_left hD (show (0 : ℝ) ≤ 2^d by positivity)
  nlinarith only [he, hLe, Nat.cast_nonneg (α := ℝ) (Fintype.card {B : Set (GKWPoint 2 d) // gkwCube B 2})]

theorem squareLog_div_vertex_count_limit :
    Tendsto (fun d : ℕ => Real.log (d : ℝ) / (2 : ℝ)^d) atTop (𝓝 0) := by
  have hInv : Tendsto (fun d : ℕ => (1 : ℝ) / d) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  apply tendsto_const_nhds.squeeze' hInv
  · filter_upwards [squareLog_atTop.eventually_ge_atTop 1] with d hd
    exact div_nonneg (zero_le_one.trans hd) (by positivity)
  · filter_upwards [eventually_ge_atTop (2 : ℕ), square_eventually_pow_le_vertex_count 2 one_pos] with d hd h
    have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
    have hLogD : Real.log (d : ℝ) ≤ d := by linarith only [Real.log_le_sub_one_of_pos hdR]
    have hN : (d : ℝ)^2 ≤ (2 : ℝ)^d := by simpa using h
    calc
      _ ≤ (d : ℝ) / (2 : ℝ)^d := div_le_div_of_nonneg_right hLogD (by positivity)
      _ ≤ (d : ℝ) / (d : ℝ)^2 := div_le_div_of_nonneg_left hdR.le (by positivity) hN
      _ = _ := by field_simp

theorem squareDiscardCost_limit :
    Tendsto (fun d : ℕ => Real.log (squareDiscardChoices d : ℝ) / (2 : ℝ)^d) atTop (𝓝 0) := by
  have hInv : Tendsto (fun d : ℕ => (1 : ℝ) / d) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hUpper : Tendsto (fun d : ℕ => 3 / (d : ℝ) + 32 * (Real.log (d : ℝ) * squareRoundError d) +
      8 * (Real.log (d : ℝ) / (2 : ℝ)^d)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using ((hInv.const_mul (3 : ℝ)).add
      (squareRoundError_log_limit.const_mul (32 : ℝ))).add
      (squareLog_div_vertex_count_limit.const_mul (8 : ℝ))
  apply tendsto_const_nhds.squeeze' hUpper
  · exact Eventually.of_forall fun d => div_nonneg
      (Real.log_nonneg (by exact_mod_cast (squareDiscardChoices_pos d : 1 ≤ squareDiscardChoices d))) (by positivity)
  · filter_upwards [eventually_ge_atTop (2 : ℕ), squareLog_atTop.eventually_ge_atTop 1] with d hd hLog
    let D : ℝ := d
    let N : ℝ := (2 : ℝ)^d
    let T : ℝ := squareRounds d
    let H : ℝ := squareDiscardBound d
    let pool := squareRounds d * Fintype.card {B : Set (GKWPoint 2 d) // gkwCube B 2}
    let theta := (D^8)⁻¹
    have hD : 0 < D := Nat.cast_pos.mpr (by omega)
    have hDOne : 1 ≤ D := by dsimp [D]; exact_mod_cast (show 1 ≤ d by omega)
    have hN : 0 < N := by dsimp [N]; positivity
    have hLog' : 0 ≤ Real.log D := zero_le_one.trans hLog
    have hTheta : 0 < theta := by dsimp [theta]; positivity
    have hThetaOne : theta ≤ 1 := by
      dsimp [theta]
      exact (inv_le_one₀ (by positivity)).2 (one_le_pow₀ hDOne)
    have hLogTheta : -Real.log theta = 8 * Real.log D := by
      dsimp [theta]
      rw [Real.log_inv, Real.log_pow, neg_neg]
      norm_num
    have hLog1Theta : Real.log (1 + theta) ≤ theta := by
      linarith only [Real.log_le_sub_one_of_pos (show 0 < 1 + theta by positivity)]
    have hSparse := gkw_sparse_subset_log_le pool (squareDiscardBound d) hTheta hThetaOne
    have hRaw : Real.log (squareDiscardChoices d : ℝ) ≤
        (pool : ℝ) * Real.log (1 + theta) - (squareDiscardBound d : ℝ) * Real.log theta := by
      unfold squareDiscardChoices
      rw [possibleDiscarded_card, Nat.cast_sum]
      exact hSparse
    have hPool : (pool : ℝ) ≤ 3 * D^7 * N := by
      have hLogD : Real.log D ≤ D := by linarith only [Real.log_le_sub_one_of_pos hD]
      have hT : T ≤ 3 * D^5 := (squareRounds_le_log_pow hLog).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hLog' hLogD 5) (by norm_num))
      dsimp only [pool]
      rw [Nat.cast_mul]
      refine (mul_le_mul hT (squareEdges_card_le (d := d)) (Nat.cast_nonneg _) (by positivity)).trans_eq ?_
      ring
    have hPoolTheta := mul_le_mul_of_nonneg_right hPool hTheta.le
    have hCeilSource : 0 ≤ (squareRounds d : ℝ) * squareDropBudget d := by
      unfold squareDropBudget
      positivity
    have hCeil : H ≤ 4 * squareRoundError d * N + 1 := by
      refine (Nat.ceil_lt_add_one hCeilSource).le.trans_eq ?_
      unfold squareDropBudget squareRoundError
      dsimp [N]
      ring
    have hDrop := mul_le_mul_of_nonneg_right hCeil (show 0 ≤ 8 * Real.log D by positivity)
    have hFirst : (pool : ℝ) * Real.log (1 + theta) ≤ 3 / D * N := by
      refine (mul_le_mul_of_nonneg_left hLog1Theta (Nat.cast_nonneg _)).trans (hPoolTheta.trans_eq ?_)
      dsimp [theta]
      field_simp
    have hRaw' : Real.log (squareDiscardChoices d : ℝ) ≤ 3 / D * N +
        ((4 * squareRoundError d * N + 1) * (8 * Real.log D)) := by
      have hEq : (pool : ℝ) * Real.log (1 + theta) - H * Real.log theta =
          (pool : ℝ) * Real.log (1 + theta) + H * (8 * Real.log D) := by
        rw [sub_eq_add_neg, ← mul_neg, hLogTheta]
      change Real.log (squareDiscardChoices d : ℝ) ≤
        (pool : ℝ) * Real.log (1 + theta) - H * Real.log theta at hRaw
      rw [hEq] at hRaw
      exact hRaw.trans (add_le_add hFirst hDrop)
    refine (div_le_div_of_nonneg_right hRaw' hN.le).trans_eq ?_
    change _ = 3 / D + 32 * (Real.log D * squareRoundError d) + 8 * (Real.log D / N)
    field_simp
    <;> ring


end GKWSquareStage

end GKW
