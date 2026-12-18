/- GID: D5/S3/Combinatorics/SquareTilings/LowerStageMass
   generality: G
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:symbolic-square-tiling-proof)
   anchors: []
   utility: none
   digest: Develop lower stage mass for the enumeration of square tilings of the binary cube. -/

import D5.S3.Combinatorics.SquareTilings.LowerProbabilityBounds
import D5.S3.Combinatorics.SquareTilings.SquareHypergraph

/-! Develop lower stage mass for the enumeration of square tilings of the binary cube. -/

namespace GKW

open Filter Topology

namespace GKWSquareStage

theorem squareStage_count_tails {d i edges : ℕ} (hd : 2 ≤ d)
    (hSize : (2 : ℝ)^d / (d : ℝ)^2 ≤ (squareStage d i).markDeviation)
    (hSizeUpper : (squareStage d i).markDeviation ≤ (2 : ℝ)^d)
    (hMean : (squareStage d i).p * edges ≤ (2 : ℝ)^d)
    (hMax : ((squareStage d i).maxDegree : ℝ) ≤ (d : ℝ)^2)
    (hp : 0 ≤ (squareStage d i).p) :
    (squareStage d i).markTail edges ≤ 2 * Real.exp (-squareCountExponent d) ∧
    (squareStage d i).collisionTail edges ≤ 2 * Real.exp (-squareCountExponent d) := by
  let D : ℝ := d
  let N : ℝ := (2 : ℝ)^d
  let q := squareStage d i
  have hdR : 2 ≤ D := by dsimp [D]; exact_mod_cast hd
  have hD : 0 < D := by linarith only [hdR]
  have hN : 0 < N := by dsimp [N]; positivity
  have hDev : 0 < q.markDeviation := (by positivity : 0 < N / D^2).trans_le hSize
  have hSame : q.collisionDeviation = q.markDeviation := rfl
  have hExp : 0 ≤ squareCountExponent d := by unfold squareCountExponent; positivity
  have hPower : 110 ≤ D^12 := by
    have h := pow_le_pow_left₀ (by norm_num : 0 ≤ (2 : ℝ)) hdR 12
    norm_num at h
    linarith only [h]
  have hFour : 1 ≤ D^4 := one_le_pow₀ (by linarith only [hdR])
  have hTwo : 1 ≤ D^2 := one_le_pow₀ (by linarith only [hdR])
  have hBudget : squareCountExponent d * (110 * N * D^4) ≤ q.markDeviation ^ 2 := by
    calc
      _ = (N / D^2)^2 * (110 / D^12) := by
        change N / D^20 * (110 * N * D^4) = _
        field_simp [hD.ne']
        <;> ring
      _ ≤ (N / D^2)^2 * 1 :=
        mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).2 (by simpa only [one_mul] using hPower))
          (by positivity)
      _ ≤ _ := by
        rw [mul_one]
        exact pow_le_pow_left₀ (by positivity) hSize _
  constructor
  · apply markTail_le_exp q edges hp hDev hMean hExp
    refine (mul_le_mul_of_nonneg_left ?_ hExp).trans hBudget
    change 4 * N + 2 * q.markDeviation ≤ 110 * N * D^4
    have h := mul_le_mul_of_nonneg_left hFour (show 0 ≤ 110 * N by positivity)
    nlinarith only [h, hSizeUpper, hN.le]
  · have hInfluence : (1 + (4 * q.maxDegree : ℕ) : ℝ) ≤ 5 * D^2 := by
      push_cast
      linarith only [hTwo, hMax]
    apply collisionTail_le_exp q edges hp (hSame ▸ hDev) hMean hInfluence hExp
    rw [hSame]
    refine (mul_le_mul_of_nonneg_left ?_ hExp).trans hBudget
    change 4 * (N * (5 * D^2)^2) + 2 * q.markDeviation * (5 * D^2) ≤ 110 * N * D^4
    have hSq : D^2 ≤ D^4 := by
      calc
        D^2 = 1 * D^2 := by ring
        _ ≤ D^2 * D^2 := mul_le_mul_of_nonneg_right hTwo (sq_nonneg D)
        _ = D^4 := by ring
    have hFirst := mul_le_mul_of_nonneg_right hSizeUpper (show 0 ≤ 10 * D^2 by positivity)
    have hSecond := mul_le_mul_of_nonneg_left hSq (show 0 ≤ 10 * N by positivity)
    nlinarith only [hFirst, hSecond]

theorem squareStage_eventually_separation :
    ∀ᶠ d : ℕ in atTop, 8 ≤ Real.exp (squareCountExponent d - 2 * squareLocalError d * (2 : ℝ)^d) := by
  filter_upwards [eventually_ge_atTop (2 : ℕ),
    square_eventually_pow_le_exp_sqrt 20 (show (0 : ℝ) < 1 / 16 by norm_num),
    square_eventually_pow_le_vertex_count 20 (show (0 : ℝ) < 1 / 16 by norm_num)]
    with d hd hs hv
  let D : ℝ := d
  let N : ℝ := (2 : ℝ)^d
  let a := (d : ℝ) ^ (1 / 2 : ℝ)
  have hD : 0 < D := by dsimp [D]; exact_mod_cast (show 0 < d by omega)
  have hN : 0 < N := by dsimp [N]; positivity
  have hLocal : 2 * squareLocalError d ≤ (1 / 2 : ℝ) / D^20 := by
    rw [squareLocalError, Real.exp_neg]
    have hEq : 2 * (4 * (Real.exp a)⁻¹) = 8 / Real.exp a := by ring
    change 2 * (4 * (Real.exp a)⁻¹) ≤ _
    rw [hEq]
    apply (div_le_div_iff₀ (Real.exp_pos a) (by positivity)).2
    linarith only [hs]
  have hCost := mul_le_mul_of_nonneg_right hLocal hN.le
  have hExp : 16 ≤ squareCountExponent d := by
    change 16 ≤ N / D^20
    apply (le_div_iff₀ (by positivity)).2
    linarith only [hv]
  calc
    _ ≤ Real.exp 8 := by linarith only [Real.add_one_le_exp (8 : ℝ)]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      change 8 ≤ squareCountExponent d - 2 * squareLocalError d * N
      rw [div_mul_eq_mul_div, mul_div_assoc] at hCost
      change 2 * squareLocalError d * N ≤ (1 / 2 : ℝ) * squareCountExponent d at hCost
      linarith only [hExp, hCost]

theorem squareStage_edge_mean_le {d i : ℕ} {alive : Finset (GKWPoint 2 d)}
    (hr : squareMarkRate d ≤ 1 / 2) (hc : 0 < (squareStage d i).center)
    (hg : ((squareStage d i).gap : ℝ) ≤ squareMarkRate d * (squareStage d i).center)
    (hp : 0 ≤ (squareStage d i).p) (hBand : DegreeBand (squareVertices d) (squareStage d i) alive) :
    (squareStage d i).p * (remainingEdges (squareVertices d) alive).card ≤ (2 : ℝ)^d := by
  let q := squareStage d i
  let E := currentEdges (squareVertices d) alive
  have hEdges := (abs_le.mp (edgeCount_drift E alive q.center q.gap
    (fun e => squareVertices_size d _) (currentEdges_sub (squareVertices d) alive)
    (fun v hv => (hBand v hv).1) (fun v hv => (hBand v hv).2))).2
  have hMax : 4 * ((remainingEdges (squareVertices d) alive).card : ℝ) ≤
      (alive.card : ℝ) * q.maxDegree := by
    rw [StageParameters.maxDegree, Nat.cast_add]
    nlinarith only [hEdges]
  have h := mul_le_mul_of_nonneg_left hMax hp
  have hTot : (alive.card : ℝ) ≤ (2 : ℝ)^d := by
    have hn := Finset.card_le_univ alive
    have hF : Fintype.card (GKWPoint 2 d) = 2^d := by simp [GKWPoint]
    rw [hF] at hn
    exact_mod_cast hn
  have hBound := (squareStage_p_maxDegree hr hc hg).trans (show 2 * squareMarkRate d ≤ 1 by linarith only [hr])
  have hResult := mul_le_mul_of_nonneg_right hBound (Nat.cast_nonneg (α := ℝ) alive.card)
  nlinarith only [h, hResult, hTot, show (0 : ℝ) ≤ 2^d by positivity]

theorem squareStage_eventually_mass :
    ∀ᶠ d : ℕ in atTop, ∀ i ≤ squareRounds d, ∀ alive : Finset (GKWPoint 2 d),
      DegreeBand (squareVertices d) (squareStage d i) alive →
      squareStageMass d ≤ (1 - squareLocalError d) ^ Fintype.card (GKWPoint 2 d) -
        (squareStage d i).markTail (remainingEdges (squareVertices d) alive).card -
        (squareStage d i).collisionTail (remainingEdges (squareVertices d) alive).card := by
  filter_upwards [squareStage_eventually_degree, squareStage_eventually_local,
    squareStage_eventually_countDeviation, squareStage_eventually_separation] with d hd hx hv hSep
  obtain ⟨hd, hLog, hDeg⟩ := hd
  intro i hi alive hAlive
  obtain ⟨_, hc, hg, _, hMax⟩ := hDeg i hi
  obtain ⟨hDv, hDvUpper⟩ := hv.2 i hi
  let edges := (remainingEdges (squareVertices d) alive).card
  have hRate := squareMarkRate_le_half hLog
  have hp := (squareStage_p_bounds (by omega : 1 < d) hRate hc).1.le
  have hMean := squareStage_edge_mean_le hRate hc hg hp hAlive
  obtain ⟨hm, hn⟩ := squareStage_count_tails hd hDv hDvUpper hMean hMax hp
  have hF : Fintype.card (GKWPoint 2 d) = 2^d := by simp [GKWPoint]
  have hCast : ((Fintype.card (GKWPoint 2 d) : ℕ) : ℝ) = (2 : ℝ)^d := by exact_mod_cast hF
  have hSep' : 8 ≤ Real.exp (squareCountExponent d - 2 * squareLocalError d * Fintype.card (GKWPoint 2 d)) := by
    simpa only [hCast] using hSep
  simpa only [hCast, squareStageMass] using
    stage_mass_lower (squareStage d i) edges (Fintype.card (GKWPoint 2 d)) hx.1 hx.2.1 hm hn hSep'


end GKWSquareStage

end GKW
