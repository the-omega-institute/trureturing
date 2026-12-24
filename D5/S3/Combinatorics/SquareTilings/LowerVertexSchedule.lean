/- GID: D5/S3/Combinatorics/SquareTilings/LowerVertexSchedule
   generality: G
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:symbolic-square-tiling-proof)
   anchors: []
   utility: none
   digest: Develop lower vertex schedule for the enumeration of square tilings of the binary cube. -/

import D5.S3.Combinatorics.SquareTilings.LowerDegreeSchedule

/-! Develop lower vertex schedule for the enumeration of square tilings of the binary cube. -/

namespace GKW

namespace GKWSquareStage

theorem exp_neg_linear_error {rate : ℝ} (hRate : 0 ≤ rate) :
    |Real.exp (-rate) - (1 - rate)| ≤ rate ^ 2 := by
  have hLow : 1 - rate ≤ Real.exp (-rate) := by
    linarith only [Real.add_one_le_exp (-rate)]
  have hUpper : Real.exp (-rate) ≤ 1 / (1 + rate) := by
    rw [Real.exp_neg, one_div]
    apply inv_anti₀ (by positivity)
    linarith only [Real.add_one_le_exp rate]
  have hFrac : 1 / (1 + rate) ≤ 1 - rate + rate ^ 2 := by
    apply (div_le_iff₀ (by positivity)).2
    nlinarith only [pow_nonneg hRate 3]
  rw [abs_of_nonneg (sub_nonneg.mpr hLow)]
  linarith only [hUpper, hFrac]

theorem stage_marked_collision_caps (q : StageParameters) (edges alive : ℕ) {rate : ℝ}
    (hRate : 0 ≤ rate) (hCenter : 0 < q.center)
    (hP : q.p = rate / (q.center : ℝ))
    (hGap : (q.gap : ℝ) ≤ min 1 rate * q.center)
    (hCount : |4 * (edges : ℝ) - (alive : ℝ) * q.center| ≤ (alive : ℝ) * q.gap)
    (hCollision : q.collisionDeviation ≤ (alive : ℝ) * rate ^ 2) :
    |4 * (edges : ℝ) * q.p - (alive : ℝ) * rate| ≤ (alive : ℝ) * rate ^ 2 ∧
      q.collisionCap edges ≤ 5 * (alive : ℝ) * rate ^ 2 := by
  have hCenter' : 0 < (q.center : ℝ) := Nat.cast_pos.mpr hCenter
  have hp : 0 ≤ q.p := by rw [hP]; positivity
  have hPC : (q.center : ℝ) * q.p = rate := by rw [hP]; field_simp [hCenter'.ne']
  have hGapOne : (q.gap : ℝ) ≤ q.center := hGap.trans
    (by simpa using mul_le_mul_of_nonneg_right (min_le_left 1 rate) hCenter'.le)
  have hGapRate : (q.gap : ℝ) ≤ rate * q.center := hGap.trans
    (mul_le_mul_of_nonneg_right (min_le_right 1 rate) hCenter'.le)
  have hDelta : (q.gap : ℝ) * q.p ≤ rate ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hGapRate hp
    rw [mul_assoc, hPC] at h
    simpa [pow_two] using h
  have hMarked : |4 * (edges : ℝ) * q.p - (alive : ℝ) * rate| ≤ (alive : ℝ) * rate ^ 2 := by
    have hEq : 4 * (edges : ℝ) * q.p - (alive : ℝ) * rate =
        (4 * (edges : ℝ) - (alive : ℝ) * q.center) * q.p := by rw [← hPC]; ring
    rw [hEq, abs_mul, abs_of_nonneg hp]
    exact (mul_le_mul_of_nonneg_right hCount hp).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hDelta (Nat.cast_nonneg _))
  have hMax : (q.maxDegree : ℝ) ≤ 2 * q.center := by
    unfold StageParameters.maxDegree
    push_cast
    linarith only [hGapOne]
  have hE : 4 * (edges : ℝ) ≤ (alive : ℝ) * (q.maxDegree : ℝ) := by
    have hUpper := (abs_le.mp hCount).2
    unfold StageParameters.maxDegree
    push_cast
    nlinarith only [hUpper]
  have hBound : (q.maxDegree : ℝ) * q.p ≤ 2 * rate := by
    have h := mul_le_mul_of_nonneg_right hMax hp
    simpa only [mul_assoc, hPC] using h
  have hExpected : (edges : ℝ) * (4 * (q.maxDegree : ℝ)) * q.p ^ 2 ≤
      4 * (alive : ℝ) * rate ^ 2 := by
    calc
      _ = (4 * (edges : ℝ)) * ((q.maxDegree : ℝ) * q.p ^ 2) := by ring
      _ ≤ ((alive : ℝ) * (q.maxDegree : ℝ)) * ((q.maxDegree : ℝ) * q.p ^ 2) :=
        mul_le_mul_of_nonneg_right hE (by positivity)
      _ = (alive : ℝ) * ((q.maxDegree : ℝ) * q.p) ^ 2 := by ring
      _ ≤ (alive : ℝ) * (2 * rate) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hBound 2) (Nat.cast_nonneg _)
      _ = _ := by ring
  refine ⟨hMarked, ?_⟩
  unfold StageParameters.collisionCap
  push_cast
  linarith only [hExpected, hCollision]

theorem stage_exponential_size_error (q : StageParameters) (edges alive : ℕ) {rate nextSize : ℝ}
    (hRate : 0 ≤ rate) (hCenter : 0 < q.center)
    (hP : q.p = rate / (q.center : ℝ))
    (hGap : (q.gap : ℝ) ≤ min 1 rate * q.center)
    (hCount : |4 * (edges : ℝ) - (alive : ℝ) * q.center| ≤ (alive : ℝ) * q.gap)
    (hMark : q.markDeviation ≤ (alive : ℝ) * rate ^ 2)
    (hCollision : q.collisionDeviation ≤ (alive : ℝ) * rate ^ 2)
    (hTransition : |nextSize - ((alive : ℝ) - 4 * edges * q.p)| ≤
      4 * (q.markDeviation + q.collisionCap edges)) :
    |nextSize - (alive : ℝ) * Real.exp (-rate)| ≤ 26 * (alive : ℝ) * rate ^ 2 := by
  obtain ⟨hMarked, hColl⟩ := stage_marked_collision_caps q edges alive hRate hCenter hP hGap hCount hCollision
  let A : ℝ := alive
  have hShrink : |A * (1 - rate) - A * Real.exp (-rate)| ≤ A * rate ^ 2 := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (show 0 ≤ A from Nat.cast_nonneg _), abs_sub_comm]
    exact mul_le_mul_of_nonneg_left (exp_neg_linear_error hRate) (Nat.cast_nonneg _)
  have hDrift : |(A - 4 * edges * q.p) - A * (1 - rate)| ≤ A * rate ^ 2 := by
    have hEq : (A - 4 * edges * q.p) - A * (1 - rate) = -(4 * edges * q.p - A * rate) := by ring
    rw [hEq, abs_neg]
    exact hMarked
  have hA := abs_sub_le nextSize (A - 4 * edges * q.p) (A * (1 - rate))
  have hB := abs_sub_le nextSize (A * (1 - rate)) (A * Real.exp (-rate))
  change |nextSize - A * Real.exp (-rate)| ≤ _
  dsimp [A] at hA hB hShrink hDrift ⊢
  linarith only [hA, hB, hShrink, hDrift, hTransition, hMark, hColl]

noncomputable def vertexMassEnvelope (rate : ℝ) (i : ℕ) : ℝ :=
  (1 + 52 * rate ^ 2) ^ i - 1

theorem vertexMassEnvelope_nonneg (rate : ℝ) (i : ℕ) : 0 ≤ vertexMassEnvelope rate i := by
  unfold vertexMassEnvelope
  exact sub_nonneg.mpr (one_le_pow₀ (by nlinarith [sq_nonneg rate] : 1 ≤ 1 + 52 * rate ^ 2))

theorem vertexMassEnvelope_le_exp (rate : ℝ) (i : ℕ) :
    vertexMassEnvelope rate i ≤ Real.exp (52 * rate ^ 2 * i) - 1 := by
  have h := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + 52 * rate ^ 2)
    (Real.add_one_le_exp (52 * rate ^ 2) |>.trans_eq' (add_comm _ _)) i
  rw [← Real.exp_nat_mul] at h
  unfold vertexMassEnvelope
  rw [mul_comm (52 * rate ^ 2)]
  exact sub_le_sub_right h 1

theorem vertexMassEnvelope_step {rate alive nextSize ideal : ℝ} (i : ℕ)
    (hRate : 0 ≤ rate) (hRate₁ : rate ≤ 1 / 2) (hIdeal : 0 ≤ ideal)
    (hPrev : |alive - ideal| ≤ ideal * vertexMassEnvelope rate i)
    (hStep : |nextSize - alive * Real.exp (-rate)| ≤ 26 * alive * rate ^ 2) :
    |nextSize - ideal * Real.exp (-rate)| ≤
      (ideal * Real.exp (-rate)) * vertexMassEnvelope rate (i + 1) := by
  let q := Real.exp (-rate)
  let e := vertexMassEnvelope rate i
  have hQHalf : 1 / 2 ≤ q := by
    dsimp [q]
    linarith only [Real.add_one_le_exp (-rate), hRate₁]
  have hQ : 0 ≤ q := Real.exp_nonneg _
  have hE : 0 ≤ e := vertexMassEnvelope_nonneg rate i
  have hSize : alive ≤ ideal * (1 + e) := by
    have hBound := (abs_le.mp hPrev).2
    change alive - ideal ≤ ideal * e at hBound
    nlinarith only [hBound]
  have hChange : |alive * q - ideal * q| ≤ (ideal * q) * e := by
    rw [← sub_mul, abs_mul, abs_of_nonneg hQ]
    calc
      _ ≤ (ideal * e) * q := mul_le_mul_of_nonneg_right hPrev hQ
      _ = _ := by ring
  have hForcing : 26 * alive * rate ^ 2 ≤ (ideal * q) * (52 * rate ^ 2 * (1 + e)) := by
    calc
      _ = (26 * rate ^ 2) * alive := by ring
      _ ≤ (26 * rate ^ 2) * (ideal * (1 + e)) :=
        mul_le_mul_of_nonneg_left hSize (by positivity)
      _ = (1 / 2) * (ideal * (52 * rate ^ 2 * (1 + e))) := by ring
      _ ≤ q * (ideal * (52 * rate ^ 2 * (1 + e))) :=
        mul_le_mul_of_nonneg_right hQHalf (by positivity)
      _ = _ := by ring
  have hE' : vertexMassEnvelope rate (i + 1) = e + 52 * rate ^ 2 * (1 + e) := by
    unfold e vertexMassEnvelope
    rw [pow_succ]
    ring
  change |nextSize - ideal * q| ≤ (ideal * q) * _
  calc
    _ ≤ |nextSize - alive * q| + |alive * q - ideal * q| := abs_sub_le _ _ _
    _ ≤ (ideal * q) * (52 * rate ^ 2 * (1 + e)) + (ideal * q) * e :=
      add_le_add (hStep.trans hForcing) hChange
    _ = _ := by rw [hE']; ring

end GKWSquareStage

end GKW
