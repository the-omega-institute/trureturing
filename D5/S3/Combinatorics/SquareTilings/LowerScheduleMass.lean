/- GID: D5/S3/Combinatorics/SquareTilings/LowerScheduleMass
   generality: G
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:symbolic-square-tiling-proof)
   anchors: []
   utility: none
   digest: Develop lower schedule mass for the enumeration of square tilings of the binary cube. -/

import D5.S3.Combinatorics.SquareTilings.LowerParameters

/-! Develop lower schedule mass for the enumeration of square tilings of the binary cube. -/

namespace GKW

namespace GKWSquareStage

noncomputable def squareSizeBand (d i size : ℕ) : Prop :=
  |(size : ℝ) - squareVertexRef d i| ≤
    squareVertexRef d i * vertexMassEnvelope (squareMarkRate d) i

theorem squareSizeBand_zero (d : ℕ) : squareSizeBand d 0 (2^d) := by
  simp [squareSizeBand, squareVertexRef, vertexMassEnvelope]

theorem squareSizeBand_half_ref {d i size : ℕ} (hSize : squareSizeBand d i size)
    (hEnvelope : vertexMassEnvelope (squareMarkRate d) i ≤ 1/2) :
    squareVertexRef d i / 2 ≤ (size : ℝ) := by
  have hRef : 0 ≤ squareVertexRef d i := by unfold squareVertexRef; positivity
  have hError := (abs_le.mp hSize).1
  have h := mul_le_mul_of_nonneg_left hEnvelope hRef
  linarith only [hError, h]

theorem squareSizeBand_step {n : ℕ} {V : Type*} [DecidableEq V]
    (vertices : Fin n → Finset V) (d i : ℕ) (alive : Finset V) (nextCard : ℕ)
    (hSize : ∀ e, (vertices e).card = 4)
    (hRate : squareMarkRate d ≤ 1 / 2)
    (hCenter : 0 < (squareStage d i).center)
    (hGap : ((squareStage d i).gap : ℝ) ≤ squareMarkRate d * (squareStage d i).center)
    (hEnvelope : vertexMassEnvelope (squareMarkRate d) i ≤ 1/2)
    (hDegree : DegreeBand vertices (squareStage d i) alive)
    (hBand : squareSizeBand d i alive.card)
    (hTransition : |(nextCard : ℝ) - ((alive.card : ℝ) -
        4 * (remainingEdges vertices alive).card * (squareStage d i).p)| ≤
      4 * ((squareStage d i).markDeviation +
        (squareStage d i).collisionCap (remainingEdges vertices alive).card)) :
    squareSizeBand d (i+1) nextCard := by
  let q := squareStage d i
  let rate := squareMarkRate d
  let ideal := squareVertexRef d i
  have hRate₀ : 0 ≤ rate := by dsimp [rate, squareMarkRate]; positivity
  have hIdeal : 0 ≤ ideal := by dsimp [ideal, squareVertexRef]; positivity
  have hCap : q.markDeviation ≤ (alive.card : ℝ) * rate^2 := by
    change rate^2 * ideal / 2 ≤ (alive.card : ℝ) * rate^2
    have h := mul_le_mul_of_nonneg_right (squareSizeBand_half_ref hBand hEnvelope)
      (sq_nonneg rate)
    change ideal / 2 * rate^2 ≤ (alive.card : ℝ) * rate^2 at h
    convert h using 1 <;> ring
  have hCount := edgeCount_drift (currentEdges vertices alive) alive q.center q.gap
    (fun _ => hSize _) (currentEdges_sub vertices alive)
    (fun u hu => (hDegree u hu).1) (fun u hu => (hDegree u hu).2)
  have hRate₁ : rate ≤ 1 := hRate.trans (by norm_num)
  have hGap' : (q.gap : ℝ) ≤ min 1 rate * q.center := by
    rwa [min_eq_right hRate₁]
  have hStep := stage_exponential_size_error q (remainingEdges vertices alive).card alive.card
    hRate₀ hCenter rfl hGap' hCount hCap hCap hTransition
  unfold squareSizeBand
  rw [squareVertexRef_succ]
  exact vertexMassEnvelope_step i hRate₀ hRate hIdeal hBand hStep


end GKWSquareStage

end GKW
