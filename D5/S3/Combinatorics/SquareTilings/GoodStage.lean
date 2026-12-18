/- GID: D5/S3/Combinatorics/SquareTilings/GoodStage
   generality: G
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:symbolic-square-tiling-proof)
   anchors: []
   utility: none
   digest: Develop good stage for the enumeration of square tilings of the binary cube. -/

import D5.S3.Combinatorics.SquareTilings.StageLocalLemma
import D5.S3.Combinatorics.SquareTilings.StageRemoval

/-! Develop good stage for the enumeration of square tilings of the binary cube. -/

namespace GKW

open Set

namespace GKWSquareStage

variable {n : ℕ} {V : Type*} [DecidableEq V] [Fintype V]

private theorem setProb_diff_lower {p : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1)
    (A B : Set (Fin n → Bool)) :
    gkwBernoulliSetProb p A - gkwBernoulliSetProb p B ≤ gkwBernoulliSetProb p (A \ B) := by
  rw [gkwBernoulliSetProb_diff]
  exact sub_le_sub_left (gkwBernoulliSetProb_mono hp hp₁ Set.inter_subset_left) _

theorem goodStage_prob_lower {p x a b c : ℝ}
    (hp : 0 ≤ p) (hp₁ : p ≤ 1) (hx : 0 ≤ x) (hx₁ : x < 1)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (vertices : Fin n → Finset V) (degree codegree : ℕ) (hcodegreePos : 0 < codegree)
    (hsize : ∀ f, (vertices f).card = 4)
    (hdegree : ∀ u, (star vertices u).card ≤ degree)
    (hcodegree : ∀ v u, u ≠ v → ((star vertices v).filter fun edge => u ∈ vertices edge).card
      ≤ codegree)
    (hxD : x * ((48 * degree ^ 3 : ℕ) : ℝ) ≤ 1 / 2)
    (hSmall : 2 * Real.exp (-(a ^ 2 /
        (4 * (p * ((4 * (codegree : ℝ)) * (3 * (degree : ℝ)^2))) +
          2 * a * (4 * (codegree : ℝ))))) ≤ x / Real.exp 1) :
    (1 - x) ^ Fintype.card V -
      2 * Real.exp (-(b ^ 2 / (4 * (p * n) + 2 * b))) -
      2 * Real.exp (-(c ^ 2 /
        (4 * (p * (n * (1 + (4 * degree : ℕ))^2)) + 2 * c * (1 + (4 * degree : ℕ))))) ≤
      gkwBernoulliProb p (fun marks =>
        (∀ v, |survivingDegree (star vertices v) (blocksAt vertices v) marks -
          gkwBernoulliMean p (survivingDegree (star vertices v) (blocksAt vertices v))| < a) ∧
        |markedCount marks - n*p| < b ∧
        collisionCount (edgeNeighbors vertices) marks < n * (4 * degree : ℕ) * p^2 + c) := by
  let A : Set (Fin n → Bool) := {marks |
    ∀ v, |survivingDegree (star vertices v) (blocksAt vertices v) marks -
      gkwBernoulliMean p (survivingDegree (star vertices v) (blocksAt vertices v))| < a}
  let B : Set (Fin n → Bool) := {marks | b ≤ |markedCount marks - n*p|}
  let C : Set (Fin n → Bool) := {marks |
      n * (4 * degree : ℕ) * p^2 + c ≤ collisionCount (edgeNeighbors vertices) marks}
  have hA : (1 - x)^Fintype.card V ≤ gkwBernoulliSetProb p A :=
    goodDegrees_prob_lower hp hp₁ hx hx₁ ha vertices degree codegree hcodegreePos
      hsize hdegree hcodegree hxD hSmall
  have hB : gkwBernoulliSetProb p B ≤ _ := markedCount_concentration hp hp₁ hb
  have hC : gkwBernoulliSetProb p C ≤ _ :=
    collisionCount_concentration hp hp₁ hc (edgeNeighbors vertices)
      (edgeNeighbors_irrefl vertices) (edgeNeighbors_symm vertices) (4 * degree)
      (fun e => edgeNeighbors_card_le vertices e degree hsize hdegree)
  have hAB := setProb_diff_lower hp hp₁ A B
  have hABC := setProb_diff_lower hp hp₁ (A \ B) C
  have hSet : ((A \ B) \ C) = {marks |
      (∀ v, |survivingDegree (star vertices v) (blocksAt vertices v) marks -
        gkwBernoulliMean p (survivingDegree (star vertices v) (blocksAt vertices v))| < a) ∧
      |markedCount marks - n*p| < b ∧
      collisionCount (edgeNeighbors vertices) marks < n * (4 * degree : ℕ) * p^2 + c} := by
    ext marks
    simp [A, B, C, and_assoc]
  calc
    _ ≤ gkwBernoulliSetProb p ((A \ B) \ C) := by
      linarith only [hA, hB, hC, hAB, hABC]
    _ = _ := by rw [hSet]; rfl

end GKWSquareStage

end GKW
