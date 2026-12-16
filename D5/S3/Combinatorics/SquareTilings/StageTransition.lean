/- GID: D5/S3/Combinatorics/SquareTilings/StageTransition
   generality: G
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:symbolic-square-tiling-proof)
   anchors: []
   utility: none
   digest: Develop stage transition for the enumeration of square tilings of the binary cube. -/

import D5.S3.Combinatorics.SquareTilings.StageRestriction
import D5.S3.Combinatorics.SquareTilings.StageDegreeDrift

/-! Develop stage transition for the enumeration of square tilings of the binary cube. -/

namespace GKW

open scoped BigOperators

namespace GKWSquareStage

variable {n : ℕ} {V : Type*} [DecidableEq V]

theorem nextDegree_drift {p a : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1)
    (vertices : Fin n → Finset V) (alive : Finset V)
    (marks : Fin (remainingEdges vertices alive).card → Bool)
    (v : V) (center gap codegree : ℕ) :
    let E := currentEdges vertices alive
    let remaining := alive \ removedVertices E marks
    (∀ i, (E i).card = 4) →
    (∀ u ∈ alive, center - gap ≤ (star E u).card) →
    (∀ u, (star E u).card ≤ center + gap) →
    (∀ u w, w ≠ u → ((star E u).filter (fun i => w ∈ E i)).card ≤ codegree) →
    (|survivingDegree (star E v) (blocksAt E v) marks -
      gkwBernoulliMean p (survivingDegree (star E v) (blocksAt E v))| ≤ a) →
    v ∈ remaining →
    |((star (currentEdges vertices remaining) v).card : ℝ) -
      (center : ℝ) * (1 - p) ^ (3 * center)| ≤
      a + gap + (center + gap) * (p * (3 * gap + 12 * codegree)) := by
  intro E remaining hsize hmin hmax hcodegree herror hv
  rw [nextDegree_eq vertices alive marks v hv]
  let z := survivingDegree (star E v) (blocksAt E v) marks
  let mean := gkwBernoulliMean p (survivingDegree (star E v) (blocksAt E v))
  let d := (star E v).card
  let scale := (1 - p) ^ (3 * center)
  let drift := p * (3 * gap + 12 * codegree)
  change |z - (center : ℝ) * scale| ≤ a + gap + (center + gap) * drift
  have hAbs : |mean - (d : ℝ) * scale| ≤ d * drift :=
    survivingDegree_mean_drift E v hp hp₁ center gap codegree hsize
      (fun edge u hu => hmin u (currentEdges_sub vertices alive edge hu)) hmax hcodegree
  have hd (u : V) : ((star E u).card : ℝ) ≤ center + gap := by exact_mod_cast hmax u
  have hD : |(d : ℝ) - center| ≤ gap := by
    apply abs_le.mpr
    constructor
    · have h := hmin v (Finset.mem_sdiff.mp hv).1
      have hNat : center ≤ (star E v).card + gap := by omega
      have hReal : (center : ℝ) ≤ ((star E v).card : ℝ) + gap := by exact_mod_cast hNat
      dsimp [d]
      linarith only [hReal]
    · have h := hd v
      dsimp [d]
      linarith only [h]
  have hScale : 0 ≤ scale := pow_nonneg (sub_nonneg.mpr hp₁) _
  have hScale₁ : scale ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hp₁) (sub_le_self 1 hp)
  have hCenter : |(d : ℝ) * scale - (center : ℝ) * scale| ≤ gap := by
    rw [← sub_mul, abs_mul, abs_of_nonneg hScale]
    apply (mul_le_mul_of_nonneg_right hD hScale).trans
    simpa using mul_le_mul_of_nonneg_left hScale₁ (show (0 : ℝ) ≤ gap by positivity)
  have hDrift : 0 ≤ drift := by dsimp [drift]; positivity
  calc
    _ ≤ |z - mean| + |mean - (d : ℝ) * scale| +
          |(d : ℝ) * scale - (center : ℝ) * scale| := by
      have h₁ := abs_sub_le z mean ((d : ℝ) * scale)
      have h₂ := abs_sub_le z ((d : ℝ) * scale) ((center : ℝ) * scale)
      linarith only [h₁, h₂]
    _ ≤ a + (d : ℝ) * drift + gap := add_le_add (add_le_add herror hAbs) hCenter
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right (hd v) hDrift
      change ((d : ℝ) * drift ≤ (center + gap) * drift) at h
      linarith only [h]

theorem nextVertexCount_drift {p b collisionBound : ℝ}
    (vertices : Fin n → Finset V) (alive : Finset V)
    (marks : Fin (remainingEdges vertices alive).card → Bool)
    (hsize : ∀ f, (vertices f).card = 4)
    (hmarked : |markedCount marks - (remainingEdges vertices alive).card * p| ≤ b)
    (hcollisions : collisionCount (edgeNeighbors (currentEdges vertices alive)) marks ≤
      collisionBound) :
    let next := alive \ removedVertices (currentEdges vertices alive) marks
    |(next.card : ℝ) - ((alive.card : ℝ) - 4 * (remainingEdges vertices alive).card * p)| ≤
      4 * (b + collisionBound) := by
  let E := currentEdges vertices alive
  let removed := removedVertices E marks
  let k := markedCount marks
  let c := collisionCount (edgeNeighbors E) marks
  let expected := (remainingEdges vertices alive).card * p
  dsimp only
  rw [mul_assoc]
  change |((alive \ removed).card : ℝ) - ((alive.card : ℝ) - 4 * expected)| ≤ _
  have hSub := removedVertices_subset vertices alive marks
  rw [Finset.card_sdiff_of_subset hSub, Nat.cast_sub (Finset.card_le_card hSub)]
  have hRemoved := removedVertices_card E marks (fun i => hsize _)
  have hIso := isolatedEdges_eq_count E marks
  have hK := markedCount_eq_card marks
  have hLower : 4 * ((isolatedEdges E marks).card : ℝ) ≤ (removed.card : ℝ) := by
    exact_mod_cast hRemoved.1
  have hUpper : (removed.card : ℝ) ≤ 4 * k := by
    rw [show k = ((markedEdges marks).card : ℝ) from hK]
    exact_mod_cast hRemoved.2
  have hC : 0 ≤ c := by
    unfold c collisionCount
    apply Finset.sum_nonneg
    intro edge _
    unfold markIndicator
    split_ifs <;> norm_num
  obtain ⟨h₁, h₂⟩ := abs_le.mp hmarked
  change _ ≤ k - expected at h₁
  change k - expected ≤ _ at h₂
  change ((isolatedEdges E marks).card : ℝ) + c = k at hIso
  change c ≤ collisionBound at hcollisions
  exact abs_le.mpr ⟨by linarith only [h₁, h₂, hUpper, hC, hcollisions],
    by linarith only [h₁, h₂, hLower, hIso, hcollisions]⟩

theorem sum_star_card (vertices : Fin n → Finset V) (alive : Finset V)
    (hLive : ∀ i, vertices i ⊆ alive) :
    (∑ u ∈ alive, (star vertices u).card) = ∑ i, (vertices i).card := by
  classical
  calc
    _ = ∑ u ∈ alive, ∑ i : Fin n, if u ∈ vertices i then (1 : ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro u _
      simp [star]
    _ = ∑ i : Fin n, ∑ u ∈ alive, if u ∈ vertices i then (1 : ℕ) else 0 :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_filter]
      have hSet : alive.filter (fun u => u ∈ vertices i) = vertices i := by
        ext u
        exact Finset.mem_filter.trans ⟨fun h => h.2, fun h => ⟨hLive i h, h⟩⟩
      rw [hSet]
      simp

theorem edgeCount_drift (vertices : Fin n → Finset V) (alive : Finset V)
    (center gap : ℕ) (hsize : ∀ i, (vertices i).card = 4)
    (hLive : ∀ i, vertices i ⊆ alive)
    (hmin : ∀ u ∈ alive, center - gap ≤ (star vertices u).card)
    (hmax : ∀ u ∈ alive, (star vertices u).card ≤ center + gap) :
    |4 * (n : ℝ) - (alive.card : ℝ) * center| ≤ (alive.card : ℝ) * gap := by
  have hSumNat : ∑ u ∈ alive, (star vertices u).card = 4*n := by
    rw [sum_star_card vertices alive hLive]
    simp [hsize, Nat.mul_comm]
  have hSum : ∑ u ∈ alive, ((star vertices u).card : ℝ) = 4*n := by
    exact_mod_cast hSumNat
  have hLower : ∑ u ∈ alive, ((center : ℝ) - gap) ≤ ∑ u ∈ alive, ((star vertices u).card : ℝ) := by
    apply Finset.sum_le_sum
    intro u hu
    apply sub_le_iff_le_add.mpr
    have hNat : center ≤ (star vertices u).card + gap := by
      have h := hmin u hu
      omega
    exact_mod_cast hNat
  have hUpper : ∑ u ∈ alive, ((star vertices u).card : ℝ) ≤ ∑ u ∈ alive, ((center : ℝ) + gap) :=
    Finset.sum_le_sum fun u hu => by exact_mod_cast hmax u hu
  have hLow : (alive.card : ℝ) * (center - gap) ≤ 4*n := by simpa [hSum, mul_sub] using hLower
  have hHigh : (4 : ℝ)*n ≤ (alive.card : ℝ) * (center + gap) := by simpa [hSum, mul_add] using hUpper
  exact abs_le.mpr ⟨by nlinarith only [hLow], by nlinarith only [hHigh]⟩

end GKWSquareStage

end GKW
