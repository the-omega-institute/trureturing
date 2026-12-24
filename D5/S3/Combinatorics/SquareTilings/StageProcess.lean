/- GID: D5/S3/Combinatorics/SquareTilings/StageProcess
   generality: G
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:symbolic-square-tiling-proof)
   anchors: []
   utility: none
   digest: Develop stage process for the enumeration of square tilings of the binary cube. -/

import D5.S3.Combinatorics.SquareTilings.GoodStage
import D5.S3.Combinatorics.SquareTilings.StageChoices
import D5.S3.Combinatorics.SquareTilings.StageTransition

/-! Develop stage process for the enumeration of square tilings of the binary cube. -/

namespace GKW

namespace GKWSquareStage

variable {n : ℕ} {V : Type*} [DecidableEq V]

structure StageParameters where
  center : ℕ
  gap : ℕ
  codegree : ℕ
  p : ℝ
  degreeDeviation : ℝ
  markDeviation : ℝ
  collisionDeviation : ℝ

def StageParameters.maxDegree (q : StageParameters) : ℕ := q.center + q.gap

def StageParameters.collisionCap (q : StageParameters) (edges : ℕ) : ℝ :=
  edges * (4 * q.maxDegree : ℕ) * q.p^2 + q.collisionDeviation

noncomputable def StageParameters.degreeTail (q : StageParameters) : ℝ :=
  2 * Real.exp (-(q.degreeDeviation ^ 2 /
    (4 * (q.p * ((4 * (q.codegree : ℝ)) * (3 * (q.maxDegree : ℝ)^2))) +
      2 * q.degreeDeviation * (4 * (q.codegree : ℝ)))))

noncomputable def StageParameters.markTail (q : StageParameters) (edges : ℕ) : ℝ :=
  2 * Real.exp (-(q.markDeviation ^ 2 / (4 * (q.p * edges) + 2 * q.markDeviation)))

noncomputable def StageParameters.collisionTail (q : StageParameters) (edges : ℕ) : ℝ :=
  2 * Real.exp (-(q.collisionDeviation ^ 2 /
    (4 * (q.p * (edges * (1 + (4 * q.maxDegree : ℕ))^2)) +
      2 * q.collisionDeviation * (1 + (4 * q.maxDegree : ℕ)))))

def GoodMarking (q : StageParameters) (vertices : Fin n → Finset V) (alive : Finset V)
    (marks : Fin (remainingEdges vertices alive).card → Bool) : Prop :=
  let E := currentEdges vertices alive
  (∀ v, |survivingDegree (star E v) (blocksAt E v) marks -
    gkwBernoulliMean q.p (survivingDegree (star E v) (blocksAt E v))| < q.degreeDeviation) ∧
  |markedCount marks - (remainingEdges vertices alive).card * q.p| < q.markDeviation ∧
  collisionCount (edgeNeighbors E) marks < q.collisionCap (remainingEdges vertices alive).card

noncomputable def availableStep (q : StageParameters) (vertices : Fin n → Finset V)
    (alive : Finset V) : Finset (Finset (Fin n)) :=
  open Classical in availableMarkSets (remainingEdges vertices alive) (GoodMarking q vertices alive)

noncomputable def stageWeight (q : StageParameters) (vertices : Fin n → Finset V)
    (alive : Finset V) (choice : Finset (Fin n)) : ℝ :=
  gkwBernoulliWeight q.p (recoverMarks (remainingEdges vertices alive) choice)

theorem availableStep_mass [Fintype V] (q : StageParameters) (vertices : Fin n → Finset V)
    (alive : Finset V) {x : ℝ} (hx : 0 ≤ x) (hx₁ : x < 1)
    (hp : 0 ≤ q.p) (hp₁ : q.p ≤ 1) (hcodeg : 0 < q.codegree)
    (ha : 0 < q.degreeDeviation) (hb : 0 < q.markDeviation) (hc : 0 < q.collisionDeviation)
    (hsize : ∀ f, (vertices f).card = 4)
    (hdegree : ∀ u ∈ alive, (star (currentEdges vertices alive) u).card ≤ q.maxDegree)
    (hpair : ∀ v u, u ≠ v → ((star vertices v).filter fun edge => u ∈ vertices edge).card ≤ q.codegree)
    (hxD : x * ((48 * q.maxDegree ^ 3 : ℕ) : ℝ) ≤ 1 / 2)
    (htail : q.degreeTail ≤ x / Real.exp 1) :
    (1 - x)^Fintype.card V - q.markTail (remainingEdges vertices alive).card -
      q.collisionTail (remainingEdges vertices alive).card ≤
        ∑ choice ∈ availableStep q vertices alive, stageWeight q vertices alive choice := by
  classical
  unfold availableStep stageWeight
  rw [availableMarkSets_weight_sum]
  apply goodStage_prob_lower hp hp₁ hx hx₁ ha hb hc (currentEdges vertices alive)
    q.maxDegree q.codegree hcodeg (fun i => hsize _) _ _ hxD htail
  · intro v
    by_cases hv : v ∈ alive
    · exact hdegree v hv
    · have hEmpty : star (currentEdges vertices alive) v = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i hi
        exact hv (currentEdges_sub vertices alive i (Finset.mem_filter.mp hi).2)
      rw [hEmpty, Finset.card_empty]
      exact Nat.zero_le _
  · intro v u hne
    exact (restrictedStar_card_pair (remainingEdges vertices alive)
      (edgeIndex (remainingEdges vertices alive)) v u).trans (hpair v u hne)

theorem availableStep_iff {q : StageParameters} {vertices : Fin n → Finset V}
    {alive : Finset V} {choice : Finset (Fin n)} :
    choice ∈ availableStep q vertices alive ↔
      ∃ marks, GoodMarking q vertices alive marks ∧
        globalMarkSet (remainingEdges vertices alive) marks = choice := by
  classical
  unfold availableStep availableMarkSets
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

theorem stageWeight_nonneg (q : StageParameters) (vertices : Fin n → Finset V)
    (alive : Finset V) (choice : Finset (Fin n)) (hp : 0 ≤ q.p) (hp₁ : q.p ≤ 1) :
    0 ≤ stageWeight q vertices alive choice := by
  unfold stageWeight gkwBernoulliWeight
  apply Finset.prod_nonneg
  intro i _
  split_ifs
  · exact hp
  · exact sub_nonneg.mpr hp₁

theorem availableStep_nextDegree (q : StageParameters) (vertices : Fin n → Finset V)
    (alive : Finset V) (choice : Finset (Fin n)) (hChoice : choice ∈ availableStep q vertices alive)
    (hp : 0 ≤ q.p) (hp₁ : q.p ≤ 1) (hsize : ∀ e, (vertices e).card = 4)
    (hmin : ∀ u ∈ alive, q.center - q.gap ≤ (star (currentEdges vertices alive) u).card)
    (hmax : ∀ u ∈ alive, (star (currentEdges vertices alive) u).card ≤ q.maxDegree)
    (hpair : ∀ v u, u ≠ v → ((star vertices v).filter fun edge => u ∈ vertices edge).card ≤ q.codegree)
    (v : V) (hv : v ∈ updateAlive vertices alive choice) :
    |((star (currentEdges vertices (updateAlive vertices alive choice)) v).card : ℝ) -
      (q.center : ℝ) * (1 - q.p) ^ (3 * q.center)| ≤
      q.degreeDeviation + q.gap + q.maxDegree * (q.p * (3 * q.gap + 12 * q.codegree)) := by
  obtain ⟨marks, hGood, rfl⟩ := availableStep_iff.mp hChoice
  rw [updateAlive_globalMarkSet] at hv ⊢
  unfold StageParameters.maxDegree
  push_cast
  apply nextDegree_drift hp hp₁ vertices alive marks v q.center q.gap q.codegree
    (fun i => hsize _) hmin _ _ (hGood.1 v).le hv
  · intro u
    by_cases hu : u ∈ alive
    · exact hmax u hu
    · have hEmpty : star (currentEdges vertices alive) u = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i hi
        exact hu (currentEdges_sub vertices alive i (Finset.mem_filter.mp hi).2)
      simp [hEmpty]
  · intro u w hne
    exact (restrictedStar_card_pair (remainingEdges vertices alive)
      (edgeIndex (remainingEdges vertices alive)) u w).trans (hpair u w hne)

theorem availableStep_nextCount (q : StageParameters) (vertices : Fin n → Finset V)
    (alive : Finset V) (choice : Finset (Fin n)) (hChoice : choice ∈ availableStep q vertices alive)
    (hsize : ∀ e, (vertices e).card = 4) :
    |((updateAlive vertices alive choice).card : ℝ) -
      ((alive.card : ℝ) - 4 * (remainingEdges vertices alive).card * q.p)| ≤
      4 * (q.markDeviation + q.collisionCap (remainingEdges vertices alive).card) := by
  obtain ⟨marks, hGood, rfl⟩ := availableStep_iff.mp hChoice
  rw [updateAlive_globalMarkSet]
  exact nextVertexCount_drift vertices alive marks hsize hGood.2.1.le hGood.2.2.le

end GKWSquareStage

end GKW
