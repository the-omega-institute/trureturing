/- GID: D5/S3/Combinatorics/SquareTilings/StageSchedule
   generality: G
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:symbolic-square-tiling-proof)
   anchors: []
   utility: none
   digest: Develop stage schedule for the enumeration of square tilings of the binary cube. -/

import D5.S3.Combinatorics.SquareTilings.StageProcess

/-! Develop stage schedule for the enumeration of square tilings of the binary cube. -/

namespace GKW

namespace GKWSquareStage

variable {n : ℕ} {V : Type*} [DecidableEq V]

def DegreeBand (vertices : Fin n → Finset V) (q : StageParameters) (alive : Finset V) : Prop :=
  ∀ v ∈ alive, q.center - q.gap ≤ (star (currentEdges vertices alive) v).card ∧
    (star (currentEdges vertices alive) v).card ≤ q.maxDegree

def StageParameters.driftCap (q : StageParameters) : ℝ :=
  q.degreeDeviation + q.gap + q.maxDegree * (q.p * (3 * q.gap + 12 * q.codegree))

def StageParameters.nextCenter (q : StageParameters) : ℝ :=
  (q.center : ℝ) * (1 - q.p) ^ (3 * q.center)

theorem degreeBand_step (vertices : Fin n → Finset V) (q next : StageParameters)
    (alive : Finset V) (choice : Finset (Fin n)) (hChoice : choice ∈ availableStep q vertices alive)
    (hp : 0 ≤ q.p) (hp₁ : q.p ≤ 1) (hSize : ∀ e, (vertices e).card = 4)
    (hPair : ∀ v u, u ≠ v → ((star vertices v).filter fun e => u ∈ vertices e).card ≤ q.codegree)
    (hDegree : DegreeBand vertices q alive)
    (hBridge : q.driftCap + |q.nextCenter - (next.center : ℝ)| ≤ next.gap) :
    DegreeBand vertices next (updateAlive vertices alive choice) := by
  intro v hv
  have hD := availableStep_nextDegree q vertices alive choice hChoice hp hp₁ hSize
    (fun u hu => (hDegree u hu).1) (fun u hu => (hDegree u hu).2) hPair v hv
  let degree := (star (currentEdges vertices (updateAlive vertices alive choice)) v).card
  have hGap : |(degree : ℝ) - (next.center : ℝ)| ≤ next.gap := by
    have hTri := abs_sub_le (degree : ℝ) q.nextCenter (next.center : ℝ)
    exact hTri.trans ((add_le_add_left (show |(degree : ℝ) - q.nextCenter| ≤ q.driftCap from hD)
      _).trans hBridge)
  obtain ⟨hl, hu⟩ := abs_le.mp hGap
  have hLower : (next.center : ℝ) ≤ (degree : ℝ) + next.gap := by linarith only [hl]
  have hUpper : (degree : ℝ) ≤ (next.center : ℝ) + next.gap := by linarith only [hu]
  have hLowerNat : next.center ≤ degree + next.gap := by exact_mod_cast hLower
  have hUpperNat : degree ≤ next.center + next.gap := by exact_mod_cast hUpper
  exact ⟨by omega, hUpperNat⟩

theorem scheduledHistories_count [Fintype V] (vertices : Fin n → Finset V)
    (schedule : ℕ → StageParameters) (sizeOK : ℕ → ℕ → Prop)
    (localX lower : ℕ → ℝ) (stages : ℕ) (start : Finset V)
    (hSize : ∀ e, (vertices e).card = 4)
    (hPair : ∀ i < stages, ∀ v u, u ≠ v →
      ((star vertices v).filter fun e => u ∈ vertices e).card ≤ (schedule (i + 1)).codegree)
    (hp : ∀ i < stages, 0 ≤ (schedule (i + 1)).p ∧ (schedule (i + 1)).p ≤ 1)
    (hParams : ∀ i < stages, 0 ≤ localX i ∧ localX i < 1 ∧
      0 < (schedule (i + 1)).codegree ∧ 0 < (schedule (i + 1)).degreeDeviation ∧
      0 < (schedule (i + 1)).markDeviation ∧ 0 < (schedule (i + 1)).collisionDeviation)
    (hLocal : ∀ i < stages, (schedule (i + 1)).degreeTail ≤
      localX i * (1 - localX i) ^ (48 * (schedule (i + 1)).maxDegree ^ 3))
    (hLower : ∀ i < stages, 0 ≤ lower i)
    (hMass : ∀ i < stages, ∀ (alive : Finset V), DegreeBand vertices (schedule (i + 1)) alive →
      sizeOK (i + 1) alive.card →
      lower i ≤ (1 - localX i) ^ Fintype.card V -
        (schedule (i + 1)).markTail (remainingEdges vertices alive).card -
        (schedule (i + 1)).collisionTail (remainingEdges vertices alive).card)
    (hBridge : ∀ i < stages, (schedule (i + 1)).driftCap +
      |(schedule (i + 1)).nextCenter - (schedule i).center| ≤ (schedule i).gap)
    (hNextSize : ∀ i < stages, ∀ (alive : Finset V) (nextCard : ℕ),
      DegreeBand vertices (schedule (i + 1)) alive → sizeOK (i + 1) alive.card →
      |(nextCard : ℝ) - ((alive.card : ℝ) - 4 * (remainingEdges vertices alive).card * (schedule (i + 1)).p)| ≤
        4 * ((schedule (i + 1)).markDeviation +
          (schedule (i + 1)).collisionCap (remainingEdges vertices alive).card) →
      sizeOK i nextCard)
    (hStart : DegreeBand vertices (schedule stages) start ∧ sizeOK stages start.card)
    {maxWeight : ℝ}
    (hCap : ∀ history ∈ admissibleHistories (fun i => availableStep (schedule (i + 1)) vertices)
        (updateAlive vertices) stages start,
      historyWeight (fun i => stageWeight (schedule (i + 1)) vertices) (updateAlive vertices) start history ≤ maxWeight) :
    (∏ i ∈ Finset.range stages, lower i) ≤
      ((admissibleHistories (fun i => availableStep (schedule (i + 1)) vertices)
        (updateAlive vertices) stages start).card : ℝ) * maxWeight := by
  let valid := fun k (alive : Finset V) =>
    DegreeBand vertices (schedule k) alive ∧ sizeOK k alive.card
  apply admissibleHistories_count_lower _ _ _ valid lower stages hLower _ _ _ start hStart hCap
  · intro i hi alive choice _
    exact stageWeight_nonneg (schedule (i + 1)) vertices alive choice (hp i hi).1 (hp i hi).2
  · intro i hi alive choice hAlive hChoice
    have hBand : DegreeBand vertices (schedule (i + 1)) alive := hAlive.1
    exact ⟨degreeBand_step vertices (schedule (i + 1)) (schedule i) alive choice hChoice
      (hp i hi).1 (hp i hi).2 hSize (hPair i hi) hBand (hBridge i hi),
      hNextSize i hi alive _ hBand hAlive.2
        (availableStep_nextCount (schedule (i + 1)) vertices alive choice hChoice hSize)⟩
  · intro i hi alive hAlive
    obtain ⟨hx, hx₁, hcod, ha, hb, hc⟩ := hParams i hi
    exact (hMass i hi alive hAlive.1 hAlive.2).trans
      (availableStep_mass (schedule (i + 1)) vertices alive hx hx₁ (hp i hi).1 (hp i hi).2
        hcod ha hb hc hSize (fun u hu => (hAlive.1 u hu).2) (hPair i hi) (hLocal i hi))

end GKWSquareStage

end GKW
