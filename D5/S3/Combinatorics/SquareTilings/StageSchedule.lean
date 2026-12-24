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

end GKWSquareStage

end GKW
