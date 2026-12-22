/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/Orbit5Full
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Orbits/MostafaOrbitUse
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/Orbit5Full.claim; result=D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/Orbit5Full.result; claim=D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/Orbit5Full.claim
   digest: Refute the existence of a five-core residual candidate violating the strict score inequality. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Orbits.ExplicitOrbit5
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFive.Orbit5At0N2
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFive.Orbit5At2N8
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFive.Orbit5At10N16
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFive.Orbit5At26N16
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFive.Orbit5At42N16
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFive.Orbit5At58N16
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFive.Orbit5At74N16
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFive.Orbit5At90N16
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFive.Orbit5At106N16
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFive.Orbit5At122N16
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFive.Orbit5At138N12

open MostafaLeaf MostafaSubdivision

namespace Orbit5Full

set_option maxRecDepth 40000
set_option maxHeartbeats 0

/-- A residual five-core candidate violates the strict score inequality. -/
def claim : Prop :=
  ∃ c : Code 5 6, Candidate c ∧ c ∈ residualCoreCover 5 ∧
    ¬ (4 * codeD c < (Fintype.card c.Vertex - 6) * codeC c)

private theorem fiveCoreScores :
    MostafaFinal.ScoresOn 5 explicitOrbitKeys5 :=
    Eq.mpr (congrArg (MostafaFinal.ScoresOn 5) (show
  explicitOrbitKeys5 =
  Orbit5At0N2.keys ++
  Orbit5At2N8.keys ++
  Orbit5At10N16.keys ++
  Orbit5At26N16.keys ++
  Orbit5At42N16.keys ++
  Orbit5At58N16.keys ++
  Orbit5At74N16.keys ++
  Orbit5At90N16.keys ++
  Orbit5At106N16.keys ++
  Orbit5At122N16.keys ++
  Orbit5At138N12.keys
        from rfl)) (
      MostafaFinal.scoresOn_append.mpr ⟨
      MostafaFinal.scoresOn_append.mpr ⟨
      MostafaFinal.scoresOn_append.mpr ⟨
      MostafaFinal.scoresOn_append.mpr ⟨
      MostafaFinal.scoresOn_append.mpr ⟨
      MostafaFinal.scoresOn_append.mpr ⟨
      MostafaFinal.scoresOn_append.mpr ⟨
      MostafaFinal.scoresOn_append.mpr ⟨
      MostafaFinal.scoresOn_append.mpr ⟨
      MostafaFinal.scoresOn_append.mpr ⟨
      mostafaReplayOrbit5At0N2,
      mostafaReplayOrbit5At2N8⟩,
      mostafaReplayOrbit5At10N16⟩,
      mostafaReplayOrbit5At26N16⟩,
      mostafaReplayOrbit5At42N16⟩,
      mostafaReplayOrbit5At58N16⟩,
      mostafaReplayOrbit5At74N16⟩,
      mostafaReplayOrbit5At90N16⟩,
      mostafaReplayOrbit5At106N16⟩,
      mostafaReplayOrbit5At122N16⟩,
      mostafaReplayOrbit5At138N12⟩)

/-- Refute the obstruction by replaying all 150 ordered rows and transporting their scores. -/
theorem result : ¬ claim := by
  rintro ⟨c, hc, hm, hbad⟩
  obtain ⟨r, hr, hrc, ⟨e⟩⟩ := candidate_has_orbitCover hc hm
  have hkeys : orbitKeys 5 = explicitOrbitKeys5 := by decide +kernel
  rw [orbitCover, hkeys] at hr
  exact hbad (strict_of_iso hrc e (fiveCoreScores r hr hrc.1))

end Orbit5Full
