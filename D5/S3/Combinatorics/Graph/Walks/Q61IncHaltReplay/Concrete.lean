/- GID: D5/S3/Combinatorics/Graph/Walks/Q61IncHaltReplay/Concrete
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Walks/Q61IncHaltReplay/Concrete
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Combinatorics/Graph/Walks/Q61IncHaltExactValue.exact_horizons; premises=D5/S3/Combinatorics/Graph/Walks/Q61IncHaltReplay/Concrete.finiteUpperCheck
   digest: Discharge the finite upper check for the literal increment-halt compiler. -/
import D5.S3.Combinatorics.Graph.Walks.Q61IncHaltReplay.Layer00
import D5.S3.Combinatorics.Graph.Walks.Q61IncHaltReplay.Layer01
import D5.S3.Combinatorics.Graph.Walks.Q61IncHaltReplay.Layer02
import D5.S3.Combinatorics.Graph.Walks.Q61IncHaltReplay.Layer03
import D5.S3.Combinatorics.Graph.Walks.Q61IncHaltReplay.Layer04
import D5.S3.Combinatorics.Graph.Walks.Q61IncHaltReplay.Layer05
import D5.S3.Combinatorics.Graph.Walks.Q61IncHaltReplay.Layer06
import D5.S3.Combinatorics.Graph.Walks.Q61IncHaltReplay.Layer07
import D5.S3.Combinatorics.Graph.Walks.Q61IncHaltReplay.Layer08
import D5.S3.Combinatorics.Graph.Walks.Q61IncHaltReplay.Layer09
import D5.S3.Combinatorics.Graph.Walks.Q61IncHaltReplay.Layer10
import D5.S3.Combinatorics.Graph.Walks.Q61IncHaltReplay.Layer11
import D5.S3.Combinatorics.Graph.Walks.Q61IncHaltReplay.Layer12
import D5.S3.Combinatorics.Graph.Walks.Q61IncHaltReplay.Layer13
import D5.S3.Combinatorics.Graph.Walks.Q61IncHaltReplay.Layer14
import D5.S3.Combinatorics.Graph.Walks.Q61IncHaltReplay.Layer15
import D5.S3.Combinatorics.Graph.Walks.Q61IncHaltReplay.Layer16
import D5.S3.Combinatorics.Graph.Walks.Q61IncHaltReplay.Layer17

/-! Assemble all eighteen checked frontier layers. -/

namespace Q61IncHaltLossCertificate

theorem concreteChecked : Checked concreteFrontier concreteHints := by
  refine ⟨rfl, ?_⟩
  intro n hn
  interval_cases n
  · exact concreteLayer0
  · exact concreteLayer1
  · exact concreteLayer2
  · exact concreteLayer3
  · exact concreteLayer4
  · exact concreteLayer5
  · exact concreteLayer6
  · exact concreteLayer7
  · exact concreteLayer8
  · exact concreteLayer9
  · exact concreteLayer10
  · exact concreteLayer11
  · exact concreteLayer12
  · exact concreteLayer13
  · exact concreteLayer14
  · exact concreteLayer15
  · exact concreteLayer16
  · exact concreteLayer17

theorem finiteUpperCheck : FiniteUpperCheck :=
  ⟨concreteFrontier, concreteHints, concreteChecked⟩

#print axioms concreteChecked
#print axioms finiteUpperCheck

end Q61IncHaltLossCertificate
