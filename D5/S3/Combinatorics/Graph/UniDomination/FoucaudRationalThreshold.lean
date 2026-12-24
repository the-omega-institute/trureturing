/- GID: D5/S3/Combinatorics/Graph/UniDomination/FoucaudRationalThreshold
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/UniDomination/FoucaudRationalThreshold
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Finite]
   utility: none
   digest: Weak uni-domination thresholds on explicitly encoded simple graphs. -/

import D5.S0.Computability.BinaryMachine.PositiveExactOne.PositiveExactOneHardness
import D5.S3.Combinatorics.Graph.UniDomination.PositiveRX3C.PositiveRX3CMachine
import D5.S3.Combinatorics.Graph.UniDomination.Machine.PaddingReduction
import D5.S3.Combinatorics.Graph.UniDomination.Machine.MachineVerifier

/-! A fixed rational threshold strictly between one and four gives an NP-complete
language of explicit adjacency words under the weak comparison. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.UniDomination.FoucaudRationalThreshold

open _root_.GraphDomination45946

private theorem thresholdFour_npHard :
    Complexity.NPHard (thresholdLanguage 4 1) :=
  Complexity.NPHard.of_reduction Foucaud45946.PositiveExactOne.positiveExactOne_np_hard
    Foucaud45946.PositiveMachine.positiveToPacking_polyRed

/-- Each fixed rational in `(1, 4)` gives an NP-complete weak threshold language. -/
theorem registered_45946 (a d : ℕ) (hd : 0 < d)
    (h₁ : 1 < (a : ℚ) / d) (h₄ : (a : ℚ) / d < 4) :
    Complexity.NPComplete (thresholdLanguage a d) :=
  Complexity.NPComplete.of_reduction thresholdFour_npHard
    (padWord_polyRed45946 a d hd h₁ h₄) (MachineVerifier.thresholdLanguage_inNP a d)

end D5.S3.Combinatorics.Graph.UniDomination.FoucaudRationalThreshold
