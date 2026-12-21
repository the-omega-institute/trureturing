/- GID: D5/S0/Computability/BinaryMachine/PositiveExactOne/PositiveExactOneHardness
   generality: G
   mirror-B: none(waiver:covered-by-foucaud-rational-threshold-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Positive Exact One Hardness for the binary uni-domination reduction. -/

import D5.S0.Computability.BinaryMachine.PositiveExactOne.PositiveExactOneMachine
import D5.S0.Computability.BinaryMachine.NPCompleteness

set_option autoImplicit false

namespace Foucaud45946.PositiveExactOne

/-- Hardness transfer in the same finite single-tape model. -/
theorem positiveExactOne_np_hard : Complexity.NPHard language :=
  Complexity.NPHard.of_reduction Complexity.threeSAT_np_hard threeSAT_polyRed_positiveExactOne

end Foucaud45946.PositiveExactOne
