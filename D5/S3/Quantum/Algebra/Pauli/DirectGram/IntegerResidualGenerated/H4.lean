/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/IntegerResidualGenerated/H4
   generality: I
   mirror-B: none(waiver:Internal IntegerResidualGenerated/H4 definitions or conditional support imported on the Consumer proof path; no independent exposition claim.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: none
   digest: Uncertified literal input or its data assembly only; this module supplies no proof of a finite certificate by itself. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.DirectResidualInt

namespace PauliDirectGramDraft.IntegerResidualGenerated

def H4 : IntegerResidualBlock where
  dimension := 3
  gramDenominator := 467775000000000
  factorDenominator := 10000000
  commonDenominator := 1871100000000000000
  gramMultiplier := 4000
  factorSquareMultiplier := 18711
  gramNumerators := #[
    4463897586581132, (-2177576395101195), (-2177576395101195), (-2177576395101195), 4463897586581132,
    (-2177576395101195), (-2177576395101195), (-2177576395101195), 4463897586581132
  ]
  factorNumerators := #[
    30875282, 0, 0, (-15077365), 26943573,
    0, (-15077365), (-25714661), 8044396
  ]
  residualNumerators := #[
    18711411463054436, (-224757577770), (-224757577770), (-224757577770), 18710985413023106,
    42596379408, (-224757577770), 42596379408, 18711521606516018
  ]

end PauliDirectGramDraft.IntegerResidualGenerated
