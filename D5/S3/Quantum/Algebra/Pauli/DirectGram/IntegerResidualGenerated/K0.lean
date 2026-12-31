/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/IntegerResidualGenerated/K0
   generality: I
   mirror-B: none(waiver:Internal IntegerResidualGenerated/K0 definitions or conditional support imported on the Consumer proof path; no independent exposition claim.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: none
   digest: Uncertified literal input or its data assembly only; this module supplies no proof of a finite certificate by itself. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.DirectResidualInt
import D5.S3.Quantum.Algebra.Pauli.DirectGram.IntegerResidualData.K0.Gram
import D5.S3.Quantum.Algebra.Pauli.DirectGram.IntegerResidualData.K0.Factor
import D5.S3.Quantum.Algebra.Pauli.DirectGram.IntegerResidualData.K0.Residual

namespace PauliDirectGramDraft.IntegerResidualGenerated

def K0 : IntegerResidualBlock where
  dimension := 67
  gramDenominator := 721977300000000000
  factorDenominator := 10000000
  commonDenominator := 721977300000000000000
  gramMultiplier := 1000
  factorSquareMultiplier := 7219773
  gramNumerators := PauliDirectGramDraft.IntegerResidualData.k0Gram
  factorNumerators := PauliDirectGramDraft.IntegerResidualData.k0Factor
  residualNumerators := PauliDirectGramDraft.IntegerResidualData.k0Residual

end PauliDirectGramDraft.IntegerResidualGenerated
