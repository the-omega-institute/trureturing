/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/IntegerResidualGenerated/H0
   generality: I
   mirror-B: none(waiver:Internal IntegerResidualGenerated/H0 definitions or conditional support imported on the Consumer proof path; no independent exposition claim.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: none
   digest: Uncertified literal input or its data assembly only; this module supplies no proof of a finite certificate by itself. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.DirectResidualInt
import D5.S3.Quantum.Algebra.Pauli.DirectGram.IntegerResidualData.H0.Gram
import D5.S3.Quantum.Algebra.Pauli.DirectGram.IntegerResidualData.H0.Factor
import D5.S3.Quantum.Algebra.Pauli.DirectGram.IntegerResidualData.H0.Residual

namespace PauliDirectGramDraft.IntegerResidualGenerated

def H0 : IntegerResidualBlock where
  dimension := 67
  gramDenominator := 191720100000000000
  factorDenominator := 10000000
  commonDenominator := 191720100000000000000
  gramMultiplier := 1000
  factorSquareMultiplier := 1917201
  gramNumerators := PauliDirectGramDraft.IntegerResidualData.h0Gram
  factorNumerators := PauliDirectGramDraft.IntegerResidualData.h0Factor
  residualNumerators := PauliDirectGramDraft.IntegerResidualData.h0Residual

end PauliDirectGramDraft.IntegerResidualGenerated
