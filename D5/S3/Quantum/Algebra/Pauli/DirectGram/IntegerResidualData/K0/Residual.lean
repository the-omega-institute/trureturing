/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/IntegerResidualData/K0/Residual
   generality: I
   mirror-B: none(waiver:Internal IntegerResidualData/K0/Residual definitions or conditional support imported on the Consumer proof path; no independent exposition claim.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: none
   digest: Uncertified literal input or its data assembly only; this module supplies no proof of a finite certificate by itself. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.IntegerResidualData.K0.Residual.Rows000
import D5.S3.Quantum.Algebra.Pauli.DirectGram.IntegerResidualData.K0.Residual.Rows032
import D5.S3.Quantum.Algebra.Pauli.DirectGram.IntegerResidualData.K0.Residual.Rows064

/- Concatenate contiguous row shards in original order. -/

namespace PauliDirectGramDraft.IntegerResidualData

def k0Residual : Array Int :=
    k0ResidualRows000 ++
    k0ResidualRows032 ++
    k0ResidualRows064

end PauliDirectGramDraft.IntegerResidualData
