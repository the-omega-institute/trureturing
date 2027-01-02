/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/IntegerResidualData/K0/Factor
   generality: I
   mirror-B: none(waiver:Internal IntegerResidualData/K0/Factor definitions or conditional support imported on the Consumer proof path; no independent exposition claim.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: none
   digest: Uncertified literal input or its data assembly only; this module supplies no proof of a finite certificate by itself. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.IntegerResidualData.K0.Factor.Rows000
import D5.S3.Quantum.Algebra.Pauli.DirectGram.IntegerResidualData.K0.Factor.Rows032
import D5.S3.Quantum.Algebra.Pauli.DirectGram.IntegerResidualData.K0.Factor.Rows064

/- Concatenate contiguous row shards in original order. -/

namespace PauliDirectGramDraft.IntegerResidualData

def k0Factor : Array Int :=
    k0FactorRows000 ++
    k0FactorRows032 ++
    k0FactorRows064

end PauliDirectGramDraft.IntegerResidualData
