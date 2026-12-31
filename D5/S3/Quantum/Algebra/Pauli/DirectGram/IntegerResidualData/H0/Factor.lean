/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/IntegerResidualData/H0/Factor
   generality: I
   mirror-B: none(waiver:Internal IntegerResidualData/H0/Factor definitions or conditional support imported on the Consumer proof path; no independent exposition claim.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: none
   digest: Uncertified literal input or its data assembly only; this module supplies no proof of a finite certificate by itself. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.IntegerResidualData.H0.Factor.Rows000
import D5.S3.Quantum.Algebra.Pauli.DirectGram.IntegerResidualData.H0.Factor.Rows032
import D5.S3.Quantum.Algebra.Pauli.DirectGram.IntegerResidualData.H0.Factor.Rows064

/- Concatenate contiguous row shards in original order. -/

namespace PauliDirectGramDraft.IntegerResidualData

def h0Factor : Array Int :=
    h0FactorRows000 ++
    h0FactorRows032 ++
    h0FactorRows064

end PauliDirectGramDraft.IntegerResidualData
