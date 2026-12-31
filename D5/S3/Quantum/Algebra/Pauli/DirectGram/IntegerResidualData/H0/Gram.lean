/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/IntegerResidualData/H0/Gram
   generality: I
   mirror-B: none(waiver:Internal IntegerResidualData/H0/Gram definitions or conditional support imported on the Consumer proof path; no independent exposition claim.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: none
   digest: Uncertified literal input or its data assembly only; this module supplies no proof of a finite certificate by itself. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.IntegerResidualData.H0.Gram.Rows000
import D5.S3.Quantum.Algebra.Pauli.DirectGram.IntegerResidualData.H0.Gram.Rows032
import D5.S3.Quantum.Algebra.Pauli.DirectGram.IntegerResidualData.H0.Gram.Rows064

/- Concatenate contiguous row shards in original order. -/

namespace PauliDirectGramDraft.IntegerResidualData

def h0Gram : Array Int :=
    h0GramRows000 ++
    h0GramRows032 ++
    h0GramRows064

end PauliDirectGramDraft.IntegerResidualData
