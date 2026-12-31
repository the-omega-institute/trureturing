/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/IntegerQuarticData/Mixed0
   generality: I
   mirror-B: none(waiver:Internal IntegerQuarticData/Mixed0 definitions or conditional support imported on the Consumer proof path; no independent exposition claim.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: none
   digest: Uncertified literal input or its data assembly only; this module supplies no proof of a finite certificate by itself. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.IntegerQuarticData.Mixed0.Rows000
import D5.S3.Quantum.Algebra.Pauli.DirectGram.IntegerQuarticData.Mixed0.Rows032
import D5.S3.Quantum.Algebra.Pauli.DirectGram.IntegerQuarticData.Mixed0.Rows064

/- Concatenate contiguous row shards in original order. -/

namespace PauliDirectGramDraft.Quartic.IntegerQuarticData

def mixed0 : Array Int :=
    mixed0Rows000 ++
    mixed0Rows032 ++
    mixed0Rows064

end PauliDirectGramDraft.Quartic.IntegerQuarticData
