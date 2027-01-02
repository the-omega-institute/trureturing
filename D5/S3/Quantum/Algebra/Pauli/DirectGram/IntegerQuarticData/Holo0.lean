/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/IntegerQuarticData/Holo0
   generality: I
   mirror-B: none(waiver:Internal IntegerQuarticData/Holo0 definitions or conditional support imported on the Consumer proof path; no independent exposition claim.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: none
   digest: Uncertified literal input or its data assembly only; this module supplies no proof of a finite certificate by itself. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.IntegerQuarticData.Holo0.Rows000
import D5.S3.Quantum.Algebra.Pauli.DirectGram.IntegerQuarticData.Holo0.Rows032
import D5.S3.Quantum.Algebra.Pauli.DirectGram.IntegerQuarticData.Holo0.Rows064

/- Concatenate contiguous row shards in original order. -/

namespace PauliDirectGramDraft.Quartic.IntegerQuarticData

def holo0 : Array Int :=
    holo0Rows000 ++
    holo0Rows032 ++
    holo0Rows064

end PauliDirectGramDraft.Quartic.IntegerQuarticData
