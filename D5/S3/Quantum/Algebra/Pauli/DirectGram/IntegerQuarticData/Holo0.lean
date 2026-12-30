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
