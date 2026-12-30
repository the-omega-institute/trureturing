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
