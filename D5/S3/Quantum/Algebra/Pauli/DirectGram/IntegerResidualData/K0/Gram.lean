import D5.S3.Quantum.Algebra.Pauli.DirectGram.IntegerResidualData.K0.Gram.Rows000
import D5.S3.Quantum.Algebra.Pauli.DirectGram.IntegerResidualData.K0.Gram.Rows032
import D5.S3.Quantum.Algebra.Pauli.DirectGram.IntegerResidualData.K0.Gram.Rows064

/- Concatenate contiguous row shards in original order. -/

namespace PauliDirectGramDraft.IntegerResidualData

def k0Gram : Array Int :=
    k0GramRows000 ++
    k0GramRows032 ++
    k0GramRows064

end PauliDirectGramDraft.IntegerResidualData
