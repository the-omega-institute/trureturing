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
