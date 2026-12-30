import D5.S3.Quantum.Algebra.Pauli.DirectGram.IntegerResidualData.H0.Residual.Rows000
import D5.S3.Quantum.Algebra.Pauli.DirectGram.IntegerResidualData.H0.Residual.Rows032
import D5.S3.Quantum.Algebra.Pauli.DirectGram.IntegerResidualData.H0.Residual.Rows064

/- Concatenate contiguous row shards in original order. -/

namespace PauliDirectGramDraft.IntegerResidualData

def h0Residual : Array Int :=
    h0ResidualRows000 ++
    h0ResidualRows032 ++
    h0ResidualRows064

end PauliDirectGramDraft.IntegerResidualData
