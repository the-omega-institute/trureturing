import D5.S3.Quantum.Algebra.Pauli.DirectGram.IntegerResidualData.K0.Residual.Rows000
import D5.S3.Quantum.Algebra.Pauli.DirectGram.IntegerResidualData.K0.Residual.Rows032
import D5.S3.Quantum.Algebra.Pauli.DirectGram.IntegerResidualData.K0.Residual.Rows064

/- Concatenate contiguous row shards in original order. -/

namespace PauliDirectGramDraft.IntegerResidualData

def k0Residual : Array Int :=
    k0ResidualRows000 ++
    k0ResidualRows032 ++
    k0ResidualRows064

end PauliDirectGramDraft.IntegerResidualData
