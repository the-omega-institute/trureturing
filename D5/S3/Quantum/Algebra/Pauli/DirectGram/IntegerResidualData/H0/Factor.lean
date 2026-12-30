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
