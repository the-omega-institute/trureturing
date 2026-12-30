import D5.S3.Quantum.Algebra.Pauli.DirectGram.IntegerResidualData.K0.Factor.Rows000
import D5.S3.Quantum.Algebra.Pauli.DirectGram.IntegerResidualData.K0.Factor.Rows032
import D5.S3.Quantum.Algebra.Pauli.DirectGram.IntegerResidualData.K0.Factor.Rows064

/- Concatenate contiguous row shards in original order. -/

namespace PauliDirectGramDraft.IntegerResidualData

def k0Factor : Array Int :=
    k0FactorRows000 ++
    k0FactorRows032 ++
    k0FactorRows064

end PauliDirectGramDraft.IntegerResidualData
