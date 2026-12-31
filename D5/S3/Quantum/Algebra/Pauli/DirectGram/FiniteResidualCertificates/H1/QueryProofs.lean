/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H1/QueryProofs
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite symmetric consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H1/QueryProofs.symmetric
   digest: Exact symmetric prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H1.QueryGram
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H1.QueryFactor
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H1.QueryResidual
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.CachedQueries

/- Complete original entry, symmetry and dominance claims from actual lookup facts. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H1Queries

local instance : NeZero IntegerResidualGenerated.H1.dimension := ⟨by decide⟩

theorem entry (i j : Index) : IntegerResidualGenerated.H1.EntryIdentity i j := by
  apply CachedQueries.entry_of_queries (b := IntegerResidualGenerated.H1)
    gramValues factorValues residualValues gram_query factor_query residual_query i j
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem symmetric (i j : Index) :
    IntegerResidualGenerated.H1.rnum i j = IntegerResidualGenerated.H1.rnum j i := by
  simp only [residual_query]
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem dominates (i : Index) : IntegerResidualGenerated.H1.RowDominates i := by
  apply CachedQueries.row_of_queries (b := IntegerResidualGenerated.H1) residualValues residual_query i
  fin_cases i <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.H1Queries
