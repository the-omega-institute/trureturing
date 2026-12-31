/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Upper/Rows48/Row60Part00
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_entry_60_60 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Upper/Rows48/Row60Part00.full_entry_60_60
   digest: Exact full_entry_60_60 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row60
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row61
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row62
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row63
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row64
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Gram.Row60
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Residual.Row60
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow66
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Pilot

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_dot_60_60 :
    (∑ k, IntegerResidualGenerated.H0.cnum 60 k * IntegerResidualGenerated.H0.cnum 60 k) = 538254960846668 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 60 60
    fullFactorRow60 fullFactorRow60 full_factor_row60_query full_factor_row60_query).trans
    (by decide +kernel)

theorem full_entry_60_60 :
    IntegerResidualGenerated.H0.EntryIdentity 60 60 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 60 60
    1033860157683250755 1917208493058018732 538254960846668
    (full_gram_row60_query 60) (full_residual_row60_query 60)
    complete_dot_60_60 (by decide +kernel)

theorem complete_dot_60_61 :
    (∑ k, IntegerResidualGenerated.H0.cnum 60 k * IntegerResidualGenerated.H0.cnum 61 k) = (-45535411597446) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 60 61
    fullFactorRow60 fullFactorRow61 full_factor_row60_query full_factor_row61_query).trans
    (by decide +kernel)

theorem full_entry_60_61 :
    IntegerResidualGenerated.H0.EntryIdentity 60 61 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 60 61
    (-87300526805747190) 9844287878646 (-45535411597446)
    (full_gram_row60_query 61) (full_residual_row60_query 61)
    complete_dot_60_61 (by decide +kernel)

theorem complete_dot_60_62 :
    (∑ k, IntegerResidualGenerated.H0.cnum 60 k * IntegerResidualGenerated.H0.cnum 62 k) = (-45535408257002) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 60 62
    fullFactorRow60 fullFactorRow62 full_factor_row60_query full_factor_row62_query).trans
    (by decide +kernel)

theorem full_entry_60_62 :
    IntegerResidualGenerated.H0.EntryIdentity 60 62 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 60 62
    (-87300526805747190) 3439985301402 (-45535408257002)
    (full_gram_row60_query 62) (full_residual_row60_query 62)
    complete_dot_60_62 (by decide +kernel)

theorem complete_dot_60_63 :
    (∑ k, IntegerResidualGenerated.H0.cnum 60 k * IntegerResidualGenerated.H0.cnum 63 k) = (-45535408661665) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 60 63
    fullFactorRow60 fullFactorRow63 full_factor_row60_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_60_63 :
    IntegerResidualGenerated.H0.EntryIdentity 60 63 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 60 63
    (-87300526805747190) 4215805609665 (-45535408661665)
    (full_gram_row60_query 63) (full_residual_row60_query 63)
    complete_dot_60_63 (by decide +kernel)

theorem complete_dot_60_64 :
    (∑ k, IntegerResidualGenerated.H0.cnum 60 k * IntegerResidualGenerated.H0.cnum 64 k) = (-45535411474173) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 60 64
    fullFactorRow60 fullFactorRow64 full_factor_row60_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_60_64 :
    IntegerResidualGenerated.H0.EntryIdentity 60 64 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 60 64
    (-87300526805747190) 9607948759773 (-45535411474173)
    (full_gram_row60_query 64) (full_residual_row60_query 64)
    complete_dot_60_64 (by decide +kernel)

theorem complete_dot_60_65 :
    (∑ k, IntegerResidualGenerated.H0.cnum 60 k * IntegerResidualGenerated.H0.cnum 65 k) = (-45535402974643) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 60 65
    fullFactorRow60 factorRow65 full_factor_row60_query factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_60_65 :
    IntegerResidualGenerated.H0.EntryIdentity 60 65 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 60 65
    (-87300526805747190) (-6687358655757) (-45535402974643)
    (full_gram_row60_query 65) (full_residual_row60_query 65)
    complete_dot_60_65 (by decide +kernel)

theorem complete_dot_60_66 :
    (∑ k, IntegerResidualGenerated.H0.cnum 60 k * IntegerResidualGenerated.H0.cnum 66 k) = (-45535406051218) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 60 66
    fullFactorRow60 factorRow66 full_factor_row60_query factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_60_66 :
    IntegerResidualGenerated.H0.EntryIdentity 60 66 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 60 66
    (-87300526805747190) (-788945989182) (-45535406051218)
    (full_gram_row60_query 66) (full_residual_row60_query 66)
    complete_dot_60_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
