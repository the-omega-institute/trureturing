/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Upper/Rows48/Row64Part00
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_entry_64_64 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Upper/Rows48/Row64Part00.full_entry_64_64
   digest: Exact full_entry_64_64 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row64
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Gram.Row64
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Residual.Row64
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow66
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Pilot

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_dot_64_64 :
    (∑ k, IntegerResidualGenerated.H0.cnum 64 k * IntegerResidualGenerated.H0.cnum 64 k) = 538254974783986 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 64 64
    fullFactorRow64 fullFactorRow64 full_factor_row64_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_64_64 :
    IntegerResidualGenerated.H0.EntryIdentity 64 64 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 64 64
    1033860157683250755 1917181772418011814 538254974783986
    (full_gram_row64_query 64) (full_residual_row64_query 64)
    complete_dot_64_64 (by decide +kernel)

theorem complete_dot_64_65 :
    (∑ k, IntegerResidualGenerated.H0.cnum 64 k * IntegerResidualGenerated.H0.cnum 65 k) = 345935832755533 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 64 65
    fullFactorRow64 factorRow65 full_factor_row64_query factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_64_65 :
    IntegerResidualGenerated.H0.EntryIdentity 64 65 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 64 65
    663228514322475860 (-10172264763133) 345935832755533
    (full_gram_row64_query 65) (full_residual_row64_query 65)
    complete_dot_64_65 (by decide +kernel)

theorem complete_dot_64_66 :
    (∑ k, IntegerResidualGenerated.H0.cnum 64 k * IntegerResidualGenerated.H0.cnum 66 k) = 345935821227976 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 64 66
    fullFactorRow64 factorRow66 full_factor_row64_query factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_64_66 :
    IntegerResidualGenerated.H0.EntryIdentity 64 66 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 64 66
    663228514322475860 11928379044824 345935821227976
    (full_gram_row64_query 66) (full_residual_row64_query 66)
    complete_dot_64_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
