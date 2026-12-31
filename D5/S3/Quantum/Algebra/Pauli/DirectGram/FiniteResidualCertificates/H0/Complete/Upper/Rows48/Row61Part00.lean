/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Upper/Rows48/Row61Part00
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_entry_61_61 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Upper/Rows48/Row61Part00.full_entry_61_61
   digest: Exact full_entry_61_61 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row61
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row62
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row63
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row64
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Gram.Row61
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Residual.Row61
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow66
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Pilot

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_dot_61_61 :
    (∑ k, IntegerResidualGenerated.H0.cnum 61 k * IntegerResidualGenerated.H0.cnum 61 k) = 538254959486386 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 61 61
    fullFactorRow61 fullFactorRow61 full_factor_row61_query full_factor_row61_query).trans
    (by decide +kernel)

theorem full_entry_61_61 :
    IntegerResidualGenerated.H0.EntryIdentity 61 61 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 61 61
    1033860157683250755 1917211100992029414 538254959486386
    (full_gram_row61_query 61) (full_residual_row61_query 61)
    complete_dot_61_61 (by decide +kernel)

theorem complete_dot_61_62 :
    (∑ k, IntegerResidualGenerated.H0.cnum 61 k * IntegerResidualGenerated.H0.cnum 62 k) = 345935826145783 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 61 62
    fullFactorRow61 fullFactorRow62 full_factor_row61_query full_factor_row62_query).trans
    (by decide +kernel)

theorem full_entry_61_62 :
    IntegerResidualGenerated.H0.EntryIdentity 61 62 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 61 62
    663228514322475860 2499954546617 345935826145783
    (full_gram_row61_query 62) (full_residual_row61_query 62)
    complete_dot_61_62 (by decide +kernel)

theorem complete_dot_61_63 :
    (∑ k, IntegerResidualGenerated.H0.cnum 61 k * IntegerResidualGenerated.H0.cnum 63 k) = 345935823133862 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 61 63
    fullFactorRow61 fullFactorRow63 full_factor_row61_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_61_63 :
    IntegerResidualGenerated.H0.EntryIdentity 61 63 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 61 63
    663228514322475860 8274412499738 345935823133862
    (full_gram_row61_query 63) (full_residual_row61_query 63)
    complete_dot_61_63 (by decide +kernel)

theorem complete_dot_61_64 :
    (∑ k, IntegerResidualGenerated.H0.cnum 61 k * IntegerResidualGenerated.H0.cnum 64 k) = (-45535418025515) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 61 64
    fullFactorRow61 fullFactorRow64 full_factor_row61_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_61_64 :
    IntegerResidualGenerated.H0.EntryIdentity 61 64 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 61 64
    (-87300526805747190) 22168188193515 (-45535418025515)
    (full_gram_row61_query 64) (full_residual_row61_query 64)
    complete_dot_61_64 (by decide +kernel)

theorem complete_dot_61_65 :
    (∑ k, IntegerResidualGenerated.H0.cnum 61 k * IntegerResidualGenerated.H0.cnum 65 k) = (-45535426647259) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 61 65
    fullFactorRow61 factorRow65 full_factor_row61_query factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_61_65 :
    IntegerResidualGenerated.H0.EntryIdentity 61 65 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 61 65
    (-87300526805747190) 38697804412059 (-45535426647259)
    (full_gram_row61_query 65) (full_residual_row61_query 65)
    complete_dot_61_65 (by decide +kernel)

theorem complete_dot_61_66 :
    (∑ k, IntegerResidualGenerated.H0.cnum 61 k * IntegerResidualGenerated.H0.cnum 66 k) = (-45535426885283) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 61 66
    fullFactorRow61 factorRow66 full_factor_row61_query factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_61_66 :
    IntegerResidualGenerated.H0.EntryIdentity 61 66 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 61 66
    (-87300526805747190) 39154144262883 (-45535426885283)
    (full_gram_row61_query 66) (full_residual_row61_query 66)
    complete_dot_61_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
