/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Upper/Rows00/Row11Part02
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_entry_11_59 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Upper/Rows00/Row11Part02.full_entry_11_59
   digest: Exact full_entry_11_59 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row11
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row59
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row60
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row61
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row62
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row63
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row64
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row66
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Gram.Row11
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Residual.Row11

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_11_59 :
    (∑ k, IntegerResidualGenerated.K0.cnum 11 k * IntegerResidualGenerated.K0.cnum 59 k) = 23843235980697 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 11 59
    fullFactorRow11 fullFactorRow59 full_factor_row11_query full_factor_row59_query).trans
    (by decide +kernel)

theorem full_entry_11_59 :
    IntegerResidualGenerated.K0.EntryIdentity 11 59 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 11 59
    172142765725633560 14359568838219 23843235980697
    (full_gram_row11_query 59) (full_residual_row11_query 59)
    complete_dot_11_59 (by decide +kernel)

theorem complete_dot_11_60 :
    (∑ k, IntegerResidualGenerated.K0.cnum 11 k * IntegerResidualGenerated.K0.cnum 60 k) = 17551928240664 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 11 60
    fullFactorRow11 fullFactorRow60 full_factor_row11_query full_factor_row60_query).trans
    (by decide +kernel)

theorem full_entry_11_60 :
    IntegerResidualGenerated.K0.EntryIdentity 11 60 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 11 60
    126720950987036340 13377152890728 17551928240664
    (full_gram_row11_query 60) (full_residual_row11_query 60)
    complete_dot_11_60 (by decide +kernel)

theorem complete_dot_11_61 :
    (∑ k, IntegerResidualGenerated.K0.cnum 11 k * IntegerResidualGenerated.K0.cnum 61 k) = 23843239736770 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 11 61
    fullFactorRow11 fullFactorRow61 full_factor_row11_query full_factor_row61_query).trans
    (by decide +kernel)

theorem full_entry_11_61 :
    IntegerResidualGenerated.K0.EntryIdentity 11 61 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 11 61
    172142765725633560 (-12758425593210) 23843239736770
    (full_gram_row11_query 61) (full_residual_row11_query 61)
    complete_dot_11_61 (by decide +kernel)

theorem complete_dot_11_62 :
    (∑ k, IntegerResidualGenerated.K0.cnum 11 k * IntegerResidualGenerated.K0.cnum 62 k) = 17551925794476 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 11 62
    fullFactorRow11 fullFactorRow62 full_factor_row11_query full_factor_row62_query).trans
    (by decide +kernel)

theorem full_entry_11_62 :
    IntegerResidualGenerated.K0.EntryIdentity 11 62 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 11 62
    126720950987036340 31038074966052 17551925794476
    (full_gram_row11_query 62) (full_residual_row11_query 62)
    complete_dot_11_62 (by decide +kernel)

theorem complete_dot_11_63 :
    (∑ k, IntegerResidualGenerated.K0.cnum 11 k * IntegerResidualGenerated.K0.cnum 63 k) = 23843240412169 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 11 63
    fullFactorRow11 fullFactorRow63 full_factor_row11_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_11_63 :
    IntegerResidualGenerated.K0.EntryIdentity 11 63 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 11 63
    172142765725633560 (-17634653057637) 23843240412169
    (full_gram_row11_query 63) (full_residual_row11_query 63)
    complete_dot_11_63 (by decide +kernel)

theorem complete_dot_11_64 :
    (∑ k, IntegerResidualGenerated.K0.cnum 11 k * IntegerResidualGenerated.K0.cnum 64 k) = 57589063335423 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 11 64
    fullFactorRow11 fullFactorRow64 full_factor_row11_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_11_64 :
    IntegerResidualGenerated.K0.EntryIdentity 11 64 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 11 64
    415779953383582884 (-11180794034979) 57589063335423
    (full_gram_row11_query 64) (full_residual_row11_query 64)
    complete_dot_11_64 (by decide +kernel)

theorem complete_dot_11_65 :
    (∑ k, IntegerResidualGenerated.K0.cnum 11 k * IntegerResidualGenerated.K0.cnum 65 k) = 57589063335423 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 11 65
    fullFactorRow11 fullFactorRow65 full_factor_row11_query full_factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_11_65 :
    IntegerResidualGenerated.K0.EntryIdentity 11 65 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 11 65
    415779953383582884 (-11180794034979) 57589063335423
    (full_gram_row11_query 65) (full_residual_row11_query 65)
    complete_dot_11_65 (by decide +kernel)

theorem complete_dot_11_66 :
    (∑ k, IntegerResidualGenerated.K0.cnum 11 k * IntegerResidualGenerated.K0.cnum 66 k) = 57589063335423 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 11 66
    fullFactorRow11 fullFactorRow66 full_factor_row11_query full_factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_11_66 :
    IntegerResidualGenerated.K0.EntryIdentity 11 66 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 11 66
    415779953383582884 (-11180794034979) 57589063335423
    (full_gram_row11_query 66) (full_residual_row11_query 66)
    complete_dot_11_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
