/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Upper/Rows48/Row61Part00
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_entry_61_61 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Upper/Rows48/Row61Part00.full_entry_61_61
   digest: Exact full_entry_61_61 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row61
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row62
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row63
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row64
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row66
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Gram.Row61
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Residual.Row61

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_61_61 :
    (∑ k, IntegerResidualGenerated.K0.cnum 61 k * IntegerResidualGenerated.K0.cnum 61 k) = 159745044065782 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 61 61
    fullFactorRow61 fullFactorRow61 full_factor_row61_query full_factor_row61_query).trans
    (by decide +kernel)

theorem full_entry_61_61 :
    IntegerResidualGenerated.K0.EntryIdentity 61 61 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 61 61
    1160542665345899385 7219709315956277514 159745044065782
    (full_gram_row61_query 61) (full_residual_row61_query 61)
    complete_dot_61_61 (by decide +kernel)

theorem complete_dot_61_62 :
    (∑ k, IntegerResidualGenerated.K0.cnum 61 k * IntegerResidualGenerated.K0.cnum 62 k) = 90385145704776 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 61 62
    fullFactorRow61 fullFactorRow62 full_factor_row61_query full_factor_row62_query).trans
    (by decide +kernel)

theorem full_entry_61_62 :
    IntegerResidualGenerated.K0.EntryIdentity 61 62 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 61 62
    652560175251144105 (-59309263630848) 90385145704776
    (full_gram_row61_query 62) (full_residual_row61_query 62)
    complete_dot_61_62 (by decide +kernel)

theorem complete_dot_61_63 :
    (∑ k, IntegerResidualGenerated.K0.cnum 61 k * IntegerResidualGenerated.K0.cnum 63 k) = 90385146907388 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 61 63
    fullFactorRow61 fullFactorRow63 full_factor_row61_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_61_63 :
    IntegerResidualGenerated.K0.EntryIdentity 61 63 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 61 63
    652560175251144105 (-67991849277924) 90385146907388
    (full_gram_row61_query 63) (full_residual_row61_query 63)
    complete_dot_61_63 (by decide +kernel)

theorem complete_dot_61_64 :
    (∑ k, IntegerResidualGenerated.K0.cnum 61 k * IntegerResidualGenerated.K0.cnum 64 k) = 17551925647054 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 61 64
    fullFactorRow61 fullFactorRow64 full_factor_row61_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_61_64 :
    IntegerResidualGenerated.K0.EntryIdentity 61 64 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 61 64
    126720950987036340 32102428341258 17551925647054
    (full_gram_row61_query 64) (full_residual_row61_query 64)
    complete_dot_61_64 (by decide +kernel)

theorem complete_dot_61_65 :
    (∑ k, IntegerResidualGenerated.K0.cnum 61 k * IntegerResidualGenerated.K0.cnum 65 k) = 17551928779527 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 61 65
    fullFactorRow61 fullFactorRow65 full_factor_row61_query full_factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_61_65 :
    IntegerResidualGenerated.K0.EntryIdentity 61 65 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 61 65
    126720950987036340 9486684352629 17551928779527
    (full_gram_row61_query 65) (full_residual_row61_query 65)
    complete_dot_61_65 (by decide +kernel)

theorem complete_dot_61_66 :
    (∑ k, IntegerResidualGenerated.K0.cnum 61 k * IntegerResidualGenerated.K0.cnum 66 k) = 17551924322780 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 61 66
    fullFactorRow61 fullFactorRow66 full_factor_row61_query full_factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_61_66 :
    IntegerResidualGenerated.K0.EntryIdentity 61 66 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 61 66
    126720950987036340 41663386011060 17551924322780
    (full_gram_row61_query 66) (full_residual_row61_query 66)
    complete_dot_61_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
