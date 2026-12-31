/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Upper/Rows48/Row58Part00
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_entry_58_58 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Upper/Rows48/Row58Part00.full_entry_58_58
   digest: Exact full_entry_58_58 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row58
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row59
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row60
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row61
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row62
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row63
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row64
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row66
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Gram.Row58
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Residual.Row58

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_58_58 :
    (∑ k, IntegerResidualGenerated.K0.cnum 58 k * IntegerResidualGenerated.K0.cnum 58 k) = 159745037434491 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 58 58
    fullFactorRow58 fullFactorRow58 full_factor_row58_query full_factor_row58_query).trans
    (by decide +kernel)

theorem full_entry_58_58 :
    IntegerResidualGenerated.K0.EntryIdentity 58 58 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 58 58
    1160542665345899385 7219757192371994457 159745037434491
    (full_gram_row58_query 58) (full_residual_row58_query 58)
    complete_dot_58_58 (by decide +kernel)

theorem complete_dot_58_59 :
    (∑ k, IntegerResidualGenerated.K0.cnum 58 k * IntegerResidualGenerated.K0.cnum 59 k) = 90385147152924 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 58 59
    fullFactorRow58 fullFactorRow59 full_factor_row58_query full_factor_row59_query).trans
    (by decide +kernel)

theorem full_entry_58_59 :
    IntegerResidualGenerated.K0.EntryIdentity 58 59 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 58 59
    652560175251144105 (-69764563461252) 90385147152924
    (full_gram_row58_query 59) (full_residual_row58_query 59)
    complete_dot_58_59 (by decide +kernel)

theorem complete_dot_58_60 :
    (∑ k, IntegerResidualGenerated.K0.cnum 58 k * IntegerResidualGenerated.K0.cnum 60 k) = 90385140916362 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 58 60
    fullFactorRow58 fullFactorRow60 full_factor_row58_query full_factor_row60_query).trans
    (by decide +kernel)

theorem full_entry_58_60 :
    IntegerResidualGenerated.K0.EntryIdentity 58 60 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 58 60
    652560175251144105 (-24738001520826) 90385140916362
    (full_gram_row58_query 60) (full_residual_row58_query 60)
    complete_dot_58_60 (by decide +kernel)

theorem complete_dot_58_61 :
    (∑ k, IntegerResidualGenerated.K0.cnum 58 k * IntegerResidualGenerated.K0.cnum 61 k) = 17551929918717 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 58 61
    fullFactorRow58 fullFactorRow61 full_factor_row58_query full_factor_row61_query).trans
    (by decide +kernel)

theorem full_entry_58_61 :
    IntegerResidualGenerated.K0.EntryIdentity 58 61 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 58 61
    126720950987036340 1261991148759 17551929918717
    (full_gram_row58_query 61) (full_residual_row58_query 61)
    complete_dot_58_61 (by decide +kernel)

theorem complete_dot_58_62 :
    (∑ k, IntegerResidualGenerated.K0.cnum 58 k * IntegerResidualGenerated.K0.cnum 62 k) = 17551930025402 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 58 62
    fullFactorRow58 fullFactorRow62 full_factor_row58_query full_factor_row62_query).trans
    (by decide +kernel)

theorem full_entry_58_62 :
    IntegerResidualGenerated.K0.EntryIdentity 58 62 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 58 62
    126720950987036340 491749666254 17551930025402
    (full_gram_row58_query 62) (full_residual_row58_query 62)
    complete_dot_58_62 (by decide +kernel)

theorem complete_dot_58_63 :
    (∑ k, IntegerResidualGenerated.K0.cnum 58 k * IntegerResidualGenerated.K0.cnum 63 k) = 17551930855594 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 58 63
    fullFactorRow58 fullFactorRow63 full_factor_row58_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_58_63 :
    IntegerResidualGenerated.K0.EntryIdentity 58 63 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 58 63
    126720950987036340 (-5502048120162) 17551930855594
    (full_gram_row58_query 63) (full_residual_row58_query 63)
    complete_dot_58_63 (by decide +kernel)

theorem complete_dot_58_64 :
    (∑ k, IntegerResidualGenerated.K0.cnum 58 k * IntegerResidualGenerated.K0.cnum 64 k) = 17551934712581 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 58 64
    fullFactorRow58 fullFactorRow64 full_factor_row58_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_58_64 :
    IntegerResidualGenerated.K0.EntryIdentity 58 64 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 58 64
    126720950987036340 (-33348618724113) 17551934712581
    (full_gram_row58_query 64) (full_residual_row58_query 64)
    complete_dot_58_64 (by decide +kernel)

theorem complete_dot_58_65 :
    (∑ k, IntegerResidualGenerated.K0.cnum 58 k * IntegerResidualGenerated.K0.cnum 65 k) = 17551933488321 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 58 65
    fullFactorRow58 fullFactorRow65 full_factor_row58_query full_factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_58_65 :
    IntegerResidualGenerated.K0.EntryIdentity 58 65 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 58 65
    126720950987036340 (-24509739431133) 17551933488321
    (full_gram_row58_query 65) (full_residual_row58_query 65)
    complete_dot_58_65 (by decide +kernel)

theorem complete_dot_58_66 :
    (∑ k, IntegerResidualGenerated.K0.cnum 58 k * IntegerResidualGenerated.K0.cnum 66 k) = 17551932898204 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 58 66
    fullFactorRow58 fullFactorRow66 full_factor_row58_query full_factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_58_66 :
    IntegerResidualGenerated.K0.EntryIdentity 58 66 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 58 66
    126720950987036340 (-20249228647692) 17551932898204
    (full_gram_row58_query 66) (full_residual_row58_query 66)
    complete_dot_58_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
