/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Upper/Rows48/Row59Part00
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_entry_59_59 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Upper/Rows48/Row59Part00.full_entry_59_59
   digest: Exact full_entry_59_59 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row59
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row60
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row61
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row62
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row63
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row64
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row66
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Gram.Row59
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Residual.Row59

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_59_59 :
    (∑ k, IntegerResidualGenerated.K0.cnum 59 k * IntegerResidualGenerated.K0.cnum 59 k) = 159745040739499 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 59 59
    fullFactorRow59 fullFactorRow59 full_factor_row59_query full_factor_row59_query).trans
    (by decide +kernel)

theorem full_entry_59_59 :
    IntegerResidualGenerated.K0.EntryIdentity 59 59 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 59 59
    1160542665345899385 7219733330964471273 159745040739499
    (full_gram_row59_query 59) (full_residual_row59_query 59)
    complete_dot_59_59 (by decide +kernel)

theorem complete_dot_59_60 :
    (∑ k, IntegerResidualGenerated.K0.cnum 59 k * IntegerResidualGenerated.K0.cnum 60 k) = 90385139616577 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 59 60
    fullFactorRow59 fullFactorRow60 full_factor_row59_query full_factor_row60_query).trans
    (by decide +kernel)

theorem full_entry_59_60 :
    IntegerResidualGenerated.K0.EntryIdentity 59 60 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 59 60
    652560175251144105 (-15353848872021) 90385139616577
    (full_gram_row59_query 60) (full_residual_row59_query 60)
    complete_dot_59_60 (by decide +kernel)

theorem complete_dot_59_61 :
    (∑ k, IntegerResidualGenerated.K0.cnum 59 k * IntegerResidualGenerated.K0.cnum 61 k) = 17551931331832 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 59 61
    fullFactorRow59 fullFactorRow61 full_factor_row59_query full_factor_row61_query).trans
    (by decide +kernel)

theorem full_entry_59_61 :
    IntegerResidualGenerated.K0.EntryIdentity 59 61 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 59 61
    126720950987036340 (-8940378374136) 17551931331832
    (full_gram_row59_query 61) (full_residual_row59_query 61)
    complete_dot_59_61 (by decide +kernel)

theorem complete_dot_59_62 :
    (∑ k, IntegerResidualGenerated.K0.cnum 59 k * IntegerResidualGenerated.K0.cnum 62 k) = 17551934276900 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 59 62
    fullFactorRow59 fullFactorRow62 full_factor_row59_query full_factor_row62_query).trans
    (by decide +kernel)

theorem full_entry_59_62 :
    IntegerResidualGenerated.K0.EntryIdentity 59 62 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 59 62
    126720950987036340 (-30203100803700) 17551934276900
    (full_gram_row59_query 62) (full_residual_row59_query 62)
    complete_dot_59_62 (by decide +kernel)

theorem complete_dot_59_63 :
    (∑ k, IntegerResidualGenerated.K0.cnum 59 k * IntegerResidualGenerated.K0.cnum 63 k) = 17551933183997 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 59 63
    fullFactorRow59 fullFactorRow63 full_factor_row59_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_59_63 :
    IntegerResidualGenerated.K0.EntryIdentity 59 63 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 59 63
    126720950987036340 (-22312589232681) 17551933183997
    (full_gram_row59_query 63) (full_residual_row59_query 63)
    complete_dot_59_63 (by decide +kernel)

theorem complete_dot_59_64 :
    (∑ k, IntegerResidualGenerated.K0.cnum 59 k * IntegerResidualGenerated.K0.cnum 64 k) = 17551930056212 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 59 64
    fullFactorRow59 fullFactorRow64 full_factor_row59_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_59_64 :
    IntegerResidualGenerated.K0.EntryIdentity 59 64 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 59 64
    126720950987036340 269308460124 17551930056212
    (full_gram_row59_query 64) (full_residual_row59_query 64)
    complete_dot_59_64 (by decide +kernel)

theorem complete_dot_59_65 :
    (∑ k, IntegerResidualGenerated.K0.cnum 59 k * IntegerResidualGenerated.K0.cnum 65 k) = 17551925270323 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 59 65
    fullFactorRow59 fullFactorRow65 full_factor_row59_query full_factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_59_65 :
    IntegerResidualGenerated.K0.EntryIdentity 59 65 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 59 65
    126720950987036340 34822340643321 17551925270323
    (full_gram_row59_query 65) (full_residual_row59_query 65)
    complete_dot_59_65 (by decide +kernel)

theorem complete_dot_59_66 :
    (∑ k, IntegerResidualGenerated.K0.cnum 59 k * IntegerResidualGenerated.K0.cnum 66 k) = 17551925866424 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 59 66
    fullFactorRow59 fullFactorRow66 full_factor_row59_query full_factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_59_66 :
    IntegerResidualGenerated.K0.EntryIdentity 59 66 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 59 66
    126720950987036340 30518626738248 17551925866424
    (full_gram_row59_query 66) (full_residual_row59_query 66)
    complete_dot_59_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
