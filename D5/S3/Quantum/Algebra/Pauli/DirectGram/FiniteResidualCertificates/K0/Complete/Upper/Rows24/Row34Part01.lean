/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Upper/Rows24/Row34Part01
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_entry_34_58 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Upper/Rows24/Row34Part01.full_entry_34_58
   digest: Exact full_entry_34_58 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row34
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row58
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row59
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row60
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row61
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row62
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row63
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row64
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row66
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Gram.Row34
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Residual.Row34

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_34_58 :
    (∑ k, IntegerResidualGenerated.K0.cnum 34 k * IntegerResidualGenerated.K0.cnum 58 k) = 57589059083563 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 34 58
    fullFactorRow34 fullFactorRow58 full_factor_row34_query full_factor_row58_query).trans
    (by decide +kernel)

theorem full_entry_34_58 :
    IntegerResidualGenerated.K0.EntryIdentity 34 58 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 34 58
    415779953383582884 19516669992801 57589059083563
    (full_gram_row34_query 58) (full_residual_row34_query 58)
    complete_dot_34_58 (by decide +kernel)

theorem complete_dot_34_59 :
    (∑ k, IntegerResidualGenerated.K0.cnum 34 k * IntegerResidualGenerated.K0.cnum 59 k) = 57589053741158 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 34 59
    fullFactorRow34 fullFactorRow59 full_factor_row34_query full_factor_row59_query).trans
    (by decide +kernel)

theorem full_entry_34_59 :
    IntegerResidualGenerated.K0.EntryIdentity 34 59 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 34 59
    415779953383582884 58087621366866 57589053741158
    (full_gram_row34_query 59) (full_residual_row34_query 59)
    complete_dot_34_59 (by decide +kernel)

theorem complete_dot_34_60 :
    (∑ k, IntegerResidualGenerated.K0.cnum 34 k * IntegerResidualGenerated.K0.cnum 60 k) = 57589055702847 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 34 60
    fullFactorRow34 fullFactorRow60 full_factor_row34_query full_factor_row60_query).trans
    (by decide +kernel)

theorem full_entry_34_60 :
    IntegerResidualGenerated.K0.EntryIdentity 34 60 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 34 60
    415779953383582884 43924672090269 57589055702847
    (full_gram_row34_query 60) (full_residual_row34_query 60)
    complete_dot_34_60 (by decide +kernel)

theorem complete_dot_34_61 :
    (∑ k, IntegerResidualGenerated.K0.cnum 34 k * IntegerResidualGenerated.K0.cnum 61 k) = 17551929420267 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 34 61
    fullFactorRow34 fullFactorRow61 full_factor_row34_query full_factor_row61_query).trans
    (by decide +kernel)

theorem full_entry_34_61 :
    IntegerResidualGenerated.K0.EntryIdentity 34 61 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 34 61
    126720950987036340 4860687000609 17551929420267
    (full_gram_row34_query 61) (full_residual_row34_query 61)
    complete_dot_34_61 (by decide +kernel)

theorem complete_dot_34_62 :
    (∑ k, IntegerResidualGenerated.K0.cnum 34 k * IntegerResidualGenerated.K0.cnum 62 k) = 23843233819203 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 34 62
    fullFactorRow34 fullFactorRow62 full_factor_row34_query full_factor_row62_query).trans
    (by decide +kernel)

theorem full_entry_34_62 :
    IntegerResidualGenerated.K0.EntryIdentity 34 62 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 34 62
    172142765725633560 29965064859081 23843233819203
    (full_gram_row34_query 62) (full_residual_row34_query 62)
    complete_dot_34_62 (by decide +kernel)

theorem complete_dot_34_63 :
    (∑ k, IntegerResidualGenerated.K0.cnum 34 k * IntegerResidualGenerated.K0.cnum 63 k) = 23843239376990 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 34 63
    fullFactorRow34 fullFactorRow63 full_factor_row34_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_34_63 :
    IntegerResidualGenerated.K0.EntryIdentity 34 63 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 34 63
    172142765725633560 (-10160895663270) 23843239376990
    (full_gram_row34_query 63) (full_residual_row34_query 63)
    complete_dot_34_63 (by decide +kernel)

theorem complete_dot_34_64 :
    (∑ k, IntegerResidualGenerated.K0.cnum 34 k * IntegerResidualGenerated.K0.cnum 64 k) = 23843242453948 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 34 64
    fullFactorRow34 fullFactorRow64 full_factor_row34_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_34_64 :
    IntegerResidualGenerated.K0.EntryIdentity 34 64 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 34 64
    172142765725633560 (-32375833953804) 23843242453948
    (full_gram_row34_query 64) (full_residual_row34_query 64)
    complete_dot_34_64 (by decide +kernel)

theorem complete_dot_34_65 :
    (∑ k, IntegerResidualGenerated.K0.cnum 34 k * IntegerResidualGenerated.K0.cnum 65 k) = 23843238889430 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 34 65
    fullFactorRow34 fullFactorRow65 full_factor_row34_query full_factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_34_65 :
    IntegerResidualGenerated.K0.EntryIdentity 34 65 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 34 65
    172142765725633560 (-6640823139390) 23843238889430
    (full_gram_row34_query 65) (full_residual_row34_query 65)
    complete_dot_34_65 (by decide +kernel)

theorem complete_dot_34_66 :
    (∑ k, IntegerResidualGenerated.K0.cnum 34 k * IntegerResidualGenerated.K0.cnum 66 k) = 17551926770906 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 34 66
    fullFactorRow34 fullFactorRow66 full_factor_row34_query full_factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_34_66 :
    IntegerResidualGenerated.K0.EntryIdentity 34 66 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 34 66
    126720950987036340 23988472015662 17551926770906
    (full_gram_row34_query 66) (full_residual_row34_query 66)
    complete_dot_34_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
