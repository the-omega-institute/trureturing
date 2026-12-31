/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows48/Row64Part00
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows48/Row64Part00.PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.complete_dot_64_64
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row64
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Gram.Row64
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Residual.Row64
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow66
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Pilot
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row66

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

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_64_64 :
    (∑ k, IntegerResidualGenerated.K0.cnum 64 k * IntegerResidualGenerated.K0.cnum 64 k) = 159745033605763 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 64 64
    fullFactorRow64 fullFactorRow64 full_factor_row64_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_64_64 :
    IntegerResidualGenerated.K0.EntryIdentity 64 64 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 64 64
    1160542665345899385 7219784834919033201 159745033605763
    (full_gram_row64_query 64) (full_residual_row64_query 64)
    complete_dot_64_64 (by decide +kernel)

theorem complete_dot_64_65 :
    (∑ k, IntegerResidualGenerated.K0.cnum 64 k * IntegerResidualGenerated.K0.cnum 65 k) = 90385146780786 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 64 65
    fullFactorRow64 fullFactorRow65 full_factor_row64_query full_factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_64_65 :
    IntegerResidualGenerated.K0.EntryIdentity 64 65 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 64 65
    652560175251144105 (-67077811576578) 90385146780786
    (full_gram_row64_query 65) (full_residual_row64_query 65)
    complete_dot_64_65 (by decide +kernel)

theorem complete_dot_64_66 :
    (∑ k, IntegerResidualGenerated.K0.cnum 64 k * IntegerResidualGenerated.K0.cnum 66 k) = 90385148098378 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 64 66
    fullFactorRow64 fullFactorRow66 full_factor_row64_query full_factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_64_66 :
    IntegerResidualGenerated.K0.EntryIdentity 64 66 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 64 66
    652560175251144105 (-76590526723194) 90385148098378
    (full_gram_row64_query 66) (full_residual_row64_query 66)
    complete_dot_64_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
