/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows48/Row63Part00
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows48/Row63Part00.PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.complete_dot_63_63
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row63
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row64
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Gram.Row63
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Residual.Row63
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow66
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Pilot
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row66

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_dot_63_63 :
    (∑ k, IntegerResidualGenerated.H0.cnum 63 k * IntegerResidualGenerated.H0.cnum 63 k) = 538254949358690 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 63 63
    fullFactorRow63 fullFactorRow63 full_factor_row63_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_63_63 :
    IntegerResidualGenerated.H0.EntryIdentity 63 63 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 63 63
    1033860157683250755 1917230517820928310 538254949358690
    (full_gram_row63_query 63) (full_residual_row63_query 63)
    complete_dot_63_63 (by decide +kernel)

theorem complete_dot_63_64 :
    (∑ k, IntegerResidualGenerated.H0.cnum 63 k * IntegerResidualGenerated.H0.cnum 64 k) = (-45535410072828) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 63 64
    fullFactorRow63 fullFactorRow64 full_factor_row63_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_63_64 :
    IntegerResidualGenerated.H0.EntryIdentity 63 64 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 63 64
    (-87300526805747190) 6921288724428 (-45535410072828)
    (full_gram_row63_query 64) (full_residual_row63_query 64)
    complete_dot_63_64 (by decide +kernel)

theorem complete_dot_63_65 :
    (∑ k, IntegerResidualGenerated.H0.cnum 63 k * IntegerResidualGenerated.H0.cnum 65 k) = (-45535412279128) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 63 65
    fullFactorRow63 factorRow65 full_factor_row63_query factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_63_65 :
    IntegerResidualGenerated.H0.EntryIdentity 63 65 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 63 65
    (-87300526805747190) 11151209290728 (-45535412279128)
    (full_gram_row63_query 65) (full_residual_row63_query 65)
    complete_dot_63_65 (by decide +kernel)

theorem complete_dot_63_66 :
    (∑ k, IntegerResidualGenerated.H0.cnum 63 k * IntegerResidualGenerated.H0.cnum 66 k) = (-45535402570615) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 63 66
    fullFactorRow63 factorRow66 full_factor_row63_query factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_63_66 :
    IntegerResidualGenerated.H0.EntryIdentity 63 66 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 63 66
    (-87300526805747190) (-7461961541385) (-45535402570615)
    (full_gram_row63_query 66) (full_residual_row63_query 66)
    complete_dot_63_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_63_63 :
    (∑ k, IntegerResidualGenerated.K0.cnum 63 k * IntegerResidualGenerated.K0.cnum 63 k) = 159745045557025 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 63 63
    fullFactorRow63 fullFactorRow63 full_factor_row63_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_63_63 :
    IntegerResidualGenerated.K0.EntryIdentity 63 63 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 63 63
    1160542665345899385 7219698549520329675 159745045557025
    (full_gram_row63_query 63) (full_residual_row63_query 63)
    complete_dot_63_63 (by decide +kernel)

theorem complete_dot_63_64 :
    (∑ k, IntegerResidualGenerated.K0.cnum 63 k * IntegerResidualGenerated.K0.cnum 64 k) = 17551928108993 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 63 64
    fullFactorRow63 fullFactorRow64 full_factor_row63_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_63_64 :
    IntegerResidualGenerated.K0.EntryIdentity 63 64 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 63 64
    126720950987036340 14327787621411 17551928108993
    (full_gram_row63_query 64) (full_residual_row63_query 64)
    complete_dot_63_64 (by decide +kernel)

theorem complete_dot_63_65 :
    (∑ k, IntegerResidualGenerated.K0.cnum 63 k * IntegerResidualGenerated.K0.cnum 65 k) = 17551931939700 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 63 65
    fullFactorRow63 fullFactorRow65 full_factor_row63_query full_factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_63_65 :
    IntegerResidualGenerated.K0.EntryIdentity 63 65 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 63 65
    126720950987036340 (-13329047348100) 17551931939700
    (full_gram_row63_query 65) (full_residual_row63_query 65)
    complete_dot_63_65 (by decide +kernel)

theorem complete_dot_63_66 :
    (∑ k, IntegerResidualGenerated.K0.cnum 63 k * IntegerResidualGenerated.K0.cnum 66 k) = 17551925670799 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 63 66
    fullFactorRow63 fullFactorRow66 full_factor_row63_query full_factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_63_66 :
    IntegerResidualGenerated.K0.EntryIdentity 63 66 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 63 66
    126720950987036340 31930994831373 17551925670799
    (full_gram_row63_query 66) (full_residual_row63_query 66)
    complete_dot_63_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
