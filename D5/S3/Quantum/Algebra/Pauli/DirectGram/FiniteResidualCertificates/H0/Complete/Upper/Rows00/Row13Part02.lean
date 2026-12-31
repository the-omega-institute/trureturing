/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Upper/Rows00/Row13Part02
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_entry_13_61 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Upper/Rows00/Row13Part02.full_entry_13_61
   digest: Exact full_entry_13_61 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row13
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row61
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row62
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row63
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row64
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Gram.Row13
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Residual.Row13
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow66
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Pilot

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_dot_13_61 :
    (∑ k, IntegerResidualGenerated.H0.cnum 13 k * IntegerResidualGenerated.H0.cnum 61 k) = 984660796436 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 13 61
    fullFactorRow13 fullFactorRow61 full_factor_row13_query full_factor_row61_query).trans
    (by decide +kernel)

theorem full_entry_13_61 :
    IntegerResidualGenerated.H0.EntryIdentity 13 61 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 13 61
    1887770547152490 (-22116435405636) 984660796436
    (full_gram_row13_query 61) (full_residual_row13_query 61)
    complete_dot_13_61 (by decide +kernel)

theorem complete_dot_13_62 :
    (∑ k, IntegerResidualGenerated.H0.cnum 13 k * IntegerResidualGenerated.H0.cnum 62 k) = 984652765662 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 13 62
    fullFactorRow13 fullFactorRow62 full_factor_row13_query full_factor_row62_query).trans
    (by decide +kernel)

theorem full_entry_13_62 :
    IntegerResidualGenerated.H0.EntryIdentity 13 62 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 13 62
    1887770547152490 (-6719827462062) 984652765662
    (full_gram_row13_query 62) (full_residual_row13_query 62)
    complete_dot_13_62 (by decide +kernel)

theorem complete_dot_13_63 :
    (∑ k, IntegerResidualGenerated.H0.cnum 13 k * IntegerResidualGenerated.H0.cnum 63 k) = (-45535410369938) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 13 63
    fullFactorRow13 fullFactorRow63 full_factor_row13_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_13_63 :
    IntegerResidualGenerated.H0.EntryIdentity 13 63 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 13 63
    (-87300526805747190) 7490908313538 (-45535410369938)
    (full_gram_row13_query 63) (full_residual_row13_query 63)
    complete_dot_13_63 (by decide +kernel)

theorem complete_dot_13_64 :
    (∑ k, IntegerResidualGenerated.H0.cnum 13 k * IntegerResidualGenerated.H0.cnum 64 k) = (-78723917664670) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 13 64
    fullFactorRow13 fullFactorRow64 full_factor_row13_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_13_64 :
    IntegerResidualGenerated.H0.EntryIdentity 13 64 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 13 64
    (-150929568841545780) 4829077208670 (-78723917664670)
    (full_gram_row13_query 64) (full_residual_row13_query 64)
    complete_dot_13_64 (by decide +kernel)

theorem complete_dot_13_65 :
    (∑ k, IntegerResidualGenerated.H0.cnum 13 k * IntegerResidualGenerated.H0.cnum 65 k) = (-78723917664670) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 13 65
    fullFactorRow13 factorRow65 full_factor_row13_query factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_13_65 :
    IntegerResidualGenerated.H0.EntryIdentity 13 65 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 13 65
    (-150929568841545780) 4829077208670 (-78723917664670)
    (full_gram_row13_query 65) (full_residual_row13_query 65)
    complete_dot_13_65 (by decide +kernel)

theorem complete_dot_13_66 :
    (∑ k, IntegerResidualGenerated.H0.cnum 13 k * IntegerResidualGenerated.H0.cnum 66 k) = (-78723917664670) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 13 66
    fullFactorRow13 factorRow66 full_factor_row13_query factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_13_66 :
    IntegerResidualGenerated.H0.EntryIdentity 13 66 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 13 66
    (-150929568841545780) 4829077208670 (-78723917664670)
    (full_gram_row13_query 66) (full_residual_row13_query 66)
    complete_dot_13_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
