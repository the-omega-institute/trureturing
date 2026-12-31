/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Upper/Rows24/Row36Part01
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_entry_36_60 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Upper/Rows24/Row36Part01.full_entry_36_60
   digest: Exact full_entry_36_60 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row36
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row60
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row61
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row62
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row63
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row64
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Gram.Row36
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Residual.Row36
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow66
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Pilot

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_dot_36_60 :
    (∑ k, IntegerResidualGenerated.H0.cnum 36 k * IntegerResidualGenerated.H0.cnum 60 k) = (-78723906971737) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 36 60
    fullFactorRow36 fullFactorRow60 full_factor_row36_query full_factor_row60_query).trans
    (by decide +kernel)

theorem full_entry_36_60 :
    IntegerResidualGenerated.H0.EntryIdentity 36 60 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 36 60
    (-150929568841545780) (-15671424631863) (-78723906971737)
    (full_gram_row36_query 60) (full_residual_row36_query 60)
    complete_dot_36_60 (by decide +kernel)

theorem complete_dot_36_61 :
    (∑ k, IntegerResidualGenerated.H0.cnum 36 k * IntegerResidualGenerated.H0.cnum 61 k) = 984662084903 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 36 61
    fullFactorRow36 fullFactorRow61 full_factor_row36_query full_factor_row61_query).trans
    (by decide +kernel)

theorem full_entry_36_61 :
    IntegerResidualGenerated.H0.EntryIdentity 36 61 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 36 61
    1887770547152490 (-24586685626503) 984662084903
    (full_gram_row36_query 61) (full_residual_row36_query 61)
    complete_dot_36_61 (by decide +kernel)

theorem complete_dot_36_62 :
    (∑ k, IntegerResidualGenerated.H0.cnum 36 k * IntegerResidualGenerated.H0.cnum 62 k) = 984651214032 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 36 62
    fullFactorRow36 fullFactorRow62 full_factor_row36_query full_factor_row62_query).trans
    (by decide +kernel)

theorem full_entry_36_62 :
    IntegerResidualGenerated.H0.EntryIdentity 36 62 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 36 62
    1887770547152490 (-3745040874432) 984651214032
    (full_gram_row36_query 62) (full_residual_row36_query 62)
    complete_dot_36_62 (by decide +kernel)

theorem complete_dot_36_63 :
    (∑ k, IntegerResidualGenerated.H0.cnum 36 k * IntegerResidualGenerated.H0.cnum 63 k) = (-45535414723884) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 36 63
    fullFactorRow36 fullFactorRow63 full_factor_row36_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_36_63 :
    IntegerResidualGenerated.H0.EntryIdentity 36 63 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 36 63
    (-87300526805747190) 15838297938684 (-45535414723884)
    (full_gram_row36_query 63) (full_residual_row36_query 63)
    complete_dot_36_63 (by decide +kernel)

theorem complete_dot_36_64 :
    (∑ k, IntegerResidualGenerated.H0.cnum 36 k * IntegerResidualGenerated.H0.cnum 64 k) = 984643624056 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 36 64
    fullFactorRow36 fullFactorRow64 full_factor_row36_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_36_64 :
    IntegerResidualGenerated.H0.EntryIdentity 36 64 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 36 64
    1887770547152490 10806468702744 984643624056
    (full_gram_row36_query 64) (full_residual_row36_query 64)
    complete_dot_36_64 (by decide +kernel)

theorem complete_dot_36_65 :
    (∑ k, IntegerResidualGenerated.H0.cnum 36 k * IntegerResidualGenerated.H0.cnum 65 k) = 984644754135 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 36 65
    fullFactorRow36 factorRow65 full_factor_row36_query factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_36_65 :
    IntegerResidualGenerated.H0.EntryIdentity 36 65 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 36 65
    1887770547152490 8639880113865 984644754135
    (full_gram_row36_query 65) (full_residual_row36_query 65)
    complete_dot_36_65 (by decide +kernel)

theorem complete_dot_36_66 :
    (∑ k, IntegerResidualGenerated.H0.cnum 36 k * IntegerResidualGenerated.H0.cnum 66 k) = (-45535409630772) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 36 66
    fullFactorRow36 factorRow66 full_factor_row36_query factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_36_66 :
    IntegerResidualGenerated.H0.EntryIdentity 36 66 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 36 66
    (-87300526805747190) 6073778519172 (-45535409630772)
    (full_gram_row36_query 66) (full_residual_row36_query 66)
    complete_dot_36_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
