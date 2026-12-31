/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows24/Row36Part01
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows24/Row36Part01.PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.complete_dot_36_60
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row36
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row60
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row61
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row62
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row63
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row64
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Gram.Row36
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Residual.Row36
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow66
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Pilot
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row66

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

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_36_60 :
    (∑ k, IntegerResidualGenerated.K0.cnum 36 k * IntegerResidualGenerated.K0.cnum 60 k) = 57589057238486 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 36 60
    fullFactorRow36 fullFactorRow60 full_factor_row36_query full_factor_row60_query).trans
    (by decide +kernel)

theorem full_entry_36_60 :
    IntegerResidualGenerated.K0.EntryIdentity 36 60 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 36 60
    415779953383582884 32837707100322 57589057238486
    (full_gram_row36_query 60) (full_residual_row36_query 60)
    complete_dot_36_60 (by decide +kernel)

theorem complete_dot_36_61 :
    (∑ k, IntegerResidualGenerated.K0.cnum 36 k * IntegerResidualGenerated.K0.cnum 61 k) = 23843235145559 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 36 61
    fullFactorRow36 fullFactorRow61 full_factor_row36_query full_factor_row61_query).trans
    (by decide +kernel)

theorem full_entry_36_61 :
    IntegerResidualGenerated.K0.EntryIdentity 36 61 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 36 61
    172142765725633560 20389075621893 23843235145559
    (full_gram_row36_query 61) (full_residual_row36_query 61)
    complete_dot_36_61 (by decide +kernel)

theorem complete_dot_36_62 :
    (∑ k, IntegerResidualGenerated.K0.cnum 36 k * IntegerResidualGenerated.K0.cnum 62 k) = 23843231917846 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 36 62
    fullFactorRow36 fullFactorRow62 full_factor_row36_query full_factor_row62_query).trans
    (by decide +kernel)

theorem full_entry_36_62 :
    IntegerResidualGenerated.K0.EntryIdentity 36 62 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 36 62
    172142765725633560 43692430791042 23843231917846
    (full_gram_row36_query 62) (full_residual_row36_query 62)
    complete_dot_36_62 (by decide +kernel)

theorem complete_dot_36_63 :
    (∑ k, IntegerResidualGenerated.K0.cnum 36 k * IntegerResidualGenerated.K0.cnum 63 k) = 17551927353730 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 36 63
    fullFactorRow36 fullFactorRow63 full_factor_row36_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_36_63 :
    IntegerResidualGenerated.K0.EntryIdentity 36 63 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 36 63
    126720950987036340 19780615036710 17551927353730
    (full_gram_row36_query 63) (full_residual_row36_query 63)
    complete_dot_36_63 (by decide +kernel)

theorem complete_dot_36_64 :
    (∑ k, IntegerResidualGenerated.K0.cnum 36 k * IntegerResidualGenerated.K0.cnum 64 k) = 23843242818381 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 36 64
    fullFactorRow36 fullFactorRow64 full_factor_row36_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_36_64 :
    IntegerResidualGenerated.K0.EntryIdentity 36 64 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 36 64
    172142765725633560 (-35006957487513) 23843242818381
    (full_gram_row36_query 64) (full_residual_row36_query 64)
    complete_dot_36_64 (by decide +kernel)

theorem complete_dot_36_65 :
    (∑ k, IntegerResidualGenerated.K0.cnum 36 k * IntegerResidualGenerated.K0.cnum 65 k) = 23843241306357 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 36 65
    fullFactorRow36 fullFactorRow65 full_factor_row36_query full_factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_36_65 :
    IntegerResidualGenerated.K0.EntryIdentity 36 65 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 36 65
    172142765725633560 (-24090487436961) 23843241306357
    (full_gram_row36_query 65) (full_residual_row36_query 65)
    complete_dot_36_65 (by decide +kernel)

theorem complete_dot_36_66 :
    (∑ k, IntegerResidualGenerated.K0.cnum 36 k * IntegerResidualGenerated.K0.cnum 66 k) = 17551931353971 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 36 66
    fullFactorRow36 fullFactorRow66 full_factor_row36_query full_factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_36_66 :
    IntegerResidualGenerated.K0.EntryIdentity 36 66 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 36 66
    126720950987036340 (-9100216928583) 17551931353971
    (full_gram_row36_query 66) (full_residual_row36_query 66)
    complete_dot_36_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
