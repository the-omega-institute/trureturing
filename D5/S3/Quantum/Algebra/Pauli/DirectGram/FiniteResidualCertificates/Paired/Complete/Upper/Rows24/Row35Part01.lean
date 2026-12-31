/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows24/Row35Part01
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows24/Row35Part01.PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.complete_dot_35_59
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row35
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row59
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row60
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row61
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row62
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row63
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row64
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Gram.Row35
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Residual.Row35
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow66
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Pilot
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row66

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_dot_35_59 :
    (∑ k, IntegerResidualGenerated.H0.cnum 35 k * IntegerResidualGenerated.H0.cnum 59 k) = (-78723912679630) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 35 59
    fullFactorRow35 fullFactorRow59 full_factor_row35_query full_factor_row59_query).trans
    (by decide +kernel)

theorem full_entry_35_59 :
    IntegerResidualGenerated.H0.EntryIdentity 35 59 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 35 59
    (-150929568841545780) (-4728246464370) (-78723912679630)
    (full_gram_row35_query 59) (full_residual_row35_query 59)
    complete_dot_35_59 (by decide +kernel)

theorem complete_dot_35_60 :
    (∑ k, IntegerResidualGenerated.H0.cnum 35 k * IntegerResidualGenerated.H0.cnum 60 k) = (-78723910037751) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 35 60
    fullFactorRow35 fullFactorRow60 full_factor_row35_query full_factor_row60_query).trans
    (by decide +kernel)

theorem full_entry_35_60 :
    IntegerResidualGenerated.H0.EntryIdentity 35 60 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 35 60
    (-150929568841545780) (-9793259525049) (-78723910037751)
    (full_gram_row35_query 60) (full_residual_row35_query 60)
    complete_dot_35_60 (by decide +kernel)

theorem complete_dot_35_61 :
    (∑ k, IntegerResidualGenerated.H0.cnum 35 k * IntegerResidualGenerated.H0.cnum 61 k) = 984660396287 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 35 61
    fullFactorRow35 fullFactorRow61 full_factor_row35_query full_factor_row61_query).trans
    (by decide +kernel)

theorem full_entry_35_61 :
    IntegerResidualGenerated.H0.EntryIdentity 35 61 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 35 61
    1887770547152490 (-21349269342687) 984660396287
    (full_gram_row35_query 61) (full_residual_row35_query 61)
    complete_dot_35_61 (by decide +kernel)

theorem complete_dot_35_62 :
    (∑ k, IntegerResidualGenerated.H0.cnum 35 k * IntegerResidualGenerated.H0.cnum 62 k) = (-45535405466365) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 35 62
    fullFactorRow35 fullFactorRow62 full_factor_row35_query full_factor_row62_query).trans
    (by decide +kernel)

theorem full_entry_35_62 :
    IntegerResidualGenerated.H0.EntryIdentity 35 62 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 35 62
    (-87300526805747190) (-1910226745635) (-45535405466365)
    (full_gram_row35_query 62) (full_residual_row35_query 62)
    complete_dot_35_62 (by decide +kernel)

theorem complete_dot_35_63 :
    (∑ k, IntegerResidualGenerated.H0.cnum 35 k * IntegerResidualGenerated.H0.cnum 63 k) = 984649534512 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 35 63
    fullFactorRow35 fullFactorRow63 full_factor_row35_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_35_63 :
    IntegerResidualGenerated.H0.EntryIdentity 35 63 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 35 63
    1887770547152490 (-525063450912) 984649534512
    (full_gram_row35_query 63) (full_residual_row35_query 63)
    complete_dot_35_63 (by decide +kernel)

theorem complete_dot_35_64 :
    (∑ k, IntegerResidualGenerated.H0.cnum 35 k * IntegerResidualGenerated.H0.cnum 64 k) = 984650661359 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 35 64
    fullFactorRow35 fullFactorRow64 full_factor_row35_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_35_64 :
    IntegerResidualGenerated.H0.EntryIdentity 35 64 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 35 64
    1887770547152490 (-2685455646159) 984650661359
    (full_gram_row35_query 64) (full_residual_row35_query 64)
    complete_dot_35_64 (by decide +kernel)

theorem complete_dot_35_65 :
    (∑ k, IntegerResidualGenerated.H0.cnum 35 k * IntegerResidualGenerated.H0.cnum 65 k) = 984647540958 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 35 65
    fullFactorRow35 factorRow65 full_factor_row35_query factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_35_65 :
    IntegerResidualGenerated.H0.EntryIdentity 35 65 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 35 65
    1887770547152490 3296980271442 984647540958
    (full_gram_row35_query 65) (full_residual_row35_query 65)
    complete_dot_35_65 (by decide +kernel)

theorem complete_dot_35_66 :
    (∑ k, IntegerResidualGenerated.H0.cnum 35 k * IntegerResidualGenerated.H0.cnum 66 k) = (-45535404997843) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 35 66
    fullFactorRow35 factorRow66 full_factor_row35_query factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_35_66 :
    IntegerResidualGenerated.H0.EntryIdentity 35 66 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 35 66
    (-87300526805747190) (-2808477592557) (-45535404997843)
    (full_gram_row35_query 66) (full_residual_row35_query 66)
    complete_dot_35_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_35_59 :
    (∑ k, IntegerResidualGenerated.K0.cnum 35 k * IntegerResidualGenerated.K0.cnum 59 k) = 57589061785329 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 35 59
    fullFactorRow35 fullFactorRow59 full_factor_row35_query full_factor_row59_query).trans
    (by decide +kernel)

theorem full_entry_35_59 :
    IntegerResidualGenerated.K0.EntryIdentity 35 59 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 35 59
    415779953383582884 10532773683 57589061785329
    (full_gram_row35_query 59) (full_residual_row35_query 59)
    complete_dot_35_59 (by decide +kernel)

theorem complete_dot_35_60 :
    (∑ k, IntegerResidualGenerated.K0.cnum 35 k * IntegerResidualGenerated.K0.cnum 60 k) = 57589062946697 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 35 60
    fullFactorRow35 fullFactorRow60 full_factor_row35_query full_factor_row60_query).trans
    (by decide +kernel)

theorem full_entry_35_60 :
    IntegerResidualGenerated.K0.EntryIdentity 35 60 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 35 60
    415779953383582884 (-8374280555781) 57589062946697
    (full_gram_row35_query 60) (full_residual_row35_query 60)
    complete_dot_35_60 (by decide +kernel)

theorem complete_dot_35_61 :
    (∑ k, IntegerResidualGenerated.K0.cnum 35 k * IntegerResidualGenerated.K0.cnum 61 k) = 23843231963700 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 35 61
    fullFactorRow35 fullFactorRow61 full_factor_row35_query full_factor_row61_query).trans
    (by decide +kernel)

theorem full_entry_35_61 :
    IntegerResidualGenerated.K0.EntryIdentity 35 61 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 35 61
    172142765725633560 43361375319900 23843231963700
    (full_gram_row35_query 61) (full_residual_row35_query 61)
    complete_dot_35_61 (by decide +kernel)

theorem complete_dot_35_62 :
    (∑ k, IntegerResidualGenerated.K0.cnum 35 k * IntegerResidualGenerated.K0.cnum 62 k) = 17551924707783 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 35 62
    fullFactorRow35 fullFactorRow62 full_factor_row35_query full_factor_row62_query).trans
    (by decide +kernel)

theorem full_entry_35_62 :
    IntegerResidualGenerated.K0.EntryIdentity 35 62 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 35 62
    126720950987036340 38883751746741 17551924707783
    (full_gram_row35_query 62) (full_residual_row35_query 62)
    complete_dot_35_62 (by decide +kernel)

theorem complete_dot_35_63 :
    (∑ k, IntegerResidualGenerated.K0.cnum 35 k * IntegerResidualGenerated.K0.cnum 63 k) = 23843230428984 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 35 63
    fullFactorRow35 fullFactorRow63 full_factor_row35_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_35_63 :
    IntegerResidualGenerated.K0.EntryIdentity 35 63 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 35 63
    172142765725633560 54441676459368 23843230428984
    (full_gram_row35_query 63) (full_residual_row35_query 63)
    complete_dot_35_63 (by decide +kernel)

theorem complete_dot_35_64 :
    (∑ k, IntegerResidualGenerated.K0.cnum 35 k * IntegerResidualGenerated.K0.cnum 64 k) = 23843240220306 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 35 64
    fullFactorRow35 fullFactorRow64 full_factor_row35_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_35_64 :
    IntegerResidualGenerated.K0.EntryIdentity 35 64 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 35 64
    172142765725633560 (-16249445750538) 23843240220306
    (full_gram_row35_query 64) (full_residual_row35_query 64)
    complete_dot_35_64 (by decide +kernel)

theorem complete_dot_35_65 :
    (∑ k, IntegerResidualGenerated.K0.cnum 35 k * IntegerResidualGenerated.K0.cnum 65 k) = 23843240581751 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 35 65
    fullFactorRow35 fullFactorRow65 full_factor_row35_query full_factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_35_65 :
    IntegerResidualGenerated.K0.EntryIdentity 35 65 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 35 65
    172142765725633560 (-18858996602523) 23843240581751
    (full_gram_row35_query 65) (full_residual_row35_query 65)
    complete_dot_35_65 (by decide +kernel)

theorem complete_dot_35_66 :
    (∑ k, IntegerResidualGenerated.K0.cnum 35 k * IntegerResidualGenerated.K0.cnum 66 k) = 17551934253197 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 35 66
    fullFactorRow35 fullFactorRow66 full_factor_row35_query full_factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_35_66 :
    IntegerResidualGenerated.K0.EntryIdentity 35 66 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 35 66
    126720950987036340 (-30031970524281) 17551934253197
    (full_gram_row35_query 66) (full_residual_row35_query 66)
    complete_dot_35_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
