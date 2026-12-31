/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows00/Row09Part02
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows00/Row09Part02.PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.complete_dot_09_57
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row57
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row58
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row59
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row60
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row61
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row62
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row63
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row64
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Gram.Row09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Residual.Row09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow66
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Pilot
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row66

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_dot_09_57 :
    (∑ k, IntegerResidualGenerated.H0.cnum 9 k * IntegerResidualGenerated.H0.cnum 57 k) = (-94683516320589) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 9 57
    fullFactorRow09 fullFactorRow57 full_factor_row09_query full_factor_row57_query).trans
    (by decide +kernel)

theorem full_entry_09_57 :
    IntegerResidualGenerated.H0.EntryIdentity 9 57 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 9 57
    (-181527332438635040) (-265285488611) (-94683516320589)
    (full_gram_row09_query 57) (full_residual_row09_query 57)
    complete_dot_09_57 (by decide +kernel)

theorem complete_dot_09_58 :
    (∑ k, IntegerResidualGenerated.H0.cnum 9 k * IntegerResidualGenerated.H0.cnum 58 k) = (-45535405602166) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 9 58
    fullFactorRow09 fullFactorRow58 full_factor_row09_query full_factor_row58_query).trans
    (by decide +kernel)

theorem full_entry_09_58 :
    IntegerResidualGenerated.H0.EntryIdentity 9 58 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 9 58
    (-87300526805747190) (-1649868932634) (-45535405602166)
    (full_gram_row09_query 58) (full_residual_row09_query 58)
    complete_dot_09_58 (by decide +kernel)

theorem complete_dot_09_59 :
    (∑ k, IntegerResidualGenerated.H0.cnum 9 k * IntegerResidualGenerated.H0.cnum 59 k) = 984646507980 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 9 59
    fullFactorRow09 fullFactorRow59 full_factor_row09_query full_factor_row59_query).trans
    (by decide +kernel)

theorem full_entry_09_59 :
    IntegerResidualGenerated.H0.EntryIdentity 9 59 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 9 59
    1887770547152490 5277406726020 984646507980
    (full_gram_row09_query 59) (full_residual_row09_query 59)
    complete_dot_09_59 (by decide +kernel)

theorem complete_dot_09_60 :
    (∑ k, IntegerResidualGenerated.H0.cnum 9 k * IntegerResidualGenerated.H0.cnum 60 k) = 984651402316 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 9 60
    fullFactorRow09 fullFactorRow60 full_factor_row09_query full_factor_row60_query).trans
    (by decide +kernel)

theorem full_entry_09_60 :
    IntegerResidualGenerated.H0.EntryIdentity 9 60 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 9 60
    1887770547152490 (-4106019147516) 984651402316
    (full_gram_row09_query 60) (full_residual_row09_query 60)
    complete_dot_09_60 (by decide +kernel)

theorem complete_dot_09_61 :
    (∑ k, IntegerResidualGenerated.H0.cnum 9 k * IntegerResidualGenerated.H0.cnum 61 k) = 984666795035 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 9 61
    fullFactorRow09 fullFactorRow61 full_factor_row09_query full_factor_row61_query).trans
    (by decide +kernel)

theorem full_entry_09_61 :
    IntegerResidualGenerated.H0.EntryIdentity 9 61 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 9 61
    1887770547152490 (-33616955407035) 984666795035
    (full_gram_row09_query 61) (full_residual_row09_query 61)
    complete_dot_09_61 (by decide +kernel)

theorem complete_dot_09_62 :
    (∑ k, IntegerResidualGenerated.H0.cnum 9 k * IntegerResidualGenerated.H0.cnum 62 k) = (-45535404577556) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 9 62
    fullFactorRow09 fullFactorRow62 full_factor_row09_query full_factor_row62_query).trans
    (by decide +kernel)

theorem full_entry_09_62 :
    IntegerResidualGenerated.H0.EntryIdentity 9 62 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 9 62
    (-87300526805747190) (-3614252249244) (-45535404577556)
    (full_gram_row09_query 62) (full_residual_row09_query 62)
    complete_dot_09_62 (by decide +kernel)

theorem complete_dot_09_63 :
    (∑ k, IntegerResidualGenerated.H0.cnum 9 k * IntegerResidualGenerated.H0.cnum 63 k) = 984638978980 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 9 63
    fullFactorRow09 fullFactorRow63 full_factor_row09_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_09_63 :
    IntegerResidualGenerated.H0.EntryIdentity 9 63 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 9 63
    1887770547152490 19712013055020 984638978980
    (full_gram_row09_query 63) (full_residual_row09_query 63)
    complete_dot_09_63 (by decide +kernel)

theorem complete_dot_09_64 :
    (∑ k, IntegerResidualGenerated.H0.cnum 9 k * IntegerResidualGenerated.H0.cnum 64 k) = (-78723916374458) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 9 64
    fullFactorRow09 fullFactorRow64 full_factor_row09_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_09_64 :
    IntegerResidualGenerated.H0.EntryIdentity 9 64 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 9 64
    (-150929568841545780) 2355481472058 (-78723916374458)
    (full_gram_row09_query 64) (full_residual_row09_query 64)
    complete_dot_09_64 (by decide +kernel)

theorem complete_dot_09_65 :
    (∑ k, IntegerResidualGenerated.H0.cnum 9 k * IntegerResidualGenerated.H0.cnum 65 k) = (-78723916374458) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 9 65
    fullFactorRow09 factorRow65 full_factor_row09_query factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_09_65 :
    IntegerResidualGenerated.H0.EntryIdentity 9 65 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 9 65
    (-150929568841545780) 2355481472058 (-78723916374458)
    (full_gram_row09_query 65) (full_residual_row09_query 65)
    complete_dot_09_65 (by decide +kernel)

theorem complete_dot_09_66 :
    (∑ k, IntegerResidualGenerated.H0.cnum 9 k * IntegerResidualGenerated.H0.cnum 66 k) = (-78723916374458) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 9 66
    fullFactorRow09 factorRow66 full_factor_row09_query factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_09_66 :
    IntegerResidualGenerated.H0.EntryIdentity 9 66 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 9 66
    (-150929568841545780) 2355481472058 (-78723916374458)
    (full_gram_row09_query 66) (full_residual_row09_query 66)
    complete_dot_09_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_09_57 :
    (∑ k, IntegerResidualGenerated.K0.cnum 9 k * IntegerResidualGenerated.K0.cnum 57 k) = (-88279391730583) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 9 57
    fullFactorRow09 fullFactorRow57 full_factor_row09_query full_factor_row57_query).trans
    (by decide +kernel)

theorem full_entry_09_57 :
    IntegerResidualGenerated.K0.EntryIdentity 9 57 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 9 57
    (-637357154710120020) 14162766397659 (-88279391730583)
    (full_gram_row09_query 57) (full_residual_row09_query 57)
    complete_dot_09_57 (by decide +kernel)

theorem complete_dot_09_58 :
    (∑ k, IntegerResidualGenerated.K0.cnum 9 k * IntegerResidualGenerated.K0.cnum 58 k) = 17551925123439 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 9 58
    fullFactorRow09 fullFactorRow58 full_factor_row09_query full_factor_row58_query).trans
    (by decide +kernel)

theorem full_entry_09_58 :
    IntegerResidualGenerated.K0.EntryIdentity 9 58 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 9 58
    126720950987036340 35882809780653 17551925123439
    (full_gram_row09_query 58) (full_residual_row09_query 58)
    complete_dot_09_58 (by decide +kernel)

theorem complete_dot_09_59 :
    (∑ k, IntegerResidualGenerated.K0.cnum 9 k * IntegerResidualGenerated.K0.cnum 59 k) = 23843239586302 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 9 59
    fullFactorRow09 fullFactorRow59 full_factor_row09_query full_factor_row59_query).trans
    (by decide +kernel)

theorem full_entry_09_59 :
    IntegerResidualGenerated.K0.EntryIdentity 9 59 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 9 59
    172142765725633560 (-11672080789446) 23843239586302
    (full_gram_row09_query 59) (full_residual_row09_query 59)
    complete_dot_09_59 (by decide +kernel)

theorem complete_dot_09_60 :
    (∑ k, IntegerResidualGenerated.K0.cnum 9 k * IntegerResidualGenerated.K0.cnum 60 k) = 23843235300020 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 9 60
    fullFactorRow09 fullFactorRow60 full_factor_row09_query full_factor_row60_query).trans
    (by decide +kernel)

theorem full_entry_09_60 :
    IntegerResidualGenerated.K0.EntryIdentity 9 60 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 9 60
    172142765725633560 19273902264540 23843235300020
    (full_gram_row09_query 60) (full_residual_row09_query 60)
    complete_dot_09_60 (by decide +kernel)

theorem complete_dot_09_61 :
    (∑ k, IntegerResidualGenerated.K0.cnum 9 k * IntegerResidualGenerated.K0.cnum 61 k) = 23843234896892 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 9 61
    fullFactorRow09 fullFactorRow61 full_factor_row09_query full_factor_row61_query).trans
    (by decide +kernel)

theorem full_entry_09_61 :
    IntegerResidualGenerated.K0.EntryIdentity 9 61 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 9 61
    172142765725633560 22184394914484 23843234896892
    (full_gram_row09_query 61) (full_residual_row09_query 61)
    complete_dot_09_61 (by decide +kernel)

theorem complete_dot_09_62 :
    (∑ k, IntegerResidualGenerated.K0.cnum 9 k * IntegerResidualGenerated.K0.cnum 62 k) = 17551929250799 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 9 62
    fullFactorRow09 fullFactorRow62 full_factor_row09_query full_factor_row62_query).trans
    (by decide +kernel)

theorem full_entry_09_62 :
    IntegerResidualGenerated.K0.EntryIdentity 9 62 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 9 62
    126720950987036340 6084207491373 17551929250799
    (full_gram_row09_query 62) (full_residual_row09_query 62)
    complete_dot_09_62 (by decide +kernel)

theorem complete_dot_09_63 :
    (∑ k, IntegerResidualGenerated.K0.cnum 9 k * IntegerResidualGenerated.K0.cnum 63 k) = 23843240495011 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 9 63
    fullFactorRow09 fullFactorRow63 full_factor_row09_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_09_63 :
    IntegerResidualGenerated.K0.EntryIdentity 9 63 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 9 63
    172142765725633560 (-18232753492503) 23843240495011
    (full_gram_row09_query 63) (full_residual_row09_query 63)
    complete_dot_09_63 (by decide +kernel)

theorem complete_dot_09_64 :
    (∑ k, IntegerResidualGenerated.K0.cnum 9 k * IntegerResidualGenerated.K0.cnum 64 k) = 57589058449532 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 9 64
    fullFactorRow09 fullFactorRow64 full_factor_row09_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_09_64 :
    IntegerResidualGenerated.K0.EntryIdentity 9 64 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 9 64
    415779953383582884 24094229887764 57589058449532
    (full_gram_row09_query 64) (full_residual_row09_query 64)
    complete_dot_09_64 (by decide +kernel)

theorem complete_dot_09_65 :
    (∑ k, IntegerResidualGenerated.K0.cnum 9 k * IntegerResidualGenerated.K0.cnum 65 k) = 57589058449532 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 9 65
    fullFactorRow09 fullFactorRow65 full_factor_row09_query full_factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_09_65 :
    IntegerResidualGenerated.K0.EntryIdentity 9 65 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 9 65
    415779953383582884 24094229887764 57589058449532
    (full_gram_row09_query 65) (full_residual_row09_query 65)
    complete_dot_09_65 (by decide +kernel)

theorem complete_dot_09_66 :
    (∑ k, IntegerResidualGenerated.K0.cnum 9 k * IntegerResidualGenerated.K0.cnum 66 k) = 57589058449532 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 9 66
    fullFactorRow09 fullFactorRow66 full_factor_row09_query full_factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_09_66 :
    IntegerResidualGenerated.K0.EntryIdentity 9 66 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 9 66
    415779953383582884 24094229887764 57589058449532
    (full_gram_row09_query 66) (full_residual_row09_query 66)
    complete_dot_09_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
