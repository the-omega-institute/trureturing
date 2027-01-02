/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Upper/Rows00/Row05Part02
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_entry_05_53 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Upper/Rows00/Row05Part02.full_entry_05_53
   digest: Exact full_entry_05_53 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row53
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row54
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row55
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row56
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row57
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row58
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row59
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row60
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row61
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row62
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row63
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row64
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Gram.Row05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Residual.Row05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow66
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Pilot

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_dot_05_53 :
    (∑ k, IntegerResidualGenerated.H0.cnum 5 k * IntegerResidualGenerated.H0.cnum 53 k) = 984645787378 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 5 53
    fullFactorRow05 fullFactorRow53 full_factor_row05_query full_factor_row53_query).trans
    (by decide +kernel)

theorem full_entry_05_53 :
    IntegerResidualGenerated.H0.EntryIdentity 5 53 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 5 53
    1887770547152490 6658945601022 984645787378
    (full_gram_row05_query 53) (full_residual_row05_query 53)
    complete_dot_05_53 (by decide +kernel)

theorem complete_dot_05_54 :
    (∑ k, IntegerResidualGenerated.H0.cnum 5 k * IntegerResidualGenerated.H0.cnum 54 k) = (-78723906572535) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 5 54
    fullFactorRow05 fullFactorRow54 full_factor_row05_query full_factor_row54_query).trans
    (by decide +kernel)

theorem full_entry_05_54 :
    IntegerResidualGenerated.H0.EntryIdentity 5 54 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 5 54
    (-150929568841545780) (-16436775105465) (-78723906572535)
    (full_gram_row05_query 54) (full_residual_row05_query 54)
    complete_dot_05_54 (by decide +kernel)

theorem complete_dot_05_55 :
    (∑ k, IntegerResidualGenerated.H0.cnum 5 k * IntegerResidualGenerated.H0.cnum 55 k) = (-78723906572535) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 5 55
    fullFactorRow05 fullFactorRow55 full_factor_row05_query full_factor_row55_query).trans
    (by decide +kernel)

theorem full_entry_05_55 :
    IntegerResidualGenerated.H0.EntryIdentity 5 55 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 5 55
    (-150929568841545780) (-16436775105465) (-78723906572535)
    (full_gram_row05_query 55) (full_residual_row05_query 55)
    complete_dot_05_55 (by decide +kernel)

theorem complete_dot_05_56 :
    (∑ k, IntegerResidualGenerated.H0.cnum 5 k * IntegerResidualGenerated.H0.cnum 56 k) = (-78723906572535) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 5 56
    fullFactorRow05 fullFactorRow56 full_factor_row05_query full_factor_row56_query).trans
    (by decide +kernel)

theorem full_entry_05_56 :
    IntegerResidualGenerated.H0.EntryIdentity 5 56 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 5 56
    (-150929568841545780) (-16436775105465) (-78723906572535)
    (full_gram_row05_query 56) (full_residual_row05_query 56)
    complete_dot_05_56 (by decide +kernel)

theorem complete_dot_05_57 :
    (∑ k, IntegerResidualGenerated.H0.cnum 5 k * IntegerResidualGenerated.H0.cnum 57 k) = (-94683516231710) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 5 57
    fullFactorRow05 fullFactorRow57 full_factor_row05_query full_factor_row57_query).trans
    (by decide +kernel)

theorem full_entry_05_57 :
    IntegerResidualGenerated.H0.EntryIdentity 5 57 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 5 57
    (-181527332438635040) (-435684396290) (-94683516231710)
    (full_gram_row05_query 57) (full_residual_row05_query 57)
    complete_dot_05_57 (by decide +kernel)

theorem complete_dot_05_58 :
    (∑ k, IntegerResidualGenerated.H0.cnum 5 k * IntegerResidualGenerated.H0.cnum 58 k) = (-45535403682543) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 5 58
    fullFactorRow05 fullFactorRow58 full_factor_row05_query full_factor_row58_query).trans
    (by decide +kernel)

theorem full_entry_05_58 :
    IntegerResidualGenerated.H0.EntryIdentity 5 58 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 5 58
    (-87300526805747190) (-5330172067857) (-45535403682543)
    (full_gram_row05_query 58) (full_residual_row05_query 58)
    complete_dot_05_58 (by decide +kernel)

theorem complete_dot_05_59 :
    (∑ k, IntegerResidualGenerated.H0.cnum 5 k * IntegerResidualGenerated.H0.cnum 59 k) = 984650746671 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 5 59
    fullFactorRow05 fullFactorRow59 full_factor_row05_query full_factor_row59_query).trans
    (by decide +kernel)

theorem full_entry_05_59 :
    IntegerResidualGenerated.H0.EntryIdentity 5 59 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 5 59
    1887770547152490 (-2849015897871) 984650746671
    (full_gram_row05_query 59) (full_residual_row05_query 59)
    complete_dot_05_59 (by decide +kernel)

theorem complete_dot_05_60 :
    (∑ k, IntegerResidualGenerated.H0.cnum 5 k * IntegerResidualGenerated.H0.cnum 60 k) = 984655265267 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 5 60
    fullFactorRow05 fullFactorRow60 full_factor_row05_query full_factor_row60_query).trans
    (by decide +kernel)

theorem full_entry_05_60 :
    IntegerResidualGenerated.H0.EntryIdentity 5 60 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 5 60
    1887770547152490 (-11512072667667) 984655265267
    (full_gram_row05_query 60) (full_residual_row05_query 60)
    complete_dot_05_60 (by decide +kernel)

theorem complete_dot_05_61 :
    (∑ k, IntegerResidualGenerated.H0.cnum 5 k * IntegerResidualGenerated.H0.cnum 61 k) = (-45535392082922) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 5 61
    fullFactorRow05 fullFactorRow61 full_factor_row05_query full_factor_row61_query).trans
    (by decide +kernel)

theorem full_entry_05_61 :
    IntegerResidualGenerated.H0.EntryIdentity 5 61 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 5 61
    (-87300526805747190) (-27568977048678) (-45535392082922)
    (full_gram_row05_query 61) (full_residual_row05_query 61)
    complete_dot_05_61 (by decide +kernel)

theorem complete_dot_05_62 :
    (∑ k, IntegerResidualGenerated.H0.cnum 5 k * IntegerResidualGenerated.H0.cnum 62 k) = 984645787378 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 5 62
    fullFactorRow05 fullFactorRow62 full_factor_row05_query full_factor_row62_query).trans
    (by decide +kernel)

theorem full_entry_05_62 :
    IntegerResidualGenerated.H0.EntryIdentity 5 62 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 5 62
    1887770547152490 6658945601022 984645787378
    (full_gram_row05_query 62) (full_residual_row05_query 62)
    complete_dot_05_62 (by decide +kernel)

theorem complete_dot_05_63 :
    (∑ k, IntegerResidualGenerated.H0.cnum 5 k * IntegerResidualGenerated.H0.cnum 63 k) = 984645787378 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 5 63
    fullFactorRow05 fullFactorRow63 full_factor_row05_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_05_63 :
    IntegerResidualGenerated.H0.EntryIdentity 5 63 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 5 63
    1887770547152490 6658945601022 984645787378
    (full_gram_row05_query 63) (full_residual_row05_query 63)
    complete_dot_05_63 (by decide +kernel)

theorem complete_dot_05_64 :
    (∑ k, IntegerResidualGenerated.H0.cnum 5 k * IntegerResidualGenerated.H0.cnum 64 k) = (-78723906572535) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 5 64
    fullFactorRow05 fullFactorRow64 full_factor_row05_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_05_64 :
    IntegerResidualGenerated.H0.EntryIdentity 5 64 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 5 64
    (-150929568841545780) (-16436775105465) (-78723906572535)
    (full_gram_row05_query 64) (full_residual_row05_query 64)
    complete_dot_05_64 (by decide +kernel)

theorem complete_dot_05_65 :
    (∑ k, IntegerResidualGenerated.H0.cnum 5 k * IntegerResidualGenerated.H0.cnum 65 k) = (-78723906572535) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 5 65
    fullFactorRow05 factorRow65 full_factor_row05_query factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_05_65 :
    IntegerResidualGenerated.H0.EntryIdentity 5 65 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 5 65
    (-150929568841545780) (-16436775105465) (-78723906572535)
    (full_gram_row05_query 65) (full_residual_row05_query 65)
    complete_dot_05_65 (by decide +kernel)

theorem complete_dot_05_66 :
    (∑ k, IntegerResidualGenerated.H0.cnum 5 k * IntegerResidualGenerated.H0.cnum 66 k) = (-78723906572535) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 5 66
    fullFactorRow05 factorRow66 full_factor_row05_query factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_05_66 :
    IntegerResidualGenerated.H0.EntryIdentity 5 66 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 5 66
    (-150929568841545780) (-16436775105465) (-78723906572535)
    (full_gram_row05_query 66) (full_residual_row05_query 66)
    complete_dot_05_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
