/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows00/Row22Part01
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows00/Row22Part01.PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.complete_dot_22_46
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row22
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row46
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row47
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row48
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row49
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row50
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row51
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row52
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row53
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row54
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row55
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row56
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row57
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row58
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row59
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row60
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row61
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row62
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row63
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row64
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Gram.Row22
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Residual.Row22
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow66
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Pilot
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row66

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_dot_22_46 :
    (∑ k, IntegerResidualGenerated.H0.cnum 22 k * IntegerResidualGenerated.H0.cnum 46 k) = 984645068151 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 22 46
    fullFactorRow22 fullFactorRow46 full_factor_row22_query full_factor_row46_query).trans
    (by decide +kernel)

theorem full_entry_22_46 :
    IntegerResidualGenerated.H0.EntryIdentity 22 46 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 22 46
    1887770547152490 8037848324649 984645068151
    (full_gram_row22_query 46) (full_residual_row22_query 46)
    complete_dot_22_46 (by decide +kernel)

theorem complete_dot_22_47 :
    (∑ k, IntegerResidualGenerated.H0.cnum 22 k * IntegerResidualGenerated.H0.cnum 47 k) = (-94683526341172) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 22 47
    fullFactorRow22 fullFactorRow47 full_factor_row22_query full_factor_row47_query).trans
    (by decide +kernel)

theorem full_entry_22_47 :
    IntegerResidualGenerated.H0.EntryIdentity 22 47 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 22 47
    (-181527332438635040) 18946186259572 (-94683526341172)
    (full_gram_row22_query 47) (full_residual_row22_query 47)
    complete_dot_22_47 (by decide +kernel)

theorem complete_dot_22_48 :
    (∑ k, IntegerResidualGenerated.H0.cnum 22 k * IntegerResidualGenerated.H0.cnum 48 k) = (-78723911048998) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 22 48
    fullFactorRow22 fullFactorRow48 full_factor_row22_query full_factor_row48_query).trans
    (by decide +kernel)

theorem full_entry_22_48 :
    IntegerResidualGenerated.H0.EntryIdentity 22 48 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 22 48
    (-150929568841545780) (-7854495765402) (-78723911048998)
    (full_gram_row22_query 48) (full_residual_row22_query 48)
    complete_dot_22_48 (by decide +kernel)

theorem complete_dot_22_49 :
    (∑ k, IntegerResidualGenerated.H0.cnum 22 k * IntegerResidualGenerated.H0.cnum 49 k) = (-78723911638016) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 22 49
    fullFactorRow22 fullFactorRow49 full_factor_row22_query full_factor_row49_query).trans
    (by decide +kernel)

theorem full_entry_22_49 :
    IntegerResidualGenerated.H0.EntryIdentity 22 49 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 22 49
    (-150929568841545780) (-6725229866784) (-78723911638016)
    (full_gram_row22_query 49) (full_residual_row22_query 49)
    complete_dot_22_49 (by decide +kernel)

theorem complete_dot_22_50 :
    (∑ k, IntegerResidualGenerated.H0.cnum 22 k * IntegerResidualGenerated.H0.cnum 50 k) = (-78723913072173) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 22 50
    fullFactorRow22 fullFactorRow50 full_factor_row22_query full_factor_row50_query).trans
    (by decide +kernel)

theorem full_entry_22_50 :
    IntegerResidualGenerated.H0.EntryIdentity 22 50 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 22 50
    (-150929568841545780) (-3975662632227) (-78723913072173)
    (full_gram_row22_query 50) (full_residual_row22_query 50)
    complete_dot_22_50 (by decide +kernel)

theorem complete_dot_22_51 :
    (∑ k, IntegerResidualGenerated.H0.cnum 22 k * IntegerResidualGenerated.H0.cnum 51 k) = 984646188548 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 22 51
    fullFactorRow22 fullFactorRow51 full_factor_row22_query full_factor_row51_query).trans
    (by decide +kernel)

theorem full_entry_22_51 :
    IntegerResidualGenerated.H0.EntryIdentity 22 51 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 22 51
    1887770547152490 5889822075852 984646188548
    (full_gram_row22_query 51) (full_residual_row22_query 51)
    complete_dot_22_51 (by decide +kernel)

theorem complete_dot_22_52 :
    (∑ k, IntegerResidualGenerated.H0.cnum 22 k * IntegerResidualGenerated.H0.cnum 52 k) = 984646027744 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 22 52
    fullFactorRow22 fullFactorRow52 full_factor_row22_query full_factor_row52_query).trans
    (by decide +kernel)

theorem full_entry_22_52 :
    IntegerResidualGenerated.H0.EntryIdentity 22 52 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 22 52
    1887770547152490 6198115665456 984646027744
    (full_gram_row22_query 52) (full_residual_row22_query 52)
    complete_dot_22_52 (by decide +kernel)

theorem complete_dot_22_53 :
    (∑ k, IntegerResidualGenerated.H0.cnum 22 k * IntegerResidualGenerated.H0.cnum 53 k) = (-45535408066402) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 22 53
    fullFactorRow22 fullFactorRow53 full_factor_row22_query full_factor_row53_query).trans
    (by decide +kernel)

theorem full_entry_22_53 :
    IntegerResidualGenerated.H0.EntryIdentity 22 53 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 22 53
    (-87300526805747190) 3074566790802 (-45535408066402)
    (full_gram_row22_query 53) (full_residual_row22_query 53)
    complete_dot_22_53 (by decide +kernel)

theorem complete_dot_22_54 :
    (∑ k, IntegerResidualGenerated.H0.cnum 22 k * IntegerResidualGenerated.H0.cnum 54 k) = (-45535415074575) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 22 54
    fullFactorRow22 fullFactorRow54 full_factor_row22_query full_factor_row54_query).trans
    (by decide +kernel)

theorem full_entry_22_54 :
    IntegerResidualGenerated.H0.EntryIdentity 22 54 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 22 54
    (-87300526805747190) 16510643074575 (-45535415074575)
    (full_gram_row22_query 54) (full_residual_row22_query 54)
    complete_dot_22_54 (by decide +kernel)

theorem complete_dot_22_55 :
    (∑ k, IntegerResidualGenerated.H0.cnum 22 k * IntegerResidualGenerated.H0.cnum 55 k) = 984645068151 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 22 55
    fullFactorRow22 fullFactorRow55 full_factor_row22_query full_factor_row55_query).trans
    (by decide +kernel)

theorem full_entry_22_55 :
    IntegerResidualGenerated.H0.EntryIdentity 22 55 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 22 55
    1887770547152490 8037848324649 984645068151
    (full_gram_row22_query 55) (full_residual_row22_query 55)
    complete_dot_22_55 (by decide +kernel)

theorem complete_dot_22_56 :
    (∑ k, IntegerResidualGenerated.H0.cnum 22 k * IntegerResidualGenerated.H0.cnum 56 k) = 984645068151 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 22 56
    fullFactorRow22 fullFactorRow56 full_factor_row22_query full_factor_row56_query).trans
    (by decide +kernel)

theorem full_entry_22_56 :
    IntegerResidualGenerated.H0.EntryIdentity 22 56 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 22 56
    1887770547152490 8037848324649 984645068151
    (full_gram_row22_query 56) (full_residual_row22_query 56)
    complete_dot_22_56 (by decide +kernel)

theorem complete_dot_22_57 :
    (∑ k, IntegerResidualGenerated.H0.cnum 22 k * IntegerResidualGenerated.H0.cnum 57 k) = (-94683526341172) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 22 57
    fullFactorRow22 fullFactorRow57 full_factor_row22_query full_factor_row57_query).trans
    (by decide +kernel)

theorem full_entry_22_57 :
    IntegerResidualGenerated.H0.EntryIdentity 22 57 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 22 57
    (-181527332438635040) 18946186259572 (-94683526341172)
    (full_gram_row22_query 57) (full_residual_row22_query 57)
    complete_dot_22_57 (by decide +kernel)

theorem complete_dot_22_58 :
    (∑ k, IntegerResidualGenerated.H0.cnum 22 k * IntegerResidualGenerated.H0.cnum 58 k) = (-78723911048998) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 22 58
    fullFactorRow22 fullFactorRow58 full_factor_row22_query full_factor_row58_query).trans
    (by decide +kernel)

theorem full_entry_22_58 :
    IntegerResidualGenerated.H0.EntryIdentity 22 58 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 22 58
    (-150929568841545780) (-7854495765402) (-78723911048998)
    (full_gram_row22_query 58) (full_residual_row22_query 58)
    complete_dot_22_58 (by decide +kernel)

theorem complete_dot_22_59 :
    (∑ k, IntegerResidualGenerated.H0.cnum 22 k * IntegerResidualGenerated.H0.cnum 59 k) = (-78723911638016) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 22 59
    fullFactorRow22 fullFactorRow59 full_factor_row22_query full_factor_row59_query).trans
    (by decide +kernel)

theorem full_entry_22_59 :
    IntegerResidualGenerated.H0.EntryIdentity 22 59 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 22 59
    (-150929568841545780) (-6725229866784) (-78723911638016)
    (full_gram_row22_query 59) (full_residual_row22_query 59)
    complete_dot_22_59 (by decide +kernel)

theorem complete_dot_22_60 :
    (∑ k, IntegerResidualGenerated.H0.cnum 22 k * IntegerResidualGenerated.H0.cnum 60 k) = (-78723913072173) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 22 60
    fullFactorRow22 fullFactorRow60 full_factor_row22_query full_factor_row60_query).trans
    (by decide +kernel)

theorem full_entry_22_60 :
    IntegerResidualGenerated.H0.EntryIdentity 22 60 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 22 60
    (-150929568841545780) (-3975662632227) (-78723913072173)
    (full_gram_row22_query 60) (full_residual_row22_query 60)
    complete_dot_22_60 (by decide +kernel)

theorem complete_dot_22_61 :
    (∑ k, IntegerResidualGenerated.H0.cnum 22 k * IntegerResidualGenerated.H0.cnum 61 k) = 984646188548 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 22 61
    fullFactorRow22 fullFactorRow61 full_factor_row22_query full_factor_row61_query).trans
    (by decide +kernel)

theorem full_entry_22_61 :
    IntegerResidualGenerated.H0.EntryIdentity 22 61 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 22 61
    1887770547152490 5889822075852 984646188548
    (full_gram_row22_query 61) (full_residual_row22_query 61)
    complete_dot_22_61 (by decide +kernel)

theorem complete_dot_22_62 :
    (∑ k, IntegerResidualGenerated.H0.cnum 22 k * IntegerResidualGenerated.H0.cnum 62 k) = 984646027744 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 22 62
    fullFactorRow22 fullFactorRow62 full_factor_row22_query full_factor_row62_query).trans
    (by decide +kernel)

theorem full_entry_22_62 :
    IntegerResidualGenerated.H0.EntryIdentity 22 62 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 22 62
    1887770547152490 6198115665456 984646027744
    (full_gram_row22_query 62) (full_residual_row22_query 62)
    complete_dot_22_62 (by decide +kernel)

theorem complete_dot_22_63 :
    (∑ k, IntegerResidualGenerated.H0.cnum 22 k * IntegerResidualGenerated.H0.cnum 63 k) = (-45535408066402) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 22 63
    fullFactorRow22 fullFactorRow63 full_factor_row22_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_22_63 :
    IntegerResidualGenerated.H0.EntryIdentity 22 63 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 22 63
    (-87300526805747190) 3074566790802 (-45535408066402)
    (full_gram_row22_query 63) (full_residual_row22_query 63)
    complete_dot_22_63 (by decide +kernel)

theorem complete_dot_22_64 :
    (∑ k, IntegerResidualGenerated.H0.cnum 22 k * IntegerResidualGenerated.H0.cnum 64 k) = (-45535415074575) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 22 64
    fullFactorRow22 fullFactorRow64 full_factor_row22_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_22_64 :
    IntegerResidualGenerated.H0.EntryIdentity 22 64 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 22 64
    (-87300526805747190) 16510643074575 (-45535415074575)
    (full_gram_row22_query 64) (full_residual_row22_query 64)
    complete_dot_22_64 (by decide +kernel)

theorem complete_dot_22_65 :
    (∑ k, IntegerResidualGenerated.H0.cnum 22 k * IntegerResidualGenerated.H0.cnum 65 k) = 984645068151 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 22 65
    fullFactorRow22 factorRow65 full_factor_row22_query factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_22_65 :
    IntegerResidualGenerated.H0.EntryIdentity 22 65 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 22 65
    1887770547152490 8037848324649 984645068151
    (full_gram_row22_query 65) (full_residual_row22_query 65)
    complete_dot_22_65 (by decide +kernel)

theorem complete_dot_22_66 :
    (∑ k, IntegerResidualGenerated.H0.cnum 22 k * IntegerResidualGenerated.H0.cnum 66 k) = 984645068151 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 22 66
    fullFactorRow22 factorRow66 full_factor_row22_query factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_22_66 :
    IntegerResidualGenerated.H0.EntryIdentity 22 66 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 22 66
    1887770547152490 8037848324649 984645068151
    (full_gram_row22_query 66) (full_residual_row22_query 66)
    complete_dot_22_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_22_46 :
    (∑ k, IntegerResidualGenerated.K0.cnum 22 k * IntegerResidualGenerated.K0.cnum 46 k) = 23843232222242 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 22 46
    fullFactorRow22 fullFactorRow46 full_factor_row22_query full_factor_row46_query).trans
    (by decide +kernel)

theorem full_entry_22_46 :
    IntegerResidualGenerated.K0.EntryIdentity 22 46 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 22 46
    172142765725633560 41494760768934 23843232222242
    (full_gram_row22_query 46) (full_residual_row22_query 46)
    complete_dot_22_46 (by decide +kernel)

theorem complete_dot_22_47 :
    (∑ k, IntegerResidualGenerated.K0.cnum 22 k * IntegerResidualGenerated.K0.cnum 47 k) = (-88279387333494) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 22 47
    fullFactorRow22 fullFactorRow47 full_factor_row22_query full_factor_row47_query).trans
    (by decide +kernel)

theorem full_entry_22_47 :
    IntegerResidualGenerated.K0.EntryIdentity 22 47 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 22 47
    (-637357154710120020) (-17583218043138) (-88279387333494)
    (full_gram_row22_query 47) (full_residual_row22_query 47)
    complete_dot_22_47 (by decide +kernel)

theorem complete_dot_22_48 :
    (∑ k, IntegerResidualGenerated.K0.cnum 22 k * IntegerResidualGenerated.K0.cnum 48 k) = 57589054332833 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 22 48
    fullFactorRow22 fullFactorRow48 full_factor_row22_query full_factor_row48_query).trans
    (by decide +kernel)

theorem full_entry_22_48 :
    IntegerResidualGenerated.K0.EntryIdentity 22 48 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 22 48
    415779953383582884 53815862177091 57589054332833
    (full_gram_row22_query 48) (full_residual_row22_query 48)
    complete_dot_22_48 (by decide +kernel)

theorem complete_dot_22_49 :
    (∑ k, IntegerResidualGenerated.K0.cnum 22 k * IntegerResidualGenerated.K0.cnum 49 k) = 57589052499962 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 22 49
    fullFactorRow22 fullFactorRow49 full_factor_row22_query full_factor_row49_query).trans
    (by decide +kernel)

theorem full_entry_22_49 :
    IntegerResidualGenerated.K0.EntryIdentity 22 49 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 22 49
    415779953383582884 67048774735374 57589052499962
    (full_gram_row22_query 49) (full_residual_row22_query 49)
    complete_dot_22_49 (by decide +kernel)

theorem complete_dot_22_50 :
    (∑ k, IntegerResidualGenerated.K0.cnum 22 k * IntegerResidualGenerated.K0.cnum 50 k) = 57589053849159 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 22 50
    fullFactorRow22 fullFactorRow50 full_factor_row22_query full_factor_row50_query).trans
    (by decide +kernel)

theorem full_entry_22_50 :
    IntegerResidualGenerated.K0.EntryIdentity 22 50 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 22 50
    415779953383582884 57307878663093 57589053849159
    (full_gram_row22_query 50) (full_residual_row22_query 50)
    complete_dot_22_50 (by decide +kernel)

theorem complete_dot_22_51 :
    (∑ k, IntegerResidualGenerated.K0.cnum 22 k * IntegerResidualGenerated.K0.cnum 51 k) = 23843236324853 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 22 51
    fullFactorRow22 fullFactorRow51 full_factor_row22_query full_factor_row51_query).trans
    (by decide +kernel)

theorem full_entry_22_51 :
    IntegerResidualGenerated.K0.EntryIdentity 22 51 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 22 51
    172142765725633560 11874840641631 23843236324853
    (full_gram_row22_query 51) (full_residual_row22_query 51)
    complete_dot_22_51 (by decide +kernel)

theorem complete_dot_22_52 :
    (∑ k, IntegerResidualGenerated.K0.cnum 22 k * IntegerResidualGenerated.K0.cnum 52 k) = 23843234447491 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 22 52
    fullFactorRow22 fullFactorRow52 full_factor_row22_query full_factor_row52_query).trans
    (by decide +kernel)

theorem full_entry_22_52 :
    IntegerResidualGenerated.K0.EntryIdentity 22 52 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 22 52
    172142765725633560 25428968120457 23843234447491
    (full_gram_row22_query 52) (full_residual_row22_query 52)
    complete_dot_22_52 (by decide +kernel)

theorem complete_dot_22_53 :
    (∑ k, IntegerResidualGenerated.K0.cnum 22 k * IntegerResidualGenerated.K0.cnum 53 k) = 17551925989854 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 22 53
    fullFactorRow22 fullFactorRow53 full_factor_row22_query full_factor_row53_query).trans
    (by decide +kernel)

theorem full_entry_22_53 :
    IntegerResidualGenerated.K0.EntryIdentity 22 53 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 22 53
    126720950987036340 29627490156858 17551925989854
    (full_gram_row22_query 53) (full_residual_row22_query 53)
    complete_dot_22_53 (by decide +kernel)

theorem complete_dot_22_54 :
    (∑ k, IntegerResidualGenerated.K0.cnum 22 k * IntegerResidualGenerated.K0.cnum 54 k) = 17551925724427 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 22 54
    fullFactorRow22 fullFactorRow54 full_factor_row22_query full_factor_row54_query).trans
    (by decide +kernel)

theorem full_entry_22_54 :
    IntegerResidualGenerated.K0.EntryIdentity 22 54 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 22 54
    126720950987036340 31543812844929 17551925724427
    (full_gram_row22_query 54) (full_residual_row22_query 54)
    complete_dot_22_54 (by decide +kernel)

theorem complete_dot_22_55 :
    (∑ k, IntegerResidualGenerated.K0.cnum 22 k * IntegerResidualGenerated.K0.cnum 55 k) = 23843232222242 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 22 55
    fullFactorRow22 fullFactorRow55 full_factor_row22_query full_factor_row55_query).trans
    (by decide +kernel)

theorem full_entry_22_55 :
    IntegerResidualGenerated.K0.EntryIdentity 22 55 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 22 55
    172142765725633560 41494760768934 23843232222242
    (full_gram_row22_query 55) (full_residual_row22_query 55)
    complete_dot_22_55 (by decide +kernel)

theorem complete_dot_22_56 :
    (∑ k, IntegerResidualGenerated.K0.cnum 22 k * IntegerResidualGenerated.K0.cnum 56 k) = 23843232222242 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 22 56
    fullFactorRow22 fullFactorRow56 full_factor_row22_query full_factor_row56_query).trans
    (by decide +kernel)

theorem full_entry_22_56 :
    IntegerResidualGenerated.K0.EntryIdentity 22 56 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 22 56
    172142765725633560 41494760768934 23843232222242
    (full_gram_row22_query 56) (full_residual_row22_query 56)
    complete_dot_22_56 (by decide +kernel)

theorem complete_dot_22_57 :
    (∑ k, IntegerResidualGenerated.K0.cnum 22 k * IntegerResidualGenerated.K0.cnum 57 k) = (-88279387333494) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 22 57
    fullFactorRow22 fullFactorRow57 full_factor_row22_query full_factor_row57_query).trans
    (by decide +kernel)

theorem full_entry_22_57 :
    IntegerResidualGenerated.K0.EntryIdentity 22 57 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 22 57
    (-637357154710120020) (-17583218043138) (-88279387333494)
    (full_gram_row22_query 57) (full_residual_row22_query 57)
    complete_dot_22_57 (by decide +kernel)

theorem complete_dot_22_58 :
    (∑ k, IntegerResidualGenerated.K0.cnum 22 k * IntegerResidualGenerated.K0.cnum 58 k) = 57589054332833 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 22 58
    fullFactorRow22 fullFactorRow58 full_factor_row22_query full_factor_row58_query).trans
    (by decide +kernel)

theorem full_entry_22_58 :
    IntegerResidualGenerated.K0.EntryIdentity 22 58 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 22 58
    415779953383582884 53815862177091 57589054332833
    (full_gram_row22_query 58) (full_residual_row22_query 58)
    complete_dot_22_58 (by decide +kernel)

theorem complete_dot_22_59 :
    (∑ k, IntegerResidualGenerated.K0.cnum 22 k * IntegerResidualGenerated.K0.cnum 59 k) = 57589052499962 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 22 59
    fullFactorRow22 fullFactorRow59 full_factor_row22_query full_factor_row59_query).trans
    (by decide +kernel)

theorem full_entry_22_59 :
    IntegerResidualGenerated.K0.EntryIdentity 22 59 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 22 59
    415779953383582884 67048774735374 57589052499962
    (full_gram_row22_query 59) (full_residual_row22_query 59)
    complete_dot_22_59 (by decide +kernel)

theorem complete_dot_22_60 :
    (∑ k, IntegerResidualGenerated.K0.cnum 22 k * IntegerResidualGenerated.K0.cnum 60 k) = 57589053849159 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 22 60
    fullFactorRow22 fullFactorRow60 full_factor_row22_query full_factor_row60_query).trans
    (by decide +kernel)

theorem full_entry_22_60 :
    IntegerResidualGenerated.K0.EntryIdentity 22 60 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 22 60
    415779953383582884 57307878663093 57589053849159
    (full_gram_row22_query 60) (full_residual_row22_query 60)
    complete_dot_22_60 (by decide +kernel)

theorem complete_dot_22_61 :
    (∑ k, IntegerResidualGenerated.K0.cnum 22 k * IntegerResidualGenerated.K0.cnum 61 k) = 23843236324853 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 22 61
    fullFactorRow22 fullFactorRow61 full_factor_row22_query full_factor_row61_query).trans
    (by decide +kernel)

theorem full_entry_22_61 :
    IntegerResidualGenerated.K0.EntryIdentity 22 61 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 22 61
    172142765725633560 11874840641631 23843236324853
    (full_gram_row22_query 61) (full_residual_row22_query 61)
    complete_dot_22_61 (by decide +kernel)

theorem complete_dot_22_62 :
    (∑ k, IntegerResidualGenerated.K0.cnum 22 k * IntegerResidualGenerated.K0.cnum 62 k) = 23843234447491 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 22 62
    fullFactorRow22 fullFactorRow62 full_factor_row22_query full_factor_row62_query).trans
    (by decide +kernel)

theorem full_entry_22_62 :
    IntegerResidualGenerated.K0.EntryIdentity 22 62 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 22 62
    172142765725633560 25428968120457 23843234447491
    (full_gram_row22_query 62) (full_residual_row22_query 62)
    complete_dot_22_62 (by decide +kernel)

theorem complete_dot_22_63 :
    (∑ k, IntegerResidualGenerated.K0.cnum 22 k * IntegerResidualGenerated.K0.cnum 63 k) = 17551925989854 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 22 63
    fullFactorRow22 fullFactorRow63 full_factor_row22_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_22_63 :
    IntegerResidualGenerated.K0.EntryIdentity 22 63 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 22 63
    126720950987036340 29627490156858 17551925989854
    (full_gram_row22_query 63) (full_residual_row22_query 63)
    complete_dot_22_63 (by decide +kernel)

theorem complete_dot_22_64 :
    (∑ k, IntegerResidualGenerated.K0.cnum 22 k * IntegerResidualGenerated.K0.cnum 64 k) = 17551925724427 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 22 64
    fullFactorRow22 fullFactorRow64 full_factor_row22_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_22_64 :
    IntegerResidualGenerated.K0.EntryIdentity 22 64 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 22 64
    126720950987036340 31543812844929 17551925724427
    (full_gram_row22_query 64) (full_residual_row22_query 64)
    complete_dot_22_64 (by decide +kernel)

theorem complete_dot_22_65 :
    (∑ k, IntegerResidualGenerated.K0.cnum 22 k * IntegerResidualGenerated.K0.cnum 65 k) = 23843232222242 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 22 65
    fullFactorRow22 fullFactorRow65 full_factor_row22_query full_factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_22_65 :
    IntegerResidualGenerated.K0.EntryIdentity 22 65 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 22 65
    172142765725633560 41494760768934 23843232222242
    (full_gram_row22_query 65) (full_residual_row22_query 65)
    complete_dot_22_65 (by decide +kernel)

theorem complete_dot_22_66 :
    (∑ k, IntegerResidualGenerated.K0.cnum 22 k * IntegerResidualGenerated.K0.cnum 66 k) = 23843232222242 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 22 66
    fullFactorRow22 fullFactorRow66 full_factor_row22_query full_factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_22_66 :
    IntegerResidualGenerated.K0.EntryIdentity 22 66 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 22 66
    172142765725633560 41494760768934 23843232222242
    (full_gram_row22_query 66) (full_residual_row22_query 66)
    complete_dot_22_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
