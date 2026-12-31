/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Upper/Rows00/Row17Part01
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_entry_17_41 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Upper/Rows00/Row17Part01.full_entry_17_41
   digest: Exact full_entry_17_41 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row17
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row41
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row42
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row43
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row44
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row45
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row46
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row47
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row48
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row49
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row50
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row51
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row52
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Gram.Row17
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Residual.Row17
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Pilot

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_dot_17_41 :
    (∑ k, IntegerResidualGenerated.H0.cnum 17 k * IntegerResidualGenerated.H0.cnum 41 k) = (-78723919885529) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 17 41
    fullFactorRow17 fullFactorRow41 full_factor_row17_query full_factor_row41_query).trans
    (by decide +kernel)

theorem full_entry_17_41 :
    IntegerResidualGenerated.H0.EntryIdentity 17 41 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 17 41
    (-150929568841545780) 9086910304329 (-78723919885529)
    (full_gram_row17_query 41) (full_residual_row17_query 41)
    complete_dot_17_41 (by decide +kernel)

theorem complete_dot_17_42 :
    (∑ k, IntegerResidualGenerated.H0.cnum 17 k * IntegerResidualGenerated.H0.cnum 42 k) = (-78723917368856) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 17 42
    fullFactorRow17 fullFactorRow42 full_factor_row17_query full_factor_row42_query).trans
    (by decide +kernel)

theorem full_entry_17_42 :
    IntegerResidualGenerated.H0.EntryIdentity 17 42 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 17 42
    (-150929568841545780) 4261942312056 (-78723917368856)
    (full_gram_row17_query 42) (full_residual_row17_query 42)
    complete_dot_17_42 (by decide +kernel)

theorem complete_dot_17_43 :
    (∑ k, IntegerResidualGenerated.H0.cnum 17 k * IntegerResidualGenerated.H0.cnum 43 k) = (-78723917482237) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 17 43
    fullFactorRow17 fullFactorRow43 full_factor_row17_query full_factor_row43_query).trans
    (by decide +kernel)

theorem full_entry_17_43 :
    IntegerResidualGenerated.H0.EntryIdentity 17 43 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 17 43
    (-150929568841545780) 4479316478637 (-78723917482237)
    (full_gram_row17_query 43) (full_residual_row17_query 43)
    complete_dot_17_43 (by decide +kernel)

theorem complete_dot_17_44 :
    (∑ k, IntegerResidualGenerated.H0.cnum 17 k * IntegerResidualGenerated.H0.cnum 44 k) = (-45535415068701) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 17 44
    fullFactorRow17 fullFactorRow44 full_factor_row17_query full_factor_row44_query).trans
    (by decide +kernel)

theorem full_entry_17_44 :
    IntegerResidualGenerated.H0.EntryIdentity 17 44 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 17 44
    (-87300526805747190) 16499381435901 (-45535415068701)
    (full_gram_row17_query 44) (full_residual_row17_query 44)
    complete_dot_17_44 (by decide +kernel)

theorem complete_dot_17_45 :
    (∑ k, IntegerResidualGenerated.H0.cnum 17 k * IntegerResidualGenerated.H0.cnum 45 k) = 984658527304 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 17 45
    fullFactorRow17 fullFactorRow45 full_factor_row17_query full_factor_row45_query).trans
    (by decide +kernel)

theorem full_entry_17_45 :
    IntegerResidualGenerated.H0.EntryIdentity 17 45 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 17 45
    1887770547152490 (-17766053266104) 984658527304
    (full_gram_row17_query 45) (full_residual_row17_query 45)
    complete_dot_17_45 (by decide +kernel)

theorem complete_dot_17_46 :
    (∑ k, IntegerResidualGenerated.H0.cnum 17 k * IntegerResidualGenerated.H0.cnum 46 k) = 984658527304 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 17 46
    fullFactorRow17 fullFactorRow46 full_factor_row17_query full_factor_row46_query).trans
    (by decide +kernel)

theorem full_entry_17_46 :
    IntegerResidualGenerated.H0.EntryIdentity 17 46 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 17 46
    1887770547152490 (-17766053266104) 984658527304
    (full_gram_row17_query 46) (full_residual_row17_query 46)
    complete_dot_17_46 (by decide +kernel)

theorem complete_dot_17_47 :
    (∑ k, IntegerResidualGenerated.H0.cnum 17 k * IntegerResidualGenerated.H0.cnum 47 k) = (-94683529252056) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 17 47
    fullFactorRow17 fullFactorRow47 full_factor_row17_query full_factor_row47_query).trans
    (by decide +kernel)

theorem full_entry_17_47 :
    IntegerResidualGenerated.H0.EntryIdentity 17 47 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 17 47
    (-181527332438635040) 24526935975256 (-94683529252056)
    (full_gram_row17_query 47) (full_residual_row17_query 47)
    complete_dot_17_47 (by decide +kernel)

theorem complete_dot_17_48 :
    (∑ k, IntegerResidualGenerated.H0.cnum 17 k * IntegerResidualGenerated.H0.cnum 48 k) = (-45535410707475) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 17 48
    fullFactorRow17 fullFactorRow48 full_factor_row17_query full_factor_row48_query).trans
    (by decide +kernel)

theorem full_entry_17_48 :
    IntegerResidualGenerated.H0.EntryIdentity 17 48 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 17 48
    (-87300526805747190) 8138034587475 (-45535410707475)
    (full_gram_row17_query 48) (full_residual_row17_query 48)
    complete_dot_17_48 (by decide +kernel)

theorem complete_dot_17_49 :
    (∑ k, IntegerResidualGenerated.H0.cnum 17 k * IntegerResidualGenerated.H0.cnum 49 k) = 984645243329 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 17 49
    fullFactorRow17 fullFactorRow49 full_factor_row17_query full_factor_row49_query).trans
    (by decide +kernel)

theorem full_entry_17_49 :
    IntegerResidualGenerated.H0.EntryIdentity 17 49 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 17 49
    1887770547152490 7701996887871 984645243329
    (full_gram_row17_query 49) (full_residual_row17_query 49)
    complete_dot_17_49 (by decide +kernel)

theorem complete_dot_17_50 :
    (∑ k, IntegerResidualGenerated.H0.cnum 17 k * IntegerResidualGenerated.H0.cnum 50 k) = 984649962793 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 17 50
    fullFactorRow17 fullFactorRow50 full_factor_row17_query full_factor_row50_query).trans
    (by decide +kernel)

theorem full_entry_17_50 :
    IntegerResidualGenerated.H0.EntryIdentity 17 50 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 17 50
    1887770547152490 (-1346164212393) 984649962793
    (full_gram_row17_query 50) (full_residual_row17_query 50)
    complete_dot_17_50 (by decide +kernel)

theorem complete_dot_17_51 :
    (∑ k, IntegerResidualGenerated.H0.cnum 17 k * IntegerResidualGenerated.H0.cnum 51 k) = (-78723919885529) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 17 51
    fullFactorRow17 fullFactorRow51 full_factor_row17_query full_factor_row51_query).trans
    (by decide +kernel)

theorem full_entry_17_51 :
    IntegerResidualGenerated.H0.EntryIdentity 17 51 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 17 51
    (-150929568841545780) 9086910304329 (-78723919885529)
    (full_gram_row17_query 51) (full_residual_row17_query 51)
    complete_dot_17_51 (by decide +kernel)

theorem complete_dot_17_52 :
    (∑ k, IntegerResidualGenerated.H0.cnum 17 k * IntegerResidualGenerated.H0.cnum 52 k) = (-78723917368856) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 17 52
    fullFactorRow17 fullFactorRow52 full_factor_row17_query full_factor_row52_query).trans
    (by decide +kernel)

theorem full_entry_17_52 :
    IntegerResidualGenerated.H0.EntryIdentity 17 52 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 17 52
    (-150929568841545780) 4261942312056 (-78723917368856)
    (full_gram_row17_query 52) (full_residual_row17_query 52)
    complete_dot_17_52 (by decide +kernel)

theorem complete_dot_17_53 :
    (∑ k, IntegerResidualGenerated.H0.cnum 17 k * IntegerResidualGenerated.H0.cnum 53 k) = (-78723917482237) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 17 53
    fullFactorRow17 fullFactorRow53 full_factor_row17_query full_factor_row53_query).trans
    (by decide +kernel)

theorem full_entry_17_53 :
    IntegerResidualGenerated.H0.EntryIdentity 17 53 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 17 53
    (-150929568841545780) 4479316478637 (-78723917482237)
    (full_gram_row17_query 53) (full_residual_row17_query 53)
    complete_dot_17_53 (by decide +kernel)

theorem complete_dot_17_54 :
    (∑ k, IntegerResidualGenerated.H0.cnum 17 k * IntegerResidualGenerated.H0.cnum 54 k) = (-45535415068701) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 17 54
    fullFactorRow17 fullFactorRow54 full_factor_row17_query full_factor_row54_query).trans
    (by decide +kernel)

theorem full_entry_17_54 :
    IntegerResidualGenerated.H0.EntryIdentity 17 54 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 17 54
    (-87300526805747190) 16499381435901 (-45535415068701)
    (full_gram_row17_query 54) (full_residual_row17_query 54)
    complete_dot_17_54 (by decide +kernel)

theorem complete_dot_17_55 :
    (∑ k, IntegerResidualGenerated.H0.cnum 17 k * IntegerResidualGenerated.H0.cnum 55 k) = 984658527304 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 17 55
    fullFactorRow17 fullFactorRow55 full_factor_row17_query full_factor_row55_query).trans
    (by decide +kernel)

theorem full_entry_17_55 :
    IntegerResidualGenerated.H0.EntryIdentity 17 55 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 17 55
    1887770547152490 (-17766053266104) 984658527304
    (full_gram_row17_query 55) (full_residual_row17_query 55)
    complete_dot_17_55 (by decide +kernel)

theorem complete_dot_17_56 :
    (∑ k, IntegerResidualGenerated.H0.cnum 17 k * IntegerResidualGenerated.H0.cnum 56 k) = 984658527304 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 17 56
    fullFactorRow17 fullFactorRow56 full_factor_row17_query full_factor_row56_query).trans
    (by decide +kernel)

theorem full_entry_17_56 :
    IntegerResidualGenerated.H0.EntryIdentity 17 56 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 17 56
    1887770547152490 (-17766053266104) 984658527304
    (full_gram_row17_query 56) (full_residual_row17_query 56)
    complete_dot_17_56 (by decide +kernel)

theorem complete_dot_17_57 :
    (∑ k, IntegerResidualGenerated.H0.cnum 17 k * IntegerResidualGenerated.H0.cnum 57 k) = (-94683529252056) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 17 57
    fullFactorRow17 fullFactorRow57 full_factor_row17_query full_factor_row57_query).trans
    (by decide +kernel)

theorem full_entry_17_57 :
    IntegerResidualGenerated.H0.EntryIdentity 17 57 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 17 57
    (-181527332438635040) 24526935975256 (-94683529252056)
    (full_gram_row17_query 57) (full_residual_row17_query 57)
    complete_dot_17_57 (by decide +kernel)

theorem complete_dot_17_58 :
    (∑ k, IntegerResidualGenerated.H0.cnum 17 k * IntegerResidualGenerated.H0.cnum 58 k) = (-45535410707475) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 17 58
    fullFactorRow17 fullFactorRow58 full_factor_row17_query full_factor_row58_query).trans
    (by decide +kernel)

theorem full_entry_17_58 :
    IntegerResidualGenerated.H0.EntryIdentity 17 58 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 17 58
    (-87300526805747190) 8138034587475 (-45535410707475)
    (full_gram_row17_query 58) (full_residual_row17_query 58)
    complete_dot_17_58 (by decide +kernel)

theorem complete_dot_17_59 :
    (∑ k, IntegerResidualGenerated.H0.cnum 17 k * IntegerResidualGenerated.H0.cnum 59 k) = 984645243329 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 17 59
    fullFactorRow17 fullFactorRow59 full_factor_row17_query full_factor_row59_query).trans
    (by decide +kernel)

theorem full_entry_17_59 :
    IntegerResidualGenerated.H0.EntryIdentity 17 59 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 17 59
    1887770547152490 7701996887871 984645243329
    (full_gram_row17_query 59) (full_residual_row17_query 59)
    complete_dot_17_59 (by decide +kernel)

theorem complete_dot_17_60 :
    (∑ k, IntegerResidualGenerated.H0.cnum 17 k * IntegerResidualGenerated.H0.cnum 60 k) = 984649962793 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 17 60
    fullFactorRow17 fullFactorRow60 full_factor_row17_query full_factor_row60_query).trans
    (by decide +kernel)

theorem full_entry_17_60 :
    IntegerResidualGenerated.H0.EntryIdentity 17 60 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 17 60
    1887770547152490 (-1346164212393) 984649962793
    (full_gram_row17_query 60) (full_residual_row17_query 60)
    complete_dot_17_60 (by decide +kernel)

theorem complete_dot_17_61 :
    (∑ k, IntegerResidualGenerated.H0.cnum 17 k * IntegerResidualGenerated.H0.cnum 61 k) = (-78723919885529) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 17 61
    fullFactorRow17 fullFactorRow61 full_factor_row17_query full_factor_row61_query).trans
    (by decide +kernel)

theorem full_entry_17_61 :
    IntegerResidualGenerated.H0.EntryIdentity 17 61 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 17 61
    (-150929568841545780) 9086910304329 (-78723919885529)
    (full_gram_row17_query 61) (full_residual_row17_query 61)
    complete_dot_17_61 (by decide +kernel)

theorem complete_dot_17_62 :
    (∑ k, IntegerResidualGenerated.H0.cnum 17 k * IntegerResidualGenerated.H0.cnum 62 k) = (-78723917368856) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 17 62
    fullFactorRow17 fullFactorRow62 full_factor_row17_query full_factor_row62_query).trans
    (by decide +kernel)

theorem full_entry_17_62 :
    IntegerResidualGenerated.H0.EntryIdentity 17 62 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 17 62
    (-150929568841545780) 4261942312056 (-78723917368856)
    (full_gram_row17_query 62) (full_residual_row17_query 62)
    complete_dot_17_62 (by decide +kernel)

theorem complete_dot_17_63 :
    (∑ k, IntegerResidualGenerated.H0.cnum 17 k * IntegerResidualGenerated.H0.cnum 63 k) = (-78723917482237) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 17 63
    fullFactorRow17 fullFactorRow63 full_factor_row17_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_17_63 :
    IntegerResidualGenerated.H0.EntryIdentity 17 63 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 17 63
    (-150929568841545780) 4479316478637 (-78723917482237)
    (full_gram_row17_query 63) (full_residual_row17_query 63)
    complete_dot_17_63 (by decide +kernel)

theorem complete_dot_17_64 :
    (∑ k, IntegerResidualGenerated.H0.cnum 17 k * IntegerResidualGenerated.H0.cnum 64 k) = (-45535415068701) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 17 64
    fullFactorRow17 fullFactorRow64 full_factor_row17_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_17_64 :
    IntegerResidualGenerated.H0.EntryIdentity 17 64 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 17 64
    (-87300526805747190) 16499381435901 (-45535415068701)
    (full_gram_row17_query 64) (full_residual_row17_query 64)
    complete_dot_17_64 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
