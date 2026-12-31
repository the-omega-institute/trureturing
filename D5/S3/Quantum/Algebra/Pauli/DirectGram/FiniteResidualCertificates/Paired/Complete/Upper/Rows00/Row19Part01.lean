/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows00/Row19Part01
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows00/Row19Part01.PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.complete_dot_19_43
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row19
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row43
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row44
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row45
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Gram.Row19
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Residual.Row19
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow66
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Pilot
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row66

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_dot_19_43 :
    (∑ k, IntegerResidualGenerated.H0.cnum 19 k * IntegerResidualGenerated.H0.cnum 43 k) = (-78723916226463) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 19 43
    fullFactorRow19 fullFactorRow43 full_factor_row19_query full_factor_row43_query).trans
    (by decide +kernel)

theorem full_entry_19_43 :
    IntegerResidualGenerated.H0.EntryIdentity 19 43 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 19 43
    (-150929568841545780) 2071745310063 (-78723916226463)
    (full_gram_row19_query 43) (full_residual_row19_query 43)
    complete_dot_19_43 (by decide +kernel)

theorem complete_dot_19_44 :
    (∑ k, IntegerResidualGenerated.H0.cnum 19 k * IntegerResidualGenerated.H0.cnum 44 k) = (-45535407133334) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 19 44
    fullFactorRow19 fullFactorRow44 full_factor_row19_query full_factor_row44_query).trans
    (by decide +kernel)

theorem full_entry_19_44 :
    IntegerResidualGenerated.H0.EntryIdentity 19 44 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 19 44
    (-87300526805747190) 1285687888134 (-45535407133334)
    (full_gram_row19_query 44) (full_residual_row19_query 44)
    complete_dot_19_44 (by decide +kernel)

theorem complete_dot_19_45 :
    (∑ k, IntegerResidualGenerated.H0.cnum 19 k * IntegerResidualGenerated.H0.cnum 45 k) = 984656278413 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 19 45
    fullFactorRow19 fullFactorRow45 full_factor_row19_query full_factor_row45_query).trans
    (by decide +kernel)

theorem full_entry_19_45 :
    IntegerResidualGenerated.H0.EntryIdentity 19 45 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 19 45
    1887770547152490 (-13454477192013) 984656278413
    (full_gram_row19_query 45) (full_residual_row19_query 45)
    complete_dot_19_45 (by decide +kernel)

theorem complete_dot_19_46 :
    (∑ k, IntegerResidualGenerated.H0.cnum 19 k * IntegerResidualGenerated.H0.cnum 46 k) = 984656278413 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 19 46
    fullFactorRow19 fullFactorRow46 full_factor_row19_query full_factor_row46_query).trans
    (by decide +kernel)

theorem full_entry_19_46 :
    IntegerResidualGenerated.H0.EntryIdentity 19 46 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 19 46
    1887770547152490 (-13454477192013) 984656278413
    (full_gram_row19_query 46) (full_residual_row19_query 46)
    complete_dot_19_46 (by decide +kernel)

theorem complete_dot_19_47 :
    (∑ k, IntegerResidualGenerated.H0.cnum 19 k * IntegerResidualGenerated.H0.cnum 47 k) = (-94683527434530) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 19 47
    fullFactorRow19 fullFactorRow47 full_factor_row19_query full_factor_row47_query).trans
    (by decide +kernel)

theorem full_entry_19_47 :
    IntegerResidualGenerated.H0.EntryIdentity 19 47 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 19 47
    (-181527332438635040) 21042373310530 (-94683527434530)
    (full_gram_row19_query 47) (full_residual_row19_query 47)
    complete_dot_19_47 (by decide +kernel)

theorem complete_dot_19_48 :
    (∑ k, IntegerResidualGenerated.H0.cnum 19 k * IntegerResidualGenerated.H0.cnum 48 k) = 984638261872 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 19 48
    fullFactorRow19 fullFactorRow48 full_factor_row19_query full_factor_row48_query).trans
    (by decide +kernel)

theorem full_entry_19_48 :
    IntegerResidualGenerated.H0.EntryIdentity 19 48 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 19 48
    1887770547152490 21086853229728 984638261872
    (full_gram_row19_query 48) (full_residual_row19_query 48)
    complete_dot_19_48 (by decide +kernel)

theorem complete_dot_19_49 :
    (∑ k, IntegerResidualGenerated.H0.cnum 19 k * IntegerResidualGenerated.H0.cnum 49 k) = 984652754607 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 19 49
    fullFactorRow19 fullFactorRow49 full_factor_row19_query full_factor_row49_query).trans
    (by decide +kernel)

theorem full_entry_19_49 :
    IntegerResidualGenerated.H0.EntryIdentity 19 49 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 19 49
    1887770547152490 (-6698632805007) 984652754607
    (full_gram_row19_query 49) (full_residual_row19_query 49)
    complete_dot_19_49 (by decide +kernel)

theorem complete_dot_19_50 :
    (∑ k, IntegerResidualGenerated.H0.cnum 19 k * IntegerResidualGenerated.H0.cnum 50 k) = (-45535408669223) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 19 50
    fullFactorRow19 fullFactorRow50 full_factor_row19_query full_factor_row50_query).trans
    (by decide +kernel)

theorem full_entry_19_50 :
    IntegerResidualGenerated.H0.EntryIdentity 19 50 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 19 50
    (-87300526805747190) 4230295814823 (-45535408669223)
    (full_gram_row19_query 50) (full_residual_row19_query 50)
    complete_dot_19_50 (by decide +kernel)

theorem complete_dot_19_51 :
    (∑ k, IntegerResidualGenerated.H0.cnum 19 k * IntegerResidualGenerated.H0.cnum 51 k) = (-78723917787497) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 19 51
    fullFactorRow19 fullFactorRow51 full_factor_row19_query full_factor_row51_query).trans
    (by decide +kernel)

theorem full_entry_19_51 :
    IntegerResidualGenerated.H0.EntryIdentity 19 51 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 19 51
    (-150929568841545780) 5064561255897 (-78723917787497)
    (full_gram_row19_query 51) (full_residual_row19_query 51)
    complete_dot_19_51 (by decide +kernel)

theorem complete_dot_19_52 :
    (∑ k, IntegerResidualGenerated.H0.cnum 19 k * IntegerResidualGenerated.H0.cnum 52 k) = (-78723917325341) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 19 52
    fullFactorRow19 fullFactorRow52 full_factor_row19_query full_factor_row52_query).trans
    (by decide +kernel)

theorem full_entry_19_52 :
    IntegerResidualGenerated.H0.EntryIdentity 19 52 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 19 52
    (-150929568841545780) 4178515310541 (-78723917325341)
    (full_gram_row19_query 52) (full_residual_row19_query 52)
    complete_dot_19_52 (by decide +kernel)

theorem complete_dot_19_53 :
    (∑ k, IntegerResidualGenerated.H0.cnum 19 k * IntegerResidualGenerated.H0.cnum 53 k) = (-78723916226463) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 19 53
    fullFactorRow19 fullFactorRow53 full_factor_row19_query full_factor_row53_query).trans
    (by decide +kernel)

theorem full_entry_19_53 :
    IntegerResidualGenerated.H0.EntryIdentity 19 53 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 19 53
    (-150929568841545780) 2071745310063 (-78723916226463)
    (full_gram_row19_query 53) (full_residual_row19_query 53)
    complete_dot_19_53 (by decide +kernel)

theorem complete_dot_19_54 :
    (∑ k, IntegerResidualGenerated.H0.cnum 19 k * IntegerResidualGenerated.H0.cnum 54 k) = (-45535407133334) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 19 54
    fullFactorRow19 fullFactorRow54 full_factor_row19_query full_factor_row54_query).trans
    (by decide +kernel)

theorem full_entry_19_54 :
    IntegerResidualGenerated.H0.EntryIdentity 19 54 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 19 54
    (-87300526805747190) 1285687888134 (-45535407133334)
    (full_gram_row19_query 54) (full_residual_row19_query 54)
    complete_dot_19_54 (by decide +kernel)

theorem complete_dot_19_55 :
    (∑ k, IntegerResidualGenerated.H0.cnum 19 k * IntegerResidualGenerated.H0.cnum 55 k) = 984656278413 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 19 55
    fullFactorRow19 fullFactorRow55 full_factor_row19_query full_factor_row55_query).trans
    (by decide +kernel)

theorem full_entry_19_55 :
    IntegerResidualGenerated.H0.EntryIdentity 19 55 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 19 55
    1887770547152490 (-13454477192013) 984656278413
    (full_gram_row19_query 55) (full_residual_row19_query 55)
    complete_dot_19_55 (by decide +kernel)

theorem complete_dot_19_56 :
    (∑ k, IntegerResidualGenerated.H0.cnum 19 k * IntegerResidualGenerated.H0.cnum 56 k) = 984656278413 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 19 56
    fullFactorRow19 fullFactorRow56 full_factor_row19_query full_factor_row56_query).trans
    (by decide +kernel)

theorem full_entry_19_56 :
    IntegerResidualGenerated.H0.EntryIdentity 19 56 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 19 56
    1887770547152490 (-13454477192013) 984656278413
    (full_gram_row19_query 56) (full_residual_row19_query 56)
    complete_dot_19_56 (by decide +kernel)

theorem complete_dot_19_57 :
    (∑ k, IntegerResidualGenerated.H0.cnum 19 k * IntegerResidualGenerated.H0.cnum 57 k) = (-94683527434530) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 19 57
    fullFactorRow19 fullFactorRow57 full_factor_row19_query full_factor_row57_query).trans
    (by decide +kernel)

theorem full_entry_19_57 :
    IntegerResidualGenerated.H0.EntryIdentity 19 57 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 19 57
    (-181527332438635040) 21042373310530 (-94683527434530)
    (full_gram_row19_query 57) (full_residual_row19_query 57)
    complete_dot_19_57 (by decide +kernel)

theorem complete_dot_19_58 :
    (∑ k, IntegerResidualGenerated.H0.cnum 19 k * IntegerResidualGenerated.H0.cnum 58 k) = 984638261872 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 19 58
    fullFactorRow19 fullFactorRow58 full_factor_row19_query full_factor_row58_query).trans
    (by decide +kernel)

theorem full_entry_19_58 :
    IntegerResidualGenerated.H0.EntryIdentity 19 58 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 19 58
    1887770547152490 21086853229728 984638261872
    (full_gram_row19_query 58) (full_residual_row19_query 58)
    complete_dot_19_58 (by decide +kernel)

theorem complete_dot_19_59 :
    (∑ k, IntegerResidualGenerated.H0.cnum 19 k * IntegerResidualGenerated.H0.cnum 59 k) = 984652754607 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 19 59
    fullFactorRow19 fullFactorRow59 full_factor_row19_query full_factor_row59_query).trans
    (by decide +kernel)

theorem full_entry_19_59 :
    IntegerResidualGenerated.H0.EntryIdentity 19 59 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 19 59
    1887770547152490 (-6698632805007) 984652754607
    (full_gram_row19_query 59) (full_residual_row19_query 59)
    complete_dot_19_59 (by decide +kernel)

theorem complete_dot_19_60 :
    (∑ k, IntegerResidualGenerated.H0.cnum 19 k * IntegerResidualGenerated.H0.cnum 60 k) = (-45535408669223) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 19 60
    fullFactorRow19 fullFactorRow60 full_factor_row19_query full_factor_row60_query).trans
    (by decide +kernel)

theorem full_entry_19_60 :
    IntegerResidualGenerated.H0.EntryIdentity 19 60 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 19 60
    (-87300526805747190) 4230295814823 (-45535408669223)
    (full_gram_row19_query 60) (full_residual_row19_query 60)
    complete_dot_19_60 (by decide +kernel)

theorem complete_dot_19_61 :
    (∑ k, IntegerResidualGenerated.H0.cnum 19 k * IntegerResidualGenerated.H0.cnum 61 k) = (-78723917787497) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 19 61
    fullFactorRow19 fullFactorRow61 full_factor_row19_query full_factor_row61_query).trans
    (by decide +kernel)

theorem full_entry_19_61 :
    IntegerResidualGenerated.H0.EntryIdentity 19 61 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 19 61
    (-150929568841545780) 5064561255897 (-78723917787497)
    (full_gram_row19_query 61) (full_residual_row19_query 61)
    complete_dot_19_61 (by decide +kernel)

theorem complete_dot_19_62 :
    (∑ k, IntegerResidualGenerated.H0.cnum 19 k * IntegerResidualGenerated.H0.cnum 62 k) = (-78723917325341) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 19 62
    fullFactorRow19 fullFactorRow62 full_factor_row19_query full_factor_row62_query).trans
    (by decide +kernel)

theorem full_entry_19_62 :
    IntegerResidualGenerated.H0.EntryIdentity 19 62 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 19 62
    (-150929568841545780) 4178515310541 (-78723917325341)
    (full_gram_row19_query 62) (full_residual_row19_query 62)
    complete_dot_19_62 (by decide +kernel)

theorem complete_dot_19_63 :
    (∑ k, IntegerResidualGenerated.H0.cnum 19 k * IntegerResidualGenerated.H0.cnum 63 k) = (-78723916226463) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 19 63
    fullFactorRow19 fullFactorRow63 full_factor_row19_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_19_63 :
    IntegerResidualGenerated.H0.EntryIdentity 19 63 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 19 63
    (-150929568841545780) 2071745310063 (-78723916226463)
    (full_gram_row19_query 63) (full_residual_row19_query 63)
    complete_dot_19_63 (by decide +kernel)

theorem complete_dot_19_64 :
    (∑ k, IntegerResidualGenerated.H0.cnum 19 k * IntegerResidualGenerated.H0.cnum 64 k) = (-45535407133334) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 19 64
    fullFactorRow19 fullFactorRow64 full_factor_row19_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_19_64 :
    IntegerResidualGenerated.H0.EntryIdentity 19 64 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 19 64
    (-87300526805747190) 1285687888134 (-45535407133334)
    (full_gram_row19_query 64) (full_residual_row19_query 64)
    complete_dot_19_64 (by decide +kernel)

theorem complete_dot_19_65 :
    (∑ k, IntegerResidualGenerated.H0.cnum 19 k * IntegerResidualGenerated.H0.cnum 65 k) = 984656278413 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 19 65
    fullFactorRow19 factorRow65 full_factor_row19_query factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_19_65 :
    IntegerResidualGenerated.H0.EntryIdentity 19 65 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 19 65
    1887770547152490 (-13454477192013) 984656278413
    (full_gram_row19_query 65) (full_residual_row19_query 65)
    complete_dot_19_65 (by decide +kernel)

theorem complete_dot_19_66 :
    (∑ k, IntegerResidualGenerated.H0.cnum 19 k * IntegerResidualGenerated.H0.cnum 66 k) = 984656278413 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 19 66
    fullFactorRow19 factorRow66 full_factor_row19_query factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_19_66 :
    IntegerResidualGenerated.H0.EntryIdentity 19 66 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 19 66
    1887770547152490 (-13454477192013) 984656278413
    (full_gram_row19_query 66) (full_residual_row19_query 66)
    complete_dot_19_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_19_43 :
    (∑ k, IntegerResidualGenerated.K0.cnum 19 k * IntegerResidualGenerated.K0.cnum 43 k) = 57589066712181 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 19 43
    fullFactorRow19 fullFactorRow43 full_factor_row19_query full_factor_row43_query).trans
    (by decide +kernel)

theorem full_entry_19_43 :
    IntegerResidualGenerated.K0.EntryIdentity 19 43 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 19 43
    415779953383582884 (-35560220270913) 57589066712181
    (full_gram_row19_query 43) (full_residual_row19_query 43)
    complete_dot_19_43 (by decide +kernel)

theorem complete_dot_19_44 :
    (∑ k, IntegerResidualGenerated.K0.cnum 19 k * IntegerResidualGenerated.K0.cnum 44 k) = 17551933595003 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 19 44
    fullFactorRow19 fullFactorRow44 full_factor_row19_query full_factor_row44_query).trans
    (by decide +kernel)

theorem full_entry_19_44 :
    IntegerResidualGenerated.K0.EntryIdentity 19 44 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 19 44
    126720950987036340 (-25279959254319) 17551933595003
    (full_gram_row19_query 44) (full_residual_row19_query 44)
    complete_dot_19_44 (by decide +kernel)

theorem complete_dot_19_45 :
    (∑ k, IntegerResidualGenerated.K0.cnum 19 k * IntegerResidualGenerated.K0.cnum 45 k) = 23843237326242 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 19 45
    fullFactorRow19 fullFactorRow45 full_factor_row19_query full_factor_row45_query).trans
    (by decide +kernel)

theorem full_entry_19_45 :
    IntegerResidualGenerated.K0.EntryIdentity 19 45 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 19 45
    172142765725633560 4645039376934 23843237326242
    (full_gram_row19_query 45) (full_residual_row19_query 45)
    complete_dot_19_45 (by decide +kernel)

theorem complete_dot_19_46 :
    (∑ k, IntegerResidualGenerated.K0.cnum 19 k * IntegerResidualGenerated.K0.cnum 46 k) = 23843237326242 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 19 46
    fullFactorRow19 fullFactorRow46 full_factor_row19_query full_factor_row46_query).trans
    (by decide +kernel)

theorem full_entry_19_46 :
    IntegerResidualGenerated.K0.EntryIdentity 19 46 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 19 46
    172142765725633560 4645039376934 23843237326242
    (full_gram_row19_query 46) (full_residual_row19_query 46)
    complete_dot_19_46 (by decide +kernel)

theorem complete_dot_19_47 :
    (∑ k, IntegerResidualGenerated.K0.cnum 19 k * IntegerResidualGenerated.K0.cnum 47 k) = (-88279383857115) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 19 47
    fullFactorRow19 fullFactorRow47 full_factor_row19_query full_factor_row47_query).trans
    (by decide +kernel)

theorem full_entry_19_47 :
    IntegerResidualGenerated.K0.EntryIdentity 19 47 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 19 47
    (-637357154710120020) (-42681885285105) (-88279383857115)
    (full_gram_row19_query 47) (full_residual_row19_query 47)
    complete_dot_19_47 (by decide +kernel)

theorem complete_dot_19_48 :
    (∑ k, IntegerResidualGenerated.K0.cnum 19 k * IntegerResidualGenerated.K0.cnum 48 k) = 23843241996208 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 19 48
    fullFactorRow19 fullFactorRow48 full_factor_row19_query full_factor_row48_query).trans
    (by decide +kernel)

theorem full_entry_19_48 :
    IntegerResidualGenerated.K0.EntryIdentity 19 48 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 19 48
    172142765725633560 (-29071055060784) 23843241996208
    (full_gram_row19_query 48) (full_residual_row19_query 48)
    complete_dot_19_48 (by decide +kernel)

theorem complete_dot_19_49 :
    (∑ k, IntegerResidualGenerated.K0.cnum 19 k * IntegerResidualGenerated.K0.cnum 49 k) = 23843243714019 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 19 49
    fullFactorRow19 fullFactorRow49 full_factor_row19_query full_factor_row49_query).trans
    (by decide +kernel)

theorem full_entry_19_49 :
    IntegerResidualGenerated.K0.EntryIdentity 19 49 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 19 49
    172142765725633560 (-41473260537687) 23843243714019
    (full_gram_row19_query 49) (full_residual_row19_query 49)
    complete_dot_19_49 (by decide +kernel)

theorem complete_dot_19_50 :
    (∑ k, IntegerResidualGenerated.K0.cnum 19 k * IntegerResidualGenerated.K0.cnum 50 k) = 17551925162900 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 19 50
    fullFactorRow19 fullFactorRow50 full_factor_row19_query full_factor_row50_query).trans
    (by decide +kernel)

theorem full_entry_19_50 :
    IntegerResidualGenerated.K0.EntryIdentity 19 50 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 19 50
    126720950987036340 35597910318300 17551925162900
    (full_gram_row19_query 50) (full_residual_row19_query 50)
    complete_dot_19_50 (by decide +kernel)

theorem complete_dot_19_51 :
    (∑ k, IntegerResidualGenerated.K0.cnum 19 k * IntegerResidualGenerated.K0.cnum 51 k) = 57589065041781 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 19 51
    fullFactorRow19 fullFactorRow51 full_factor_row19_query full_factor_row51_query).trans
    (by decide +kernel)

theorem full_entry_19_51 :
    IntegerResidualGenerated.K0.EntryIdentity 19 51 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 19 51
    415779953383582884 (-23500311451713) 57589065041781
    (full_gram_row19_query 51) (full_residual_row19_query 51)
    complete_dot_19_51 (by decide +kernel)

theorem complete_dot_19_52 :
    (∑ k, IntegerResidualGenerated.K0.cnum 19 k * IntegerResidualGenerated.K0.cnum 52 k) = 57589069212242 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 19 52
    fullFactorRow19 fullFactorRow52 full_factor_row19_query full_factor_row52_query).trans
    (by decide +kernel)

theorem full_entry_19_52 :
    IntegerResidualGenerated.K0.EntryIdentity 19 52 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 19 52
    415779953383582884 (-53610093177066) 57589069212242
    (full_gram_row19_query 52) (full_residual_row19_query 52)
    complete_dot_19_52 (by decide +kernel)

theorem complete_dot_19_53 :
    (∑ k, IntegerResidualGenerated.K0.cnum 19 k * IntegerResidualGenerated.K0.cnum 53 k) = 57589066712181 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 19 53
    fullFactorRow19 fullFactorRow53 full_factor_row19_query full_factor_row53_query).trans
    (by decide +kernel)

theorem full_entry_19_53 :
    IntegerResidualGenerated.K0.EntryIdentity 19 53 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 19 53
    415779953383582884 (-35560220270913) 57589066712181
    (full_gram_row19_query 53) (full_residual_row19_query 53)
    complete_dot_19_53 (by decide +kernel)

theorem complete_dot_19_54 :
    (∑ k, IntegerResidualGenerated.K0.cnum 19 k * IntegerResidualGenerated.K0.cnum 54 k) = 17551933595003 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 19 54
    fullFactorRow19 fullFactorRow54 full_factor_row19_query full_factor_row54_query).trans
    (by decide +kernel)

theorem full_entry_19_54 :
    IntegerResidualGenerated.K0.EntryIdentity 19 54 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 19 54
    126720950987036340 (-25279959254319) 17551933595003
    (full_gram_row19_query 54) (full_residual_row19_query 54)
    complete_dot_19_54 (by decide +kernel)

theorem complete_dot_19_55 :
    (∑ k, IntegerResidualGenerated.K0.cnum 19 k * IntegerResidualGenerated.K0.cnum 55 k) = 23843237326242 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 19 55
    fullFactorRow19 fullFactorRow55 full_factor_row19_query full_factor_row55_query).trans
    (by decide +kernel)

theorem full_entry_19_55 :
    IntegerResidualGenerated.K0.EntryIdentity 19 55 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 19 55
    172142765725633560 4645039376934 23843237326242
    (full_gram_row19_query 55) (full_residual_row19_query 55)
    complete_dot_19_55 (by decide +kernel)

theorem complete_dot_19_56 :
    (∑ k, IntegerResidualGenerated.K0.cnum 19 k * IntegerResidualGenerated.K0.cnum 56 k) = 23843237326242 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 19 56
    fullFactorRow19 fullFactorRow56 full_factor_row19_query full_factor_row56_query).trans
    (by decide +kernel)

theorem full_entry_19_56 :
    IntegerResidualGenerated.K0.EntryIdentity 19 56 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 19 56
    172142765725633560 4645039376934 23843237326242
    (full_gram_row19_query 56) (full_residual_row19_query 56)
    complete_dot_19_56 (by decide +kernel)

theorem complete_dot_19_57 :
    (∑ k, IntegerResidualGenerated.K0.cnum 19 k * IntegerResidualGenerated.K0.cnum 57 k) = (-88279383857115) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 19 57
    fullFactorRow19 fullFactorRow57 full_factor_row19_query full_factor_row57_query).trans
    (by decide +kernel)

theorem full_entry_19_57 :
    IntegerResidualGenerated.K0.EntryIdentity 19 57 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 19 57
    (-637357154710120020) (-42681885285105) (-88279383857115)
    (full_gram_row19_query 57) (full_residual_row19_query 57)
    complete_dot_19_57 (by decide +kernel)

theorem complete_dot_19_58 :
    (∑ k, IntegerResidualGenerated.K0.cnum 19 k * IntegerResidualGenerated.K0.cnum 58 k) = 23843241996208 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 19 58
    fullFactorRow19 fullFactorRow58 full_factor_row19_query full_factor_row58_query).trans
    (by decide +kernel)

theorem full_entry_19_58 :
    IntegerResidualGenerated.K0.EntryIdentity 19 58 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 19 58
    172142765725633560 (-29071055060784) 23843241996208
    (full_gram_row19_query 58) (full_residual_row19_query 58)
    complete_dot_19_58 (by decide +kernel)

theorem complete_dot_19_59 :
    (∑ k, IntegerResidualGenerated.K0.cnum 19 k * IntegerResidualGenerated.K0.cnum 59 k) = 23843243714019 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 19 59
    fullFactorRow19 fullFactorRow59 full_factor_row19_query full_factor_row59_query).trans
    (by decide +kernel)

theorem full_entry_19_59 :
    IntegerResidualGenerated.K0.EntryIdentity 19 59 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 19 59
    172142765725633560 (-41473260537687) 23843243714019
    (full_gram_row19_query 59) (full_residual_row19_query 59)
    complete_dot_19_59 (by decide +kernel)

theorem complete_dot_19_60 :
    (∑ k, IntegerResidualGenerated.K0.cnum 19 k * IntegerResidualGenerated.K0.cnum 60 k) = 17551925162900 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 19 60
    fullFactorRow19 fullFactorRow60 full_factor_row19_query full_factor_row60_query).trans
    (by decide +kernel)

theorem full_entry_19_60 :
    IntegerResidualGenerated.K0.EntryIdentity 19 60 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 19 60
    126720950987036340 35597910318300 17551925162900
    (full_gram_row19_query 60) (full_residual_row19_query 60)
    complete_dot_19_60 (by decide +kernel)

theorem complete_dot_19_61 :
    (∑ k, IntegerResidualGenerated.K0.cnum 19 k * IntegerResidualGenerated.K0.cnum 61 k) = 57589065041781 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 19 61
    fullFactorRow19 fullFactorRow61 full_factor_row19_query full_factor_row61_query).trans
    (by decide +kernel)

theorem full_entry_19_61 :
    IntegerResidualGenerated.K0.EntryIdentity 19 61 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 19 61
    415779953383582884 (-23500311451713) 57589065041781
    (full_gram_row19_query 61) (full_residual_row19_query 61)
    complete_dot_19_61 (by decide +kernel)

theorem complete_dot_19_62 :
    (∑ k, IntegerResidualGenerated.K0.cnum 19 k * IntegerResidualGenerated.K0.cnum 62 k) = 57589069212242 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 19 62
    fullFactorRow19 fullFactorRow62 full_factor_row19_query full_factor_row62_query).trans
    (by decide +kernel)

theorem full_entry_19_62 :
    IntegerResidualGenerated.K0.EntryIdentity 19 62 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 19 62
    415779953383582884 (-53610093177066) 57589069212242
    (full_gram_row19_query 62) (full_residual_row19_query 62)
    complete_dot_19_62 (by decide +kernel)

theorem complete_dot_19_63 :
    (∑ k, IntegerResidualGenerated.K0.cnum 19 k * IntegerResidualGenerated.K0.cnum 63 k) = 57589066712181 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 19 63
    fullFactorRow19 fullFactorRow63 full_factor_row19_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_19_63 :
    IntegerResidualGenerated.K0.EntryIdentity 19 63 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 19 63
    415779953383582884 (-35560220270913) 57589066712181
    (full_gram_row19_query 63) (full_residual_row19_query 63)
    complete_dot_19_63 (by decide +kernel)

theorem complete_dot_19_64 :
    (∑ k, IntegerResidualGenerated.K0.cnum 19 k * IntegerResidualGenerated.K0.cnum 64 k) = 17551933595003 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 19 64
    fullFactorRow19 fullFactorRow64 full_factor_row19_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_19_64 :
    IntegerResidualGenerated.K0.EntryIdentity 19 64 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 19 64
    126720950987036340 (-25279959254319) 17551933595003
    (full_gram_row19_query 64) (full_residual_row19_query 64)
    complete_dot_19_64 (by decide +kernel)

theorem complete_dot_19_65 :
    (∑ k, IntegerResidualGenerated.K0.cnum 19 k * IntegerResidualGenerated.K0.cnum 65 k) = 23843237326242 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 19 65
    fullFactorRow19 fullFactorRow65 full_factor_row19_query full_factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_19_65 :
    IntegerResidualGenerated.K0.EntryIdentity 19 65 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 19 65
    172142765725633560 4645039376934 23843237326242
    (full_gram_row19_query 65) (full_residual_row19_query 65)
    complete_dot_19_65 (by decide +kernel)

theorem complete_dot_19_66 :
    (∑ k, IntegerResidualGenerated.K0.cnum 19 k * IntegerResidualGenerated.K0.cnum 66 k) = 23843237326242 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 19 66
    fullFactorRow19 fullFactorRow66 full_factor_row19_query full_factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_19_66 :
    IntegerResidualGenerated.K0.EntryIdentity 19 66 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 19 66
    172142765725633560 4645039376934 23843237326242
    (full_gram_row19_query 66) (full_residual_row19_query 66)
    complete_dot_19_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
