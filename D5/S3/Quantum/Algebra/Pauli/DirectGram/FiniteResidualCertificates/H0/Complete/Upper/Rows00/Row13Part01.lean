/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Upper/Rows00/Row13Part01
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_entry_13_37 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Upper/Rows00/Row13Part01.full_entry_13_37
   digest: Exact full_entry_13_37 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row13
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row37
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row38
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row39
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row40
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Gram.Row13
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Residual.Row13
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Pilot

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_dot_13_37 :
    (∑ k, IntegerResidualGenerated.H0.cnum 13 k * IntegerResidualGenerated.H0.cnum 37 k) = (-94683516885669) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 13 37
    fullFactorRow13 fullFactorRow37 full_factor_row13_query full_factor_row37_query).trans
    (by decide +kernel)

theorem full_entry_13_37 :
    IntegerResidualGenerated.H0.EntryIdentity 13 37 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 13 37
    (-181527332438635040) 818086452469 (-94683516885669)
    (full_gram_row13_query 37) (full_residual_row13_query 37)
    complete_dot_13_37 (by decide +kernel)

theorem complete_dot_13_38 :
    (∑ k, IntegerResidualGenerated.H0.cnum 13 k * IntegerResidualGenerated.H0.cnum 38 k) = (-45535402804137) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 13 38
    fullFactorRow13 fullFactorRow38 full_factor_row13_query full_factor_row38_query).trans
    (by decide +kernel)

theorem full_entry_13_38 :
    IntegerResidualGenerated.H0.EntryIdentity 13 38 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 13 38
    (-87300526805747190) (-7014252929463) (-45535402804137)
    (full_gram_row13_query 38) (full_residual_row13_query 38)
    complete_dot_13_38 (by decide +kernel)

theorem complete_dot_13_39 :
    (∑ k, IntegerResidualGenerated.H0.cnum 13 k * IntegerResidualGenerated.H0.cnum 39 k) = 984648522541 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 13 39
    fullFactorRow13 fullFactorRow39 full_factor_row13_query full_factor_row39_query).trans
    (by decide +kernel)

theorem full_entry_13_39 :
    IntegerResidualGenerated.H0.EntryIdentity 13 39 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 13 39
    1887770547152490 1415088362259 984648522541
    (full_gram_row13_query 39) (full_residual_row13_query 39)
    complete_dot_13_39 (by decide +kernel)

theorem complete_dot_13_40 :
    (∑ k, IntegerResidualGenerated.H0.cnum 13 k * IntegerResidualGenerated.H0.cnum 40 k) = 984653029221 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 13 40
    fullFactorRow13 fullFactorRow40 full_factor_row13_query full_factor_row40_query).trans
    (by decide +kernel)

theorem full_entry_13_40 :
    IntegerResidualGenerated.H0.EntryIdentity 13 40 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 13 40
    1887770547152490 (-7225123040421) 984653029221
    (full_gram_row13_query 40) (full_residual_row13_query 40)
    complete_dot_13_40 (by decide +kernel)

theorem complete_dot_13_41 :
    (∑ k, IntegerResidualGenerated.H0.cnum 13 k * IntegerResidualGenerated.H0.cnum 41 k) = 984660796436 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 13 41
    fullFactorRow13 fullFactorRow41 full_factor_row13_query full_factor_row41_query).trans
    (by decide +kernel)

theorem full_entry_13_41 :
    IntegerResidualGenerated.H0.EntryIdentity 13 41 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 13 41
    1887770547152490 (-22116435405636) 984660796436
    (full_gram_row13_query 41) (full_residual_row13_query 41)
    complete_dot_13_41 (by decide +kernel)

theorem complete_dot_13_42 :
    (∑ k, IntegerResidualGenerated.H0.cnum 13 k * IntegerResidualGenerated.H0.cnum 42 k) = 984652765662 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 13 42
    fullFactorRow13 fullFactorRow42 full_factor_row13_query full_factor_row42_query).trans
    (by decide +kernel)

theorem full_entry_13_42 :
    IntegerResidualGenerated.H0.EntryIdentity 13 42 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 13 42
    1887770547152490 (-6719827462062) 984652765662
    (full_gram_row13_query 42) (full_residual_row13_query 42)
    complete_dot_13_42 (by decide +kernel)

theorem complete_dot_13_43 :
    (∑ k, IntegerResidualGenerated.H0.cnum 13 k * IntegerResidualGenerated.H0.cnum 43 k) = (-45535410369938) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 13 43
    fullFactorRow13 fullFactorRow43 full_factor_row13_query full_factor_row43_query).trans
    (by decide +kernel)

theorem full_entry_13_43 :
    IntegerResidualGenerated.H0.EntryIdentity 13 43 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 13 43
    (-87300526805747190) 7490908313538 (-45535410369938)
    (full_gram_row13_query 43) (full_residual_row13_query 43)
    complete_dot_13_43 (by decide +kernel)

theorem complete_dot_13_44 :
    (∑ k, IntegerResidualGenerated.H0.cnum 13 k * IntegerResidualGenerated.H0.cnum 44 k) = (-78723917664670) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 13 44
    fullFactorRow13 fullFactorRow44 full_factor_row13_query full_factor_row44_query).trans
    (by decide +kernel)

theorem full_entry_13_44 :
    IntegerResidualGenerated.H0.EntryIdentity 13 44 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 13 44
    (-150929568841545780) 4829077208670 (-78723917664670)
    (full_gram_row13_query 44) (full_residual_row13_query 44)
    complete_dot_13_44 (by decide +kernel)

theorem complete_dot_13_45 :
    (∑ k, IntegerResidualGenerated.H0.cnum 13 k * IntegerResidualGenerated.H0.cnum 45 k) = (-78723917664670) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 13 45
    fullFactorRow13 fullFactorRow45 full_factor_row13_query full_factor_row45_query).trans
    (by decide +kernel)

theorem full_entry_13_45 :
    IntegerResidualGenerated.H0.EntryIdentity 13 45 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 13 45
    (-150929568841545780) 4829077208670 (-78723917664670)
    (full_gram_row13_query 45) (full_residual_row13_query 45)
    complete_dot_13_45 (by decide +kernel)

theorem complete_dot_13_46 :
    (∑ k, IntegerResidualGenerated.H0.cnum 13 k * IntegerResidualGenerated.H0.cnum 46 k) = (-78723917664670) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 13 46
    fullFactorRow13 fullFactorRow46 full_factor_row13_query full_factor_row46_query).trans
    (by decide +kernel)

theorem full_entry_13_46 :
    IntegerResidualGenerated.H0.EntryIdentity 13 46 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 13 46
    (-150929568841545780) 4829077208670 (-78723917664670)
    (full_gram_row13_query 46) (full_residual_row13_query 46)
    complete_dot_13_46 (by decide +kernel)

theorem complete_dot_13_47 :
    (∑ k, IntegerResidualGenerated.H0.cnum 13 k * IntegerResidualGenerated.H0.cnum 47 k) = (-94683516885669) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 13 47
    fullFactorRow13 fullFactorRow47 full_factor_row13_query full_factor_row47_query).trans
    (by decide +kernel)

theorem full_entry_13_47 :
    IntegerResidualGenerated.H0.EntryIdentity 13 47 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 13 47
    (-181527332438635040) 818086452469 (-94683516885669)
    (full_gram_row13_query 47) (full_residual_row13_query 47)
    complete_dot_13_47 (by decide +kernel)

theorem complete_dot_13_48 :
    (∑ k, IntegerResidualGenerated.H0.cnum 13 k * IntegerResidualGenerated.H0.cnum 48 k) = (-45535402804137) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 13 48
    fullFactorRow13 fullFactorRow48 full_factor_row13_query full_factor_row48_query).trans
    (by decide +kernel)

theorem full_entry_13_48 :
    IntegerResidualGenerated.H0.EntryIdentity 13 48 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 13 48
    (-87300526805747190) (-7014252929463) (-45535402804137)
    (full_gram_row13_query 48) (full_residual_row13_query 48)
    complete_dot_13_48 (by decide +kernel)

theorem complete_dot_13_49 :
    (∑ k, IntegerResidualGenerated.H0.cnum 13 k * IntegerResidualGenerated.H0.cnum 49 k) = 984648522541 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 13 49
    fullFactorRow13 fullFactorRow49 full_factor_row13_query full_factor_row49_query).trans
    (by decide +kernel)

theorem full_entry_13_49 :
    IntegerResidualGenerated.H0.EntryIdentity 13 49 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 13 49
    1887770547152490 1415088362259 984648522541
    (full_gram_row13_query 49) (full_residual_row13_query 49)
    complete_dot_13_49 (by decide +kernel)

theorem complete_dot_13_50 :
    (∑ k, IntegerResidualGenerated.H0.cnum 13 k * IntegerResidualGenerated.H0.cnum 50 k) = 984653029221 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 13 50
    fullFactorRow13 fullFactorRow50 full_factor_row13_query full_factor_row50_query).trans
    (by decide +kernel)

theorem full_entry_13_50 :
    IntegerResidualGenerated.H0.EntryIdentity 13 50 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 13 50
    1887770547152490 (-7225123040421) 984653029221
    (full_gram_row13_query 50) (full_residual_row13_query 50)
    complete_dot_13_50 (by decide +kernel)

theorem complete_dot_13_51 :
    (∑ k, IntegerResidualGenerated.H0.cnum 13 k * IntegerResidualGenerated.H0.cnum 51 k) = 984660796436 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 13 51
    fullFactorRow13 fullFactorRow51 full_factor_row13_query full_factor_row51_query).trans
    (by decide +kernel)

theorem full_entry_13_51 :
    IntegerResidualGenerated.H0.EntryIdentity 13 51 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 13 51
    1887770547152490 (-22116435405636) 984660796436
    (full_gram_row13_query 51) (full_residual_row13_query 51)
    complete_dot_13_51 (by decide +kernel)

theorem complete_dot_13_52 :
    (∑ k, IntegerResidualGenerated.H0.cnum 13 k * IntegerResidualGenerated.H0.cnum 52 k) = 984652765662 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 13 52
    fullFactorRow13 fullFactorRow52 full_factor_row13_query full_factor_row52_query).trans
    (by decide +kernel)

theorem full_entry_13_52 :
    IntegerResidualGenerated.H0.EntryIdentity 13 52 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 13 52
    1887770547152490 (-6719827462062) 984652765662
    (full_gram_row13_query 52) (full_residual_row13_query 52)
    complete_dot_13_52 (by decide +kernel)

theorem complete_dot_13_53 :
    (∑ k, IntegerResidualGenerated.H0.cnum 13 k * IntegerResidualGenerated.H0.cnum 53 k) = (-45535410369938) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 13 53
    fullFactorRow13 fullFactorRow53 full_factor_row13_query full_factor_row53_query).trans
    (by decide +kernel)

theorem full_entry_13_53 :
    IntegerResidualGenerated.H0.EntryIdentity 13 53 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 13 53
    (-87300526805747190) 7490908313538 (-45535410369938)
    (full_gram_row13_query 53) (full_residual_row13_query 53)
    complete_dot_13_53 (by decide +kernel)

theorem complete_dot_13_54 :
    (∑ k, IntegerResidualGenerated.H0.cnum 13 k * IntegerResidualGenerated.H0.cnum 54 k) = (-78723917664670) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 13 54
    fullFactorRow13 fullFactorRow54 full_factor_row13_query full_factor_row54_query).trans
    (by decide +kernel)

theorem full_entry_13_54 :
    IntegerResidualGenerated.H0.EntryIdentity 13 54 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 13 54
    (-150929568841545780) 4829077208670 (-78723917664670)
    (full_gram_row13_query 54) (full_residual_row13_query 54)
    complete_dot_13_54 (by decide +kernel)

theorem complete_dot_13_55 :
    (∑ k, IntegerResidualGenerated.H0.cnum 13 k * IntegerResidualGenerated.H0.cnum 55 k) = (-78723917664670) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 13 55
    fullFactorRow13 fullFactorRow55 full_factor_row13_query full_factor_row55_query).trans
    (by decide +kernel)

theorem full_entry_13_55 :
    IntegerResidualGenerated.H0.EntryIdentity 13 55 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 13 55
    (-150929568841545780) 4829077208670 (-78723917664670)
    (full_gram_row13_query 55) (full_residual_row13_query 55)
    complete_dot_13_55 (by decide +kernel)

theorem complete_dot_13_56 :
    (∑ k, IntegerResidualGenerated.H0.cnum 13 k * IntegerResidualGenerated.H0.cnum 56 k) = (-78723917664670) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 13 56
    fullFactorRow13 fullFactorRow56 full_factor_row13_query full_factor_row56_query).trans
    (by decide +kernel)

theorem full_entry_13_56 :
    IntegerResidualGenerated.H0.EntryIdentity 13 56 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 13 56
    (-150929568841545780) 4829077208670 (-78723917664670)
    (full_gram_row13_query 56) (full_residual_row13_query 56)
    complete_dot_13_56 (by decide +kernel)

theorem complete_dot_13_57 :
    (∑ k, IntegerResidualGenerated.H0.cnum 13 k * IntegerResidualGenerated.H0.cnum 57 k) = (-94683516885669) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 13 57
    fullFactorRow13 fullFactorRow57 full_factor_row13_query full_factor_row57_query).trans
    (by decide +kernel)

theorem full_entry_13_57 :
    IntegerResidualGenerated.H0.EntryIdentity 13 57 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 13 57
    (-181527332438635040) 818086452469 (-94683516885669)
    (full_gram_row13_query 57) (full_residual_row13_query 57)
    complete_dot_13_57 (by decide +kernel)

theorem complete_dot_13_58 :
    (∑ k, IntegerResidualGenerated.H0.cnum 13 k * IntegerResidualGenerated.H0.cnum 58 k) = (-45535402804137) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 13 58
    fullFactorRow13 fullFactorRow58 full_factor_row13_query full_factor_row58_query).trans
    (by decide +kernel)

theorem full_entry_13_58 :
    IntegerResidualGenerated.H0.EntryIdentity 13 58 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 13 58
    (-87300526805747190) (-7014252929463) (-45535402804137)
    (full_gram_row13_query 58) (full_residual_row13_query 58)
    complete_dot_13_58 (by decide +kernel)

theorem complete_dot_13_59 :
    (∑ k, IntegerResidualGenerated.H0.cnum 13 k * IntegerResidualGenerated.H0.cnum 59 k) = 984648522541 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 13 59
    fullFactorRow13 fullFactorRow59 full_factor_row13_query full_factor_row59_query).trans
    (by decide +kernel)

theorem full_entry_13_59 :
    IntegerResidualGenerated.H0.EntryIdentity 13 59 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 13 59
    1887770547152490 1415088362259 984648522541
    (full_gram_row13_query 59) (full_residual_row13_query 59)
    complete_dot_13_59 (by decide +kernel)

theorem complete_dot_13_60 :
    (∑ k, IntegerResidualGenerated.H0.cnum 13 k * IntegerResidualGenerated.H0.cnum 60 k) = 984653029221 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 13 60
    fullFactorRow13 fullFactorRow60 full_factor_row13_query full_factor_row60_query).trans
    (by decide +kernel)

theorem full_entry_13_60 :
    IntegerResidualGenerated.H0.EntryIdentity 13 60 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 13 60
    1887770547152490 (-7225123040421) 984653029221
    (full_gram_row13_query 60) (full_residual_row13_query 60)
    complete_dot_13_60 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
