/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Upper/Rows00/Row05Part01
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_entry_05_29 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Upper/Rows00/Row05Part01.full_entry_05_29
   digest: Exact full_entry_05_29 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row29
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row30
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row31
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row32
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row33
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row34
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row35
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row36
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Gram.Row05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Residual.Row05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Pilot

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_dot_05_29 :
    (∑ k, IntegerResidualGenerated.H0.cnum 5 k * IntegerResidualGenerated.H0.cnum 29 k) = 984645787378 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 5 29
    fullFactorRow05 fullFactorRow29 full_factor_row05_query full_factor_row29_query).trans
    (by decide +kernel)

theorem full_entry_05_29 :
    IntegerResidualGenerated.H0.EntryIdentity 5 29 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 5 29
    1887770547152490 6658945601022 984645787378
    (full_gram_row05_query 29) (full_residual_row05_query 29)
    complete_dot_05_29 (by decide +kernel)

theorem complete_dot_05_30 :
    (∑ k, IntegerResidualGenerated.H0.cnum 5 k * IntegerResidualGenerated.H0.cnum 30 k) = (-94683516231710) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 5 30
    fullFactorRow05 fullFactorRow30 full_factor_row05_query full_factor_row30_query).trans
    (by decide +kernel)

theorem full_entry_05_30 :
    IntegerResidualGenerated.H0.EntryIdentity 5 30 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 5 30
    (-181527332438635040) (-435684396290) (-94683516231710)
    (full_gram_row05_query 30) (full_residual_row05_query 30)
    complete_dot_05_30 (by decide +kernel)

theorem complete_dot_05_31 :
    (∑ k, IntegerResidualGenerated.H0.cnum 5 k * IntegerResidualGenerated.H0.cnum 31 k) = (-45535403682543) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 5 31
    fullFactorRow05 fullFactorRow31 full_factor_row05_query full_factor_row31_query).trans
    (by decide +kernel)

theorem full_entry_05_31 :
    IntegerResidualGenerated.H0.EntryIdentity 5 31 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 5 31
    (-87300526805747190) (-5330172067857) (-45535403682543)
    (full_gram_row05_query 31) (full_residual_row05_query 31)
    complete_dot_05_31 (by decide +kernel)

theorem complete_dot_05_32 :
    (∑ k, IntegerResidualGenerated.H0.cnum 5 k * IntegerResidualGenerated.H0.cnum 32 k) = 984650746671 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 5 32
    fullFactorRow05 fullFactorRow32 full_factor_row05_query full_factor_row32_query).trans
    (by decide +kernel)

theorem full_entry_05_32 :
    IntegerResidualGenerated.H0.EntryIdentity 5 32 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 5 32
    1887770547152490 (-2849015897871) 984650746671
    (full_gram_row05_query 32) (full_residual_row05_query 32)
    complete_dot_05_32 (by decide +kernel)

theorem complete_dot_05_33 :
    (∑ k, IntegerResidualGenerated.H0.cnum 5 k * IntegerResidualGenerated.H0.cnum 33 k) = 984655265267 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 5 33
    fullFactorRow05 fullFactorRow33 full_factor_row05_query full_factor_row33_query).trans
    (by decide +kernel)

theorem full_entry_05_33 :
    IntegerResidualGenerated.H0.EntryIdentity 5 33 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 5 33
    1887770547152490 (-11512072667667) 984655265267
    (full_gram_row05_query 33) (full_residual_row05_query 33)
    complete_dot_05_33 (by decide +kernel)

theorem complete_dot_05_34 :
    (∑ k, IntegerResidualGenerated.H0.cnum 5 k * IntegerResidualGenerated.H0.cnum 34 k) = (-45535392082922) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 5 34
    fullFactorRow05 fullFactorRow34 full_factor_row05_query full_factor_row34_query).trans
    (by decide +kernel)

theorem full_entry_05_34 :
    IntegerResidualGenerated.H0.EntryIdentity 5 34 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 5 34
    (-87300526805747190) (-27568977048678) (-45535392082922)
    (full_gram_row05_query 34) (full_residual_row05_query 34)
    complete_dot_05_34 (by decide +kernel)

theorem complete_dot_05_35 :
    (∑ k, IntegerResidualGenerated.H0.cnum 5 k * IntegerResidualGenerated.H0.cnum 35 k) = 984645787378 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 5 35
    fullFactorRow05 fullFactorRow35 full_factor_row05_query full_factor_row35_query).trans
    (by decide +kernel)

theorem full_entry_05_35 :
    IntegerResidualGenerated.H0.EntryIdentity 5 35 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 5 35
    1887770547152490 6658945601022 984645787378
    (full_gram_row05_query 35) (full_residual_row05_query 35)
    complete_dot_05_35 (by decide +kernel)

theorem complete_dot_05_36 :
    (∑ k, IntegerResidualGenerated.H0.cnum 5 k * IntegerResidualGenerated.H0.cnum 36 k) = 984645787378 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 5 36
    fullFactorRow05 fullFactorRow36 full_factor_row05_query full_factor_row36_query).trans
    (by decide +kernel)

theorem full_entry_05_36 :
    IntegerResidualGenerated.H0.EntryIdentity 5 36 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 5 36
    1887770547152490 6658945601022 984645787378
    (full_gram_row05_query 36) (full_residual_row05_query 36)
    complete_dot_05_36 (by decide +kernel)

theorem complete_dot_05_37 :
    (∑ k, IntegerResidualGenerated.H0.cnum 5 k * IntegerResidualGenerated.H0.cnum 37 k) = (-94683516231710) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 5 37
    fullFactorRow05 fullFactorRow37 full_factor_row05_query full_factor_row37_query).trans
    (by decide +kernel)

theorem full_entry_05_37 :
    IntegerResidualGenerated.H0.EntryIdentity 5 37 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 5 37
    (-181527332438635040) (-435684396290) (-94683516231710)
    (full_gram_row05_query 37) (full_residual_row05_query 37)
    complete_dot_05_37 (by decide +kernel)

theorem complete_dot_05_38 :
    (∑ k, IntegerResidualGenerated.H0.cnum 5 k * IntegerResidualGenerated.H0.cnum 38 k) = (-45535403682543) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 5 38
    fullFactorRow05 fullFactorRow38 full_factor_row05_query full_factor_row38_query).trans
    (by decide +kernel)

theorem full_entry_05_38 :
    IntegerResidualGenerated.H0.EntryIdentity 5 38 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 5 38
    (-87300526805747190) (-5330172067857) (-45535403682543)
    (full_gram_row05_query 38) (full_residual_row05_query 38)
    complete_dot_05_38 (by decide +kernel)

theorem complete_dot_05_39 :
    (∑ k, IntegerResidualGenerated.H0.cnum 5 k * IntegerResidualGenerated.H0.cnum 39 k) = 984650746671 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 5 39
    fullFactorRow05 fullFactorRow39 full_factor_row05_query full_factor_row39_query).trans
    (by decide +kernel)

theorem full_entry_05_39 :
    IntegerResidualGenerated.H0.EntryIdentity 5 39 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 5 39
    1887770547152490 (-2849015897871) 984650746671
    (full_gram_row05_query 39) (full_residual_row05_query 39)
    complete_dot_05_39 (by decide +kernel)

theorem complete_dot_05_40 :
    (∑ k, IntegerResidualGenerated.H0.cnum 5 k * IntegerResidualGenerated.H0.cnum 40 k) = 984655265267 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 5 40
    fullFactorRow05 fullFactorRow40 full_factor_row05_query full_factor_row40_query).trans
    (by decide +kernel)

theorem full_entry_05_40 :
    IntegerResidualGenerated.H0.EntryIdentity 5 40 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 5 40
    1887770547152490 (-11512072667667) 984655265267
    (full_gram_row05_query 40) (full_residual_row05_query 40)
    complete_dot_05_40 (by decide +kernel)

theorem complete_dot_05_41 :
    (∑ k, IntegerResidualGenerated.H0.cnum 5 k * IntegerResidualGenerated.H0.cnum 41 k) = (-45535392082922) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 5 41
    fullFactorRow05 fullFactorRow41 full_factor_row05_query full_factor_row41_query).trans
    (by decide +kernel)

theorem full_entry_05_41 :
    IntegerResidualGenerated.H0.EntryIdentity 5 41 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 5 41
    (-87300526805747190) (-27568977048678) (-45535392082922)
    (full_gram_row05_query 41) (full_residual_row05_query 41)
    complete_dot_05_41 (by decide +kernel)

theorem complete_dot_05_42 :
    (∑ k, IntegerResidualGenerated.H0.cnum 5 k * IntegerResidualGenerated.H0.cnum 42 k) = 984645787378 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 5 42
    fullFactorRow05 fullFactorRow42 full_factor_row05_query full_factor_row42_query).trans
    (by decide +kernel)

theorem full_entry_05_42 :
    IntegerResidualGenerated.H0.EntryIdentity 5 42 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 5 42
    1887770547152490 6658945601022 984645787378
    (full_gram_row05_query 42) (full_residual_row05_query 42)
    complete_dot_05_42 (by decide +kernel)

theorem complete_dot_05_43 :
    (∑ k, IntegerResidualGenerated.H0.cnum 5 k * IntegerResidualGenerated.H0.cnum 43 k) = 984645787378 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 5 43
    fullFactorRow05 fullFactorRow43 full_factor_row05_query full_factor_row43_query).trans
    (by decide +kernel)

theorem full_entry_05_43 :
    IntegerResidualGenerated.H0.EntryIdentity 5 43 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 5 43
    1887770547152490 6658945601022 984645787378
    (full_gram_row05_query 43) (full_residual_row05_query 43)
    complete_dot_05_43 (by decide +kernel)

theorem complete_dot_05_44 :
    (∑ k, IntegerResidualGenerated.H0.cnum 5 k * IntegerResidualGenerated.H0.cnum 44 k) = (-78723906572535) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 5 44
    fullFactorRow05 fullFactorRow44 full_factor_row05_query full_factor_row44_query).trans
    (by decide +kernel)

theorem full_entry_05_44 :
    IntegerResidualGenerated.H0.EntryIdentity 5 44 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 5 44
    (-150929568841545780) (-16436775105465) (-78723906572535)
    (full_gram_row05_query 44) (full_residual_row05_query 44)
    complete_dot_05_44 (by decide +kernel)

theorem complete_dot_05_45 :
    (∑ k, IntegerResidualGenerated.H0.cnum 5 k * IntegerResidualGenerated.H0.cnum 45 k) = (-78723906572535) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 5 45
    fullFactorRow05 fullFactorRow45 full_factor_row05_query full_factor_row45_query).trans
    (by decide +kernel)

theorem full_entry_05_45 :
    IntegerResidualGenerated.H0.EntryIdentity 5 45 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 5 45
    (-150929568841545780) (-16436775105465) (-78723906572535)
    (full_gram_row05_query 45) (full_residual_row05_query 45)
    complete_dot_05_45 (by decide +kernel)

theorem complete_dot_05_46 :
    (∑ k, IntegerResidualGenerated.H0.cnum 5 k * IntegerResidualGenerated.H0.cnum 46 k) = (-78723906572535) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 5 46
    fullFactorRow05 fullFactorRow46 full_factor_row05_query full_factor_row46_query).trans
    (by decide +kernel)

theorem full_entry_05_46 :
    IntegerResidualGenerated.H0.EntryIdentity 5 46 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 5 46
    (-150929568841545780) (-16436775105465) (-78723906572535)
    (full_gram_row05_query 46) (full_residual_row05_query 46)
    complete_dot_05_46 (by decide +kernel)

theorem complete_dot_05_47 :
    (∑ k, IntegerResidualGenerated.H0.cnum 5 k * IntegerResidualGenerated.H0.cnum 47 k) = (-94683516231710) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 5 47
    fullFactorRow05 fullFactorRow47 full_factor_row05_query full_factor_row47_query).trans
    (by decide +kernel)

theorem full_entry_05_47 :
    IntegerResidualGenerated.H0.EntryIdentity 5 47 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 5 47
    (-181527332438635040) (-435684396290) (-94683516231710)
    (full_gram_row05_query 47) (full_residual_row05_query 47)
    complete_dot_05_47 (by decide +kernel)

theorem complete_dot_05_48 :
    (∑ k, IntegerResidualGenerated.H0.cnum 5 k * IntegerResidualGenerated.H0.cnum 48 k) = (-45535403682543) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 5 48
    fullFactorRow05 fullFactorRow48 full_factor_row05_query full_factor_row48_query).trans
    (by decide +kernel)

theorem full_entry_05_48 :
    IntegerResidualGenerated.H0.EntryIdentity 5 48 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 5 48
    (-87300526805747190) (-5330172067857) (-45535403682543)
    (full_gram_row05_query 48) (full_residual_row05_query 48)
    complete_dot_05_48 (by decide +kernel)

theorem complete_dot_05_49 :
    (∑ k, IntegerResidualGenerated.H0.cnum 5 k * IntegerResidualGenerated.H0.cnum 49 k) = 984650746671 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 5 49
    fullFactorRow05 fullFactorRow49 full_factor_row05_query full_factor_row49_query).trans
    (by decide +kernel)

theorem full_entry_05_49 :
    IntegerResidualGenerated.H0.EntryIdentity 5 49 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 5 49
    1887770547152490 (-2849015897871) 984650746671
    (full_gram_row05_query 49) (full_residual_row05_query 49)
    complete_dot_05_49 (by decide +kernel)

theorem complete_dot_05_50 :
    (∑ k, IntegerResidualGenerated.H0.cnum 5 k * IntegerResidualGenerated.H0.cnum 50 k) = 984655265267 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 5 50
    fullFactorRow05 fullFactorRow50 full_factor_row05_query full_factor_row50_query).trans
    (by decide +kernel)

theorem full_entry_05_50 :
    IntegerResidualGenerated.H0.EntryIdentity 5 50 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 5 50
    1887770547152490 (-11512072667667) 984655265267
    (full_gram_row05_query 50) (full_residual_row05_query 50)
    complete_dot_05_50 (by decide +kernel)

theorem complete_dot_05_51 :
    (∑ k, IntegerResidualGenerated.H0.cnum 5 k * IntegerResidualGenerated.H0.cnum 51 k) = (-45535392082922) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 5 51
    fullFactorRow05 fullFactorRow51 full_factor_row05_query full_factor_row51_query).trans
    (by decide +kernel)

theorem full_entry_05_51 :
    IntegerResidualGenerated.H0.EntryIdentity 5 51 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 5 51
    (-87300526805747190) (-27568977048678) (-45535392082922)
    (full_gram_row05_query 51) (full_residual_row05_query 51)
    complete_dot_05_51 (by decide +kernel)

theorem complete_dot_05_52 :
    (∑ k, IntegerResidualGenerated.H0.cnum 5 k * IntegerResidualGenerated.H0.cnum 52 k) = 984645787378 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 5 52
    fullFactorRow05 fullFactorRow52 full_factor_row05_query full_factor_row52_query).trans
    (by decide +kernel)

theorem full_entry_05_52 :
    IntegerResidualGenerated.H0.EntryIdentity 5 52 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 5 52
    1887770547152490 6658945601022 984645787378
    (full_gram_row05_query 52) (full_residual_row05_query 52)
    complete_dot_05_52 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
