/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows00/Row07Part01
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows00/Row07Part01.PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.complete_dot_07_31
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row31
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row32
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row33
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row34
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row35
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row36
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row37
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row38
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row39
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row40
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row41
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row42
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Gram.Row07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Residual.Row07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Pilot

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_dot_07_31 :
    (∑ k, IntegerResidualGenerated.H0.cnum 7 k * IntegerResidualGenerated.H0.cnum 31 k) = 984645199793 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 7 31
    fullFactorRow07 fullFactorRow31 full_factor_row07_query full_factor_row31_query).trans
    (by decide +kernel)

theorem full_entry_07_31 :
    IntegerResidualGenerated.H0.EntryIdentity 7 31 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 7 31
    1887770547152490 7785464150607 984645199793
    (full_gram_row07_query 31) (full_residual_row07_query 31)
    complete_dot_07_31 (by decide +kernel)

theorem complete_dot_07_32 :
    (∑ k, IntegerResidualGenerated.H0.cnum 7 k * IntegerResidualGenerated.H0.cnum 32 k) = 984648801444 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 7 32
    fullFactorRow07 fullFactorRow32 full_factor_row07_query full_factor_row32_query).trans
    (by decide +kernel)

theorem full_entry_07_32 :
    IntegerResidualGenerated.H0.EntryIdentity 7 32 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 7 32
    1887770547152490 880375251756 984648801444
    (full_gram_row07_query 32) (full_residual_row07_query 32)
    complete_dot_07_32 (by decide +kernel)

theorem complete_dot_07_33 :
    (∑ k, IntegerResidualGenerated.H0.cnum 7 k * IntegerResidualGenerated.H0.cnum 33 k) = (-45535395695406) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 7 33
    fullFactorRow07 fullFactorRow33 full_factor_row07_query full_factor_row33_query).trans
    (by decide +kernel)

theorem full_entry_07_33 :
    IntegerResidualGenerated.H0.EntryIdentity 7 33 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 7 33
    (-87300526805747190) (-20643119111394) (-45535395695406)
    (full_gram_row07_query 33) (full_residual_row07_query 33)
    complete_dot_07_33 (by decide +kernel)

theorem complete_dot_07_34 :
    (∑ k, IntegerResidualGenerated.H0.cnum 7 k * IntegerResidualGenerated.H0.cnum 34 k) = (-45535390056052) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 7 34
    fullFactorRow07 fullFactorRow34 full_factor_row07_query full_factor_row34_query).trans
    (by decide +kernel)

theorem full_entry_07_34 :
    IntegerResidualGenerated.H0.EntryIdentity 7 34 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 7 34
    (-87300526805747190) (-31454894239548) (-45535390056052)
    (full_gram_row07_query 34) (full_residual_row07_query 34)
    complete_dot_07_34 (by decide +kernel)

theorem complete_dot_07_35 :
    (∑ k, IntegerResidualGenerated.H0.cnum 7 k * IntegerResidualGenerated.H0.cnum 35 k) = 984649772147 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 7 35
    fullFactorRow07 fullFactorRow35 full_factor_row07_query full_factor_row35_query).trans
    (by decide +kernel)

theorem full_entry_07_35 :
    IntegerResidualGenerated.H0.EntryIdentity 7 35 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 7 35
    1887770547152490 (-980657510547) 984649772147
    (full_gram_row07_query 35) (full_residual_row07_query 35)
    complete_dot_07_35 (by decide +kernel)

theorem complete_dot_07_36 :
    (∑ k, IntegerResidualGenerated.H0.cnum 7 k * IntegerResidualGenerated.H0.cnum 36 k) = 984649772147 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 7 36
    fullFactorRow07 fullFactorRow36 full_factor_row07_query full_factor_row36_query).trans
    (by decide +kernel)

theorem full_entry_07_36 :
    IntegerResidualGenerated.H0.EntryIdentity 7 36 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 7 36
    1887770547152490 (-980657510547) 984649772147
    (full_gram_row07_query 36) (full_residual_row07_query 36)
    complete_dot_07_36 (by decide +kernel)

theorem complete_dot_07_37 :
    (∑ k, IntegerResidualGenerated.H0.cnum 7 k * IntegerResidualGenerated.H0.cnum 37 k) = (-94683521063689) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 7 37
    fullFactorRow07 fullFactorRow37 full_factor_row07_query full_factor_row37_query).trans
    (by decide +kernel)

theorem full_entry_07_37 :
    IntegerResidualGenerated.H0.EntryIdentity 7 37 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 7 37
    (-181527332438635040) 8828190574489 (-94683521063689)
    (full_gram_row07_query 37) (full_residual_row07_query 37)
    complete_dot_07_37 (by decide +kernel)

theorem complete_dot_07_38 :
    (∑ k, IntegerResidualGenerated.H0.cnum 7 k * IntegerResidualGenerated.H0.cnum 38 k) = 984645199793 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 7 38
    fullFactorRow07 fullFactorRow38 full_factor_row07_query full_factor_row38_query).trans
    (by decide +kernel)

theorem full_entry_07_38 :
    IntegerResidualGenerated.H0.EntryIdentity 7 38 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 7 38
    1887770547152490 7785464150607 984645199793
    (full_gram_row07_query 38) (full_residual_row07_query 38)
    complete_dot_07_38 (by decide +kernel)

theorem complete_dot_07_39 :
    (∑ k, IntegerResidualGenerated.H0.cnum 7 k * IntegerResidualGenerated.H0.cnum 39 k) = 984648801444 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 7 39
    fullFactorRow07 fullFactorRow39 full_factor_row07_query full_factor_row39_query).trans
    (by decide +kernel)

theorem full_entry_07_39 :
    IntegerResidualGenerated.H0.EntryIdentity 7 39 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 7 39
    1887770547152490 880375251756 984648801444
    (full_gram_row07_query 39) (full_residual_row07_query 39)
    complete_dot_07_39 (by decide +kernel)

theorem complete_dot_07_40 :
    (∑ k, IntegerResidualGenerated.H0.cnum 7 k * IntegerResidualGenerated.H0.cnum 40 k) = (-45535395695406) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 7 40
    fullFactorRow07 fullFactorRow40 full_factor_row07_query full_factor_row40_query).trans
    (by decide +kernel)

theorem full_entry_07_40 :
    IntegerResidualGenerated.H0.EntryIdentity 7 40 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 7 40
    (-87300526805747190) (-20643119111394) (-45535395695406)
    (full_gram_row07_query 40) (full_residual_row07_query 40)
    complete_dot_07_40 (by decide +kernel)

theorem complete_dot_07_41 :
    (∑ k, IntegerResidualGenerated.H0.cnum 7 k * IntegerResidualGenerated.H0.cnum 41 k) = (-45535390056052) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 7 41
    fullFactorRow07 fullFactorRow41 full_factor_row07_query full_factor_row41_query).trans
    (by decide +kernel)

theorem full_entry_07_41 :
    IntegerResidualGenerated.H0.EntryIdentity 7 41 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 7 41
    (-87300526805747190) (-31454894239548) (-45535390056052)
    (full_gram_row07_query 41) (full_residual_row07_query 41)
    complete_dot_07_41 (by decide +kernel)

theorem complete_dot_07_42 :
    (∑ k, IntegerResidualGenerated.H0.cnum 7 k * IntegerResidualGenerated.H0.cnum 42 k) = 984649772147 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 7 42
    fullFactorRow07 fullFactorRow42 full_factor_row07_query full_factor_row42_query).trans
    (by decide +kernel)

theorem full_entry_07_42 :
    IntegerResidualGenerated.H0.EntryIdentity 7 42 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 7 42
    1887770547152490 (-980657510547) 984649772147
    (full_gram_row07_query 42) (full_residual_row07_query 42)
    complete_dot_07_42 (by decide +kernel)

theorem complete_dot_07_43 :
    (∑ k, IntegerResidualGenerated.H0.cnum 7 k * IntegerResidualGenerated.H0.cnum 43 k) = 984649772147 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 7 43
    fullFactorRow07 fullFactorRow43 full_factor_row07_query full_factor_row43_query).trans
    (by decide +kernel)

theorem full_entry_07_43 :
    IntegerResidualGenerated.H0.EntryIdentity 7 43 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 7 43
    1887770547152490 (-980657510547) 984649772147
    (full_gram_row07_query 43) (full_residual_row07_query 43)
    complete_dot_07_43 (by decide +kernel)

theorem complete_dot_07_44 :
    (∑ k, IntegerResidualGenerated.H0.cnum 7 k * IntegerResidualGenerated.H0.cnum 44 k) = (-78723906109814) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 7 44
    fullFactorRow07 fullFactorRow44 full_factor_row07_query full_factor_row44_query).trans
    (by decide +kernel)

theorem full_entry_07_44 :
    IntegerResidualGenerated.H0.EntryIdentity 7 44 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 7 44
    (-150929568841545780) (-17323904269386) (-78723906109814)
    (full_gram_row07_query 44) (full_residual_row07_query 44)
    complete_dot_07_44 (by decide +kernel)

theorem complete_dot_07_45 :
    (∑ k, IntegerResidualGenerated.H0.cnum 7 k * IntegerResidualGenerated.H0.cnum 45 k) = (-78723906109814) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 7 45
    fullFactorRow07 fullFactorRow45 full_factor_row07_query full_factor_row45_query).trans
    (by decide +kernel)

theorem full_entry_07_45 :
    IntegerResidualGenerated.H0.EntryIdentity 7 45 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 7 45
    (-150929568841545780) (-17323904269386) (-78723906109814)
    (full_gram_row07_query 45) (full_residual_row07_query 45)
    complete_dot_07_45 (by decide +kernel)

theorem complete_dot_07_46 :
    (∑ k, IntegerResidualGenerated.H0.cnum 7 k * IntegerResidualGenerated.H0.cnum 46 k) = (-78723906109814) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 7 46
    fullFactorRow07 fullFactorRow46 full_factor_row07_query full_factor_row46_query).trans
    (by decide +kernel)

theorem full_entry_07_46 :
    IntegerResidualGenerated.H0.EntryIdentity 7 46 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 7 46
    (-150929568841545780) (-17323904269386) (-78723906109814)
    (full_gram_row07_query 46) (full_residual_row07_query 46)
    complete_dot_07_46 (by decide +kernel)

theorem complete_dot_07_47 :
    (∑ k, IntegerResidualGenerated.H0.cnum 7 k * IntegerResidualGenerated.H0.cnum 47 k) = (-94683521063689) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 7 47
    fullFactorRow07 fullFactorRow47 full_factor_row07_query full_factor_row47_query).trans
    (by decide +kernel)

theorem full_entry_07_47 :
    IntegerResidualGenerated.H0.EntryIdentity 7 47 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 7 47
    (-181527332438635040) 8828190574489 (-94683521063689)
    (full_gram_row07_query 47) (full_residual_row07_query 47)
    complete_dot_07_47 (by decide +kernel)

theorem complete_dot_07_48 :
    (∑ k, IntegerResidualGenerated.H0.cnum 7 k * IntegerResidualGenerated.H0.cnum 48 k) = 984645199793 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 7 48
    fullFactorRow07 fullFactorRow48 full_factor_row07_query full_factor_row48_query).trans
    (by decide +kernel)

theorem full_entry_07_48 :
    IntegerResidualGenerated.H0.EntryIdentity 7 48 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 7 48
    1887770547152490 7785464150607 984645199793
    (full_gram_row07_query 48) (full_residual_row07_query 48)
    complete_dot_07_48 (by decide +kernel)

theorem complete_dot_07_49 :
    (∑ k, IntegerResidualGenerated.H0.cnum 7 k * IntegerResidualGenerated.H0.cnum 49 k) = 984648801444 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 7 49
    fullFactorRow07 fullFactorRow49 full_factor_row07_query full_factor_row49_query).trans
    (by decide +kernel)

theorem full_entry_07_49 :
    IntegerResidualGenerated.H0.EntryIdentity 7 49 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 7 49
    1887770547152490 880375251756 984648801444
    (full_gram_row07_query 49) (full_residual_row07_query 49)
    complete_dot_07_49 (by decide +kernel)

theorem complete_dot_07_50 :
    (∑ k, IntegerResidualGenerated.H0.cnum 7 k * IntegerResidualGenerated.H0.cnum 50 k) = (-45535395695406) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 7 50
    fullFactorRow07 fullFactorRow50 full_factor_row07_query full_factor_row50_query).trans
    (by decide +kernel)

theorem full_entry_07_50 :
    IntegerResidualGenerated.H0.EntryIdentity 7 50 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 7 50
    (-87300526805747190) (-20643119111394) (-45535395695406)
    (full_gram_row07_query 50) (full_residual_row07_query 50)
    complete_dot_07_50 (by decide +kernel)

theorem complete_dot_07_51 :
    (∑ k, IntegerResidualGenerated.H0.cnum 7 k * IntegerResidualGenerated.H0.cnum 51 k) = (-45535390056052) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 7 51
    fullFactorRow07 fullFactorRow51 full_factor_row07_query full_factor_row51_query).trans
    (by decide +kernel)

theorem full_entry_07_51 :
    IntegerResidualGenerated.H0.EntryIdentity 7 51 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 7 51
    (-87300526805747190) (-31454894239548) (-45535390056052)
    (full_gram_row07_query 51) (full_residual_row07_query 51)
    complete_dot_07_51 (by decide +kernel)

theorem complete_dot_07_52 :
    (∑ k, IntegerResidualGenerated.H0.cnum 7 k * IntegerResidualGenerated.H0.cnum 52 k) = 984649772147 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 7 52
    fullFactorRow07 fullFactorRow52 full_factor_row07_query full_factor_row52_query).trans
    (by decide +kernel)

theorem full_entry_07_52 :
    IntegerResidualGenerated.H0.EntryIdentity 7 52 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 7 52
    1887770547152490 (-980657510547) 984649772147
    (full_gram_row07_query 52) (full_residual_row07_query 52)
    complete_dot_07_52 (by decide +kernel)

theorem complete_dot_07_53 :
    (∑ k, IntegerResidualGenerated.H0.cnum 7 k * IntegerResidualGenerated.H0.cnum 53 k) = 984649772147 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 7 53
    fullFactorRow07 fullFactorRow53 full_factor_row07_query full_factor_row53_query).trans
    (by decide +kernel)

theorem full_entry_07_53 :
    IntegerResidualGenerated.H0.EntryIdentity 7 53 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 7 53
    1887770547152490 (-980657510547) 984649772147
    (full_gram_row07_query 53) (full_residual_row07_query 53)
    complete_dot_07_53 (by decide +kernel)

theorem complete_dot_07_54 :
    (∑ k, IntegerResidualGenerated.H0.cnum 7 k * IntegerResidualGenerated.H0.cnum 54 k) = (-78723906109814) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 7 54
    fullFactorRow07 fullFactorRow54 full_factor_row07_query full_factor_row54_query).trans
    (by decide +kernel)

theorem full_entry_07_54 :
    IntegerResidualGenerated.H0.EntryIdentity 7 54 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 7 54
    (-150929568841545780) (-17323904269386) (-78723906109814)
    (full_gram_row07_query 54) (full_residual_row07_query 54)
    complete_dot_07_54 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_07_31 :
    (∑ k, IntegerResidualGenerated.K0.cnum 7 k * IntegerResidualGenerated.K0.cnum 31 k) = 23843236592058 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 7 31
    fullFactorRow07 fullFactorRow31 full_factor_row07_query full_factor_row31_query).trans
    (by decide +kernel)

theorem full_entry_07_31 :
    IntegerResidualGenerated.K0.EntryIdentity 7 31 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 7 31
    172142765725633560 9945681197166 23843236592058
    (full_gram_row07_query 31) (full_residual_row07_query 31)
    complete_dot_07_31 (by decide +kernel)

theorem complete_dot_07_32 :
    (∑ k, IntegerResidualGenerated.K0.cnum 7 k * IntegerResidualGenerated.K0.cnum 32 k) = 23843236208553 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 7 32
    fullFactorRow07 fullFactorRow32 full_factor_row07_query full_factor_row32_query).trans
    (by decide +kernel)

theorem full_entry_07_32 :
    IntegerResidualGenerated.K0.EntryIdentity 7 32 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 7 32
    172142765725633560 12714500241531 23843236208553
    (full_gram_row07_query 32) (full_residual_row07_query 32)
    complete_dot_07_32 (by decide +kernel)

theorem complete_dot_07_33 :
    (∑ k, IntegerResidualGenerated.K0.cnum 7 k * IntegerResidualGenerated.K0.cnum 33 k) = 17551925337220 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 7 33
    fullFactorRow07 fullFactorRow33 full_factor_row07_query full_factor_row33_query).trans
    (by decide +kernel)

theorem full_entry_07_33 :
    IntegerResidualGenerated.K0.EntryIdentity 7 33 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 7 33
    126720950987036340 34339359488940 17551925337220
    (full_gram_row07_query 33) (full_residual_row07_query 33)
    complete_dot_07_33 (by decide +kernel)

theorem complete_dot_07_34 :
    (∑ k, IntegerResidualGenerated.K0.cnum 7 k * IntegerResidualGenerated.K0.cnum 34 k) = 17551932168149 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 7 34
    fullFactorRow07 fullFactorRow34 full_factor_row07_query full_factor_row34_query).trans
    (by decide +kernel)

theorem full_entry_07_34 :
    IntegerResidualGenerated.K0.EntryIdentity 7 34 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 7 34
    126720950987036340 (-14978397270177) 17551932168149
    (full_gram_row07_query 34) (full_residual_row07_query 34)
    complete_dot_07_34 (by decide +kernel)

theorem complete_dot_07_35 :
    (∑ k, IntegerResidualGenerated.K0.cnum 7 k * IntegerResidualGenerated.K0.cnum 35 k) = 23843238079808 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 7 35
    fullFactorRow07 fullFactorRow35 full_factor_row07_query full_factor_row35_query).trans
    (by decide +kernel)

theorem full_entry_07_35 :
    IntegerResidualGenerated.K0.EntryIdentity 7 35 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 7 35
    172142765725633560 (-795536083584) 23843238079808
    (full_gram_row07_query 35) (full_residual_row07_query 35)
    complete_dot_07_35 (by decide +kernel)

theorem complete_dot_07_36 :
    (∑ k, IntegerResidualGenerated.K0.cnum 7 k * IntegerResidualGenerated.K0.cnum 36 k) = 23843238079808 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 7 36
    fullFactorRow07 fullFactorRow36 full_factor_row07_query full_factor_row36_query).trans
    (by decide +kernel)

theorem full_entry_07_36 :
    IntegerResidualGenerated.K0.EntryIdentity 7 36 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 7 36
    172142765725633560 (-795536083584) 23843238079808
    (full_gram_row07_query 36) (full_residual_row07_query 36)
    complete_dot_07_36 (by decide +kernel)

theorem complete_dot_07_37 :
    (∑ k, IntegerResidualGenerated.K0.cnum 7 k * IntegerResidualGenerated.K0.cnum 37 k) = (-88279387109439) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 7 37
    fullFactorRow07 fullFactorRow37 full_factor_row07_query full_factor_row37_query).trans
    (by decide +kernel)

theorem full_entry_07_37 :
    IntegerResidualGenerated.K0.EntryIdentity 7 37 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 7 37
    (-637357154710120020) (-19200844282653) (-88279387109439)
    (full_gram_row07_query 37) (full_residual_row07_query 37)
    complete_dot_07_37 (by decide +kernel)

theorem complete_dot_07_38 :
    (∑ k, IntegerResidualGenerated.K0.cnum 7 k * IntegerResidualGenerated.K0.cnum 38 k) = 23843236592058 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 7 38
    fullFactorRow07 fullFactorRow38 full_factor_row07_query full_factor_row38_query).trans
    (by decide +kernel)

theorem full_entry_07_38 :
    IntegerResidualGenerated.K0.EntryIdentity 7 38 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 7 38
    172142765725633560 9945681197166 23843236592058
    (full_gram_row07_query 38) (full_residual_row07_query 38)
    complete_dot_07_38 (by decide +kernel)

theorem complete_dot_07_39 :
    (∑ k, IntegerResidualGenerated.K0.cnum 7 k * IntegerResidualGenerated.K0.cnum 39 k) = 23843236208553 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 7 39
    fullFactorRow07 fullFactorRow39 full_factor_row07_query full_factor_row39_query).trans
    (by decide +kernel)

theorem full_entry_07_39 :
    IntegerResidualGenerated.K0.EntryIdentity 7 39 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 7 39
    172142765725633560 12714500241531 23843236208553
    (full_gram_row07_query 39) (full_residual_row07_query 39)
    complete_dot_07_39 (by decide +kernel)

theorem complete_dot_07_40 :
    (∑ k, IntegerResidualGenerated.K0.cnum 7 k * IntegerResidualGenerated.K0.cnum 40 k) = 17551925337220 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 7 40
    fullFactorRow07 fullFactorRow40 full_factor_row07_query full_factor_row40_query).trans
    (by decide +kernel)

theorem full_entry_07_40 :
    IntegerResidualGenerated.K0.EntryIdentity 7 40 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 7 40
    126720950987036340 34339359488940 17551925337220
    (full_gram_row07_query 40) (full_residual_row07_query 40)
    complete_dot_07_40 (by decide +kernel)

theorem complete_dot_07_41 :
    (∑ k, IntegerResidualGenerated.K0.cnum 7 k * IntegerResidualGenerated.K0.cnum 41 k) = 17551932168149 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 7 41
    fullFactorRow07 fullFactorRow41 full_factor_row07_query full_factor_row41_query).trans
    (by decide +kernel)

theorem full_entry_07_41 :
    IntegerResidualGenerated.K0.EntryIdentity 7 41 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 7 41
    126720950987036340 (-14978397270177) 17551932168149
    (full_gram_row07_query 41) (full_residual_row07_query 41)
    complete_dot_07_41 (by decide +kernel)

theorem complete_dot_07_42 :
    (∑ k, IntegerResidualGenerated.K0.cnum 7 k * IntegerResidualGenerated.K0.cnum 42 k) = 23843238079808 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 7 42
    fullFactorRow07 fullFactorRow42 full_factor_row07_query full_factor_row42_query).trans
    (by decide +kernel)

theorem full_entry_07_42 :
    IntegerResidualGenerated.K0.EntryIdentity 7 42 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 7 42
    172142765725633560 (-795536083584) 23843238079808
    (full_gram_row07_query 42) (full_residual_row07_query 42)
    complete_dot_07_42 (by decide +kernel)

theorem complete_dot_07_43 :
    (∑ k, IntegerResidualGenerated.K0.cnum 7 k * IntegerResidualGenerated.K0.cnum 43 k) = 23843238079808 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 7 43
    fullFactorRow07 fullFactorRow43 full_factor_row07_query full_factor_row43_query).trans
    (by decide +kernel)

theorem full_entry_07_43 :
    IntegerResidualGenerated.K0.EntryIdentity 7 43 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 7 43
    172142765725633560 (-795536083584) 23843238079808
    (full_gram_row07_query 43) (full_residual_row07_query 43)
    complete_dot_07_43 (by decide +kernel)

theorem complete_dot_07_44 :
    (∑ k, IntegerResidualGenerated.K0.cnum 7 k * IntegerResidualGenerated.K0.cnum 44 k) = 57589066701909 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 7 44
    fullFactorRow07 fullFactorRow44 full_factor_row07_query full_factor_row44_query).trans
    (by decide +kernel)

theorem full_entry_07_44 :
    IntegerResidualGenerated.K0.EntryIdentity 7 44 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 7 44
    415779953383582884 (-35486058762657) 57589066701909
    (full_gram_row07_query 44) (full_residual_row07_query 44)
    complete_dot_07_44 (by decide +kernel)

theorem complete_dot_07_45 :
    (∑ k, IntegerResidualGenerated.K0.cnum 7 k * IntegerResidualGenerated.K0.cnum 45 k) = 57589066701909 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 7 45
    fullFactorRow07 fullFactorRow45 full_factor_row07_query full_factor_row45_query).trans
    (by decide +kernel)

theorem full_entry_07_45 :
    IntegerResidualGenerated.K0.EntryIdentity 7 45 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 7 45
    415779953383582884 (-35486058762657) 57589066701909
    (full_gram_row07_query 45) (full_residual_row07_query 45)
    complete_dot_07_45 (by decide +kernel)

theorem complete_dot_07_46 :
    (∑ k, IntegerResidualGenerated.K0.cnum 7 k * IntegerResidualGenerated.K0.cnum 46 k) = 57589066701909 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 7 46
    fullFactorRow07 fullFactorRow46 full_factor_row07_query full_factor_row46_query).trans
    (by decide +kernel)

theorem full_entry_07_46 :
    IntegerResidualGenerated.K0.EntryIdentity 7 46 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 7 46
    415779953383582884 (-35486058762657) 57589066701909
    (full_gram_row07_query 46) (full_residual_row07_query 46)
    complete_dot_07_46 (by decide +kernel)

theorem complete_dot_07_47 :
    (∑ k, IntegerResidualGenerated.K0.cnum 7 k * IntegerResidualGenerated.K0.cnum 47 k) = (-88279387109439) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 7 47
    fullFactorRow07 fullFactorRow47 full_factor_row07_query full_factor_row47_query).trans
    (by decide +kernel)

theorem full_entry_07_47 :
    IntegerResidualGenerated.K0.EntryIdentity 7 47 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 7 47
    (-637357154710120020) (-19200844282653) (-88279387109439)
    (full_gram_row07_query 47) (full_residual_row07_query 47)
    complete_dot_07_47 (by decide +kernel)

theorem complete_dot_07_48 :
    (∑ k, IntegerResidualGenerated.K0.cnum 7 k * IntegerResidualGenerated.K0.cnum 48 k) = 23843236592058 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 7 48
    fullFactorRow07 fullFactorRow48 full_factor_row07_query full_factor_row48_query).trans
    (by decide +kernel)

theorem full_entry_07_48 :
    IntegerResidualGenerated.K0.EntryIdentity 7 48 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 7 48
    172142765725633560 9945681197166 23843236592058
    (full_gram_row07_query 48) (full_residual_row07_query 48)
    complete_dot_07_48 (by decide +kernel)

theorem complete_dot_07_49 :
    (∑ k, IntegerResidualGenerated.K0.cnum 7 k * IntegerResidualGenerated.K0.cnum 49 k) = 23843236208553 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 7 49
    fullFactorRow07 fullFactorRow49 full_factor_row07_query full_factor_row49_query).trans
    (by decide +kernel)

theorem full_entry_07_49 :
    IntegerResidualGenerated.K0.EntryIdentity 7 49 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 7 49
    172142765725633560 12714500241531 23843236208553
    (full_gram_row07_query 49) (full_residual_row07_query 49)
    complete_dot_07_49 (by decide +kernel)

theorem complete_dot_07_50 :
    (∑ k, IntegerResidualGenerated.K0.cnum 7 k * IntegerResidualGenerated.K0.cnum 50 k) = 17551925337220 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 7 50
    fullFactorRow07 fullFactorRow50 full_factor_row07_query full_factor_row50_query).trans
    (by decide +kernel)

theorem full_entry_07_50 :
    IntegerResidualGenerated.K0.EntryIdentity 7 50 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 7 50
    126720950987036340 34339359488940 17551925337220
    (full_gram_row07_query 50) (full_residual_row07_query 50)
    complete_dot_07_50 (by decide +kernel)

theorem complete_dot_07_51 :
    (∑ k, IntegerResidualGenerated.K0.cnum 7 k * IntegerResidualGenerated.K0.cnum 51 k) = 17551932168149 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 7 51
    fullFactorRow07 fullFactorRow51 full_factor_row07_query full_factor_row51_query).trans
    (by decide +kernel)

theorem full_entry_07_51 :
    IntegerResidualGenerated.K0.EntryIdentity 7 51 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 7 51
    126720950987036340 (-14978397270177) 17551932168149
    (full_gram_row07_query 51) (full_residual_row07_query 51)
    complete_dot_07_51 (by decide +kernel)

theorem complete_dot_07_52 :
    (∑ k, IntegerResidualGenerated.K0.cnum 7 k * IntegerResidualGenerated.K0.cnum 52 k) = 23843238079808 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 7 52
    fullFactorRow07 fullFactorRow52 full_factor_row07_query full_factor_row52_query).trans
    (by decide +kernel)

theorem full_entry_07_52 :
    IntegerResidualGenerated.K0.EntryIdentity 7 52 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 7 52
    172142765725633560 (-795536083584) 23843238079808
    (full_gram_row07_query 52) (full_residual_row07_query 52)
    complete_dot_07_52 (by decide +kernel)

theorem complete_dot_07_53 :
    (∑ k, IntegerResidualGenerated.K0.cnum 7 k * IntegerResidualGenerated.K0.cnum 53 k) = 23843238079808 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 7 53
    fullFactorRow07 fullFactorRow53 full_factor_row07_query full_factor_row53_query).trans
    (by decide +kernel)

theorem full_entry_07_53 :
    IntegerResidualGenerated.K0.EntryIdentity 7 53 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 7 53
    172142765725633560 (-795536083584) 23843238079808
    (full_gram_row07_query 53) (full_residual_row07_query 53)
    complete_dot_07_53 (by decide +kernel)

theorem complete_dot_07_54 :
    (∑ k, IntegerResidualGenerated.K0.cnum 7 k * IntegerResidualGenerated.K0.cnum 54 k) = 57589066701909 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 7 54
    fullFactorRow07 fullFactorRow54 full_factor_row07_query full_factor_row54_query).trans
    (by decide +kernel)

theorem full_entry_07_54 :
    IntegerResidualGenerated.K0.EntryIdentity 7 54 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 7 54
    415779953383582884 (-35486058762657) 57589066701909
    (full_gram_row07_query 54) (full_residual_row07_query 54)
    complete_dot_07_54 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
