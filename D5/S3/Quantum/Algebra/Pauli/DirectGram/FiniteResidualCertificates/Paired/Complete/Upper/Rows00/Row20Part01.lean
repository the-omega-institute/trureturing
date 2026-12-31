/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows00/Row20Part01
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows00/Row20Part01.PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.complete_dot_20_44
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row20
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Gram.Row20
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Residual.Row20
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow66
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Pilot
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row66

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_dot_20_44 :
    (∑ k, IntegerResidualGenerated.H0.cnum 20 k * IntegerResidualGenerated.H0.cnum 44 k) = (-45535418757966) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 20 44
    fullFactorRow20 fullFactorRow44 full_factor_row20_query full_factor_row44_query).trans
    (by decide +kernel)

theorem full_entry_20_44 :
    IntegerResidualGenerated.H0.EntryIdentity 20 44 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 20 44
    (-87300526805747190) 23572443983166 (-45535418757966)
    (full_gram_row20_query 44) (full_residual_row20_query 44)
    complete_dot_20_44 (by decide +kernel)

theorem complete_dot_20_45 :
    (∑ k, IntegerResidualGenerated.H0.cnum 20 k * IntegerResidualGenerated.H0.cnum 45 k) = 984650177207 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 20 45
    fullFactorRow20 fullFactorRow45 full_factor_row20_query full_factor_row45_query).trans
    (by decide +kernel)

theorem full_entry_20_45 :
    IntegerResidualGenerated.H0.EntryIdentity 20 45 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 20 45
    1887770547152490 (-1757238947607) 984650177207
    (full_gram_row20_query 45) (full_residual_row20_query 45)
    complete_dot_20_45 (by decide +kernel)

theorem complete_dot_20_46 :
    (∑ k, IntegerResidualGenerated.H0.cnum 20 k * IntegerResidualGenerated.H0.cnum 46 k) = 984650177207 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 20 46
    fullFactorRow20 fullFactorRow46 full_factor_row20_query full_factor_row46_query).trans
    (by decide +kernel)

theorem full_entry_20_46 :
    IntegerResidualGenerated.H0.EntryIdentity 20 46 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 20 46
    1887770547152490 (-1757238947607) 984650177207
    (full_gram_row20_query 46) (full_residual_row20_query 46)
    complete_dot_20_46 (by decide +kernel)

theorem complete_dot_20_47 :
    (∑ k, IntegerResidualGenerated.H0.cnum 20 k * IntegerResidualGenerated.H0.cnum 47 k) = (-94683535124224) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 20 47
    fullFactorRow20 fullFactorRow47 full_factor_row20_query full_factor_row47_query).trans
    (by decide +kernel)

theorem full_entry_20_47 :
    IntegerResidualGenerated.H0.EntryIdentity 20 47 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 20 47
    (-181527332438635040) 35785062337024 (-94683535124224)
    (full_gram_row20_query 47) (full_residual_row20_query 47)
    complete_dot_20_47 (by decide +kernel)

theorem complete_dot_20_48 :
    (∑ k, IntegerResidualGenerated.H0.cnum 20 k * IntegerResidualGenerated.H0.cnum 48 k) = (-78723908973886) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 20 48
    fullFactorRow20 fullFactorRow48 full_factor_row20_query full_factor_row48_query).trans
    (by decide +kernel)

theorem full_entry_20_48 :
    IntegerResidualGenerated.H0.EntryIdentity 20 48 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 20 48
    (-150929568841545780) (-11832902566914) (-78723908973886)
    (full_gram_row20_query 48) (full_residual_row20_query 48)
    complete_dot_20_48 (by decide +kernel)

theorem complete_dot_20_49 :
    (∑ k, IntegerResidualGenerated.H0.cnum 20 k * IntegerResidualGenerated.H0.cnum 49 k) = (-78723904851770) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 20 49
    fullFactorRow20 fullFactorRow49 full_factor_row20_query full_factor_row49_query).trans
    (by decide +kernel)

theorem full_entry_20_49 :
    IntegerResidualGenerated.H0.EntryIdentity 20 49 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 20 49
    (-150929568841545780) (-19735827484230) (-78723904851770)
    (full_gram_row20_query 49) (full_residual_row20_query 49)
    complete_dot_20_49 (by decide +kernel)

theorem complete_dot_20_50 :
    (∑ k, IntegerResidualGenerated.H0.cnum 20 k * IntegerResidualGenerated.H0.cnum 50 k) = (-78723910154803) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 20 50
    fullFactorRow20 fullFactorRow50 full_factor_row20_query full_factor_row50_query).trans
    (by decide +kernel)

theorem full_entry_20_50 :
    IntegerResidualGenerated.H0.EntryIdentity 20 50 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 20 50
    (-150929568841545780) (-9568847313597) (-78723910154803)
    (full_gram_row20_query 50) (full_residual_row20_query 50)
    complete_dot_20_50 (by decide +kernel)

theorem complete_dot_20_51 :
    (∑ k, IntegerResidualGenerated.H0.cnum 20 k * IntegerResidualGenerated.H0.cnum 51 k) = (-45535401976043) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 20 51
    fullFactorRow20 fullFactorRow51 full_factor_row20_query full_factor_row51_query).trans
    (by decide +kernel)

theorem full_entry_20_51 :
    IntegerResidualGenerated.H0.EntryIdentity 20 51 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 20 51
    (-87300526805747190) (-8601875574357) (-45535401976043)
    (full_gram_row20_query 51) (full_residual_row20_query 51)
    complete_dot_20_51 (by decide +kernel)

theorem complete_dot_20_52 :
    (∑ k, IntegerResidualGenerated.H0.cnum 20 k * IntegerResidualGenerated.H0.cnum 52 k) = 984661996221 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 20 52
    fullFactorRow20 fullFactorRow52 full_factor_row20_query full_factor_row52_query).trans
    (by decide +kernel)

theorem full_entry_20_52 :
    IntegerResidualGenerated.H0.EntryIdentity 20 52 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 20 52
    1887770547152490 (-24416664407421) 984661996221
    (full_gram_row20_query 52) (full_residual_row20_query 52)
    complete_dot_20_52 (by decide +kernel)

theorem complete_dot_20_53 :
    (∑ k, IntegerResidualGenerated.H0.cnum 20 k * IntegerResidualGenerated.H0.cnum 53 k) = 984659860392 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 20 53
    fullFactorRow20 fullFactorRow53 full_factor_row20_query full_factor_row53_query).trans
    (by decide +kernel)

theorem full_entry_20_53 :
    IntegerResidualGenerated.H0.EntryIdentity 20 53 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 20 53
    1887770547152490 (-20321850912792) 984659860392
    (full_gram_row20_query 53) (full_residual_row20_query 53)
    complete_dot_20_53 (by decide +kernel)

theorem complete_dot_20_54 :
    (∑ k, IntegerResidualGenerated.H0.cnum 20 k * IntegerResidualGenerated.H0.cnum 54 k) = (-45535418757966) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 20 54
    fullFactorRow20 fullFactorRow54 full_factor_row20_query full_factor_row54_query).trans
    (by decide +kernel)

theorem full_entry_20_54 :
    IntegerResidualGenerated.H0.EntryIdentity 20 54 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 20 54
    (-87300526805747190) 23572443983166 (-45535418757966)
    (full_gram_row20_query 54) (full_residual_row20_query 54)
    complete_dot_20_54 (by decide +kernel)

theorem complete_dot_20_55 :
    (∑ k, IntegerResidualGenerated.H0.cnum 20 k * IntegerResidualGenerated.H0.cnum 55 k) = 984650177207 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 20 55
    fullFactorRow20 fullFactorRow55 full_factor_row20_query full_factor_row55_query).trans
    (by decide +kernel)

theorem full_entry_20_55 :
    IntegerResidualGenerated.H0.EntryIdentity 20 55 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 20 55
    1887770547152490 (-1757238947607) 984650177207
    (full_gram_row20_query 55) (full_residual_row20_query 55)
    complete_dot_20_55 (by decide +kernel)

theorem complete_dot_20_56 :
    (∑ k, IntegerResidualGenerated.H0.cnum 20 k * IntegerResidualGenerated.H0.cnum 56 k) = 984650177207 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 20 56
    fullFactorRow20 fullFactorRow56 full_factor_row20_query full_factor_row56_query).trans
    (by decide +kernel)

theorem full_entry_20_56 :
    IntegerResidualGenerated.H0.EntryIdentity 20 56 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 20 56
    1887770547152490 (-1757238947607) 984650177207
    (full_gram_row20_query 56) (full_residual_row20_query 56)
    complete_dot_20_56 (by decide +kernel)

theorem complete_dot_20_57 :
    (∑ k, IntegerResidualGenerated.H0.cnum 20 k * IntegerResidualGenerated.H0.cnum 57 k) = (-94683535124224) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 20 57
    fullFactorRow20 fullFactorRow57 full_factor_row20_query full_factor_row57_query).trans
    (by decide +kernel)

theorem full_entry_20_57 :
    IntegerResidualGenerated.H0.EntryIdentity 20 57 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 20 57
    (-181527332438635040) 35785062337024 (-94683535124224)
    (full_gram_row20_query 57) (full_residual_row20_query 57)
    complete_dot_20_57 (by decide +kernel)

theorem complete_dot_20_58 :
    (∑ k, IntegerResidualGenerated.H0.cnum 20 k * IntegerResidualGenerated.H0.cnum 58 k) = (-78723908973886) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 20 58
    fullFactorRow20 fullFactorRow58 full_factor_row20_query full_factor_row58_query).trans
    (by decide +kernel)

theorem full_entry_20_58 :
    IntegerResidualGenerated.H0.EntryIdentity 20 58 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 20 58
    (-150929568841545780) (-11832902566914) (-78723908973886)
    (full_gram_row20_query 58) (full_residual_row20_query 58)
    complete_dot_20_58 (by decide +kernel)

theorem complete_dot_20_59 :
    (∑ k, IntegerResidualGenerated.H0.cnum 20 k * IntegerResidualGenerated.H0.cnum 59 k) = (-78723904851770) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 20 59
    fullFactorRow20 fullFactorRow59 full_factor_row20_query full_factor_row59_query).trans
    (by decide +kernel)

theorem full_entry_20_59 :
    IntegerResidualGenerated.H0.EntryIdentity 20 59 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 20 59
    (-150929568841545780) (-19735827484230) (-78723904851770)
    (full_gram_row20_query 59) (full_residual_row20_query 59)
    complete_dot_20_59 (by decide +kernel)

theorem complete_dot_20_60 :
    (∑ k, IntegerResidualGenerated.H0.cnum 20 k * IntegerResidualGenerated.H0.cnum 60 k) = (-78723910154803) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 20 60
    fullFactorRow20 fullFactorRow60 full_factor_row20_query full_factor_row60_query).trans
    (by decide +kernel)

theorem full_entry_20_60 :
    IntegerResidualGenerated.H0.EntryIdentity 20 60 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 20 60
    (-150929568841545780) (-9568847313597) (-78723910154803)
    (full_gram_row20_query 60) (full_residual_row20_query 60)
    complete_dot_20_60 (by decide +kernel)

theorem complete_dot_20_61 :
    (∑ k, IntegerResidualGenerated.H0.cnum 20 k * IntegerResidualGenerated.H0.cnum 61 k) = (-45535401976043) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 20 61
    fullFactorRow20 fullFactorRow61 full_factor_row20_query full_factor_row61_query).trans
    (by decide +kernel)

theorem full_entry_20_61 :
    IntegerResidualGenerated.H0.EntryIdentity 20 61 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 20 61
    (-87300526805747190) (-8601875574357) (-45535401976043)
    (full_gram_row20_query 61) (full_residual_row20_query 61)
    complete_dot_20_61 (by decide +kernel)

theorem complete_dot_20_62 :
    (∑ k, IntegerResidualGenerated.H0.cnum 20 k * IntegerResidualGenerated.H0.cnum 62 k) = 984661996221 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 20 62
    fullFactorRow20 fullFactorRow62 full_factor_row20_query full_factor_row62_query).trans
    (by decide +kernel)

theorem full_entry_20_62 :
    IntegerResidualGenerated.H0.EntryIdentity 20 62 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 20 62
    1887770547152490 (-24416664407421) 984661996221
    (full_gram_row20_query 62) (full_residual_row20_query 62)
    complete_dot_20_62 (by decide +kernel)

theorem complete_dot_20_63 :
    (∑ k, IntegerResidualGenerated.H0.cnum 20 k * IntegerResidualGenerated.H0.cnum 63 k) = 984659860392 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 20 63
    fullFactorRow20 fullFactorRow63 full_factor_row20_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_20_63 :
    IntegerResidualGenerated.H0.EntryIdentity 20 63 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 20 63
    1887770547152490 (-20321850912792) 984659860392
    (full_gram_row20_query 63) (full_residual_row20_query 63)
    complete_dot_20_63 (by decide +kernel)

theorem complete_dot_20_64 :
    (∑ k, IntegerResidualGenerated.H0.cnum 20 k * IntegerResidualGenerated.H0.cnum 64 k) = (-45535418757966) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 20 64
    fullFactorRow20 fullFactorRow64 full_factor_row20_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_20_64 :
    IntegerResidualGenerated.H0.EntryIdentity 20 64 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 20 64
    (-87300526805747190) 23572443983166 (-45535418757966)
    (full_gram_row20_query 64) (full_residual_row20_query 64)
    complete_dot_20_64 (by decide +kernel)

theorem complete_dot_20_65 :
    (∑ k, IntegerResidualGenerated.H0.cnum 20 k * IntegerResidualGenerated.H0.cnum 65 k) = 984650177207 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 20 65
    fullFactorRow20 factorRow65 full_factor_row20_query factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_20_65 :
    IntegerResidualGenerated.H0.EntryIdentity 20 65 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 20 65
    1887770547152490 (-1757238947607) 984650177207
    (full_gram_row20_query 65) (full_residual_row20_query 65)
    complete_dot_20_65 (by decide +kernel)

theorem complete_dot_20_66 :
    (∑ k, IntegerResidualGenerated.H0.cnum 20 k * IntegerResidualGenerated.H0.cnum 66 k) = 984650177207 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 20 66
    fullFactorRow20 factorRow66 full_factor_row20_query factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_20_66 :
    IntegerResidualGenerated.H0.EntryIdentity 20 66 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 20 66
    1887770547152490 (-1757238947607) 984650177207
    (full_gram_row20_query 66) (full_residual_row20_query 66)
    complete_dot_20_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_20_44 :
    (∑ k, IntegerResidualGenerated.K0.cnum 20 k * IntegerResidualGenerated.K0.cnum 44 k) = 17551926432358 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 20 44
    fullFactorRow20 fullFactorRow44 full_factor_row20_query full_factor_row44_query).trans
    (by decide +kernel)

theorem full_entry_20_44 :
    IntegerResidualGenerated.K0.EntryIdentity 20 44 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 20 44
    126720950987036340 26432711725266 17551926432358
    (full_gram_row20_query 44) (full_residual_row20_query 44)
    complete_dot_20_44 (by decide +kernel)

theorem complete_dot_20_45 :
    (∑ k, IntegerResidualGenerated.K0.cnum 20 k * IntegerResidualGenerated.K0.cnum 45 k) = 23843231628441 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 20 45
    fullFactorRow20 fullFactorRow45 full_factor_row20_query full_factor_row45_query).trans
    (by decide +kernel)

theorem full_entry_20_45 :
    IntegerResidualGenerated.K0.EntryIdentity 20 45 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 20 45
    172142765725633560 45781869196107 23843231628441
    (full_gram_row20_query 45) (full_residual_row20_query 45)
    complete_dot_20_45 (by decide +kernel)

theorem complete_dot_20_46 :
    (∑ k, IntegerResidualGenerated.K0.cnum 20 k * IntegerResidualGenerated.K0.cnum 46 k) = 23843231628441 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 20 46
    fullFactorRow20 fullFactorRow46 full_factor_row20_query full_factor_row46_query).trans
    (by decide +kernel)

theorem full_entry_20_46 :
    IntegerResidualGenerated.K0.EntryIdentity 20 46 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 20 46
    172142765725633560 45781869196107 23843231628441
    (full_gram_row20_query 46) (full_residual_row20_query 46)
    complete_dot_20_46 (by decide +kernel)

theorem complete_dot_20_47 :
    (∑ k, IntegerResidualGenerated.K0.cnum 20 k * IntegerResidualGenerated.K0.cnum 47 k) = (-88279379613751) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 20 47
    fullFactorRow20 fullFactorRow47 full_factor_row20_query full_factor_row47_query).trans
    (by decide +kernel)

theorem full_entry_20_47 :
    IntegerResidualGenerated.K0.EntryIdentity 20 47 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 20 47
    (-637357154710120020) (-73318010121477) (-88279379613751)
    (full_gram_row20_query 47) (full_residual_row20_query 47)
    complete_dot_20_47 (by decide +kernel)

theorem complete_dot_20_48 :
    (∑ k, IntegerResidualGenerated.K0.cnum 20 k * IntegerResidualGenerated.K0.cnum 48 k) = 57589054944449 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 20 48
    fullFactorRow20 fullFactorRow48 full_factor_row20_query full_factor_row48_query).trans
    (by decide +kernel)

theorem full_entry_20_48 :
    IntegerResidualGenerated.K0.EntryIdentity 20 48 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 20 48
    415779953383582884 49400133493923 57589054944449
    (full_gram_row20_query 48) (full_residual_row20_query 48)
    complete_dot_20_48 (by decide +kernel)

theorem complete_dot_20_49 :
    (∑ k, IntegerResidualGenerated.K0.cnum 20 k * IntegerResidualGenerated.K0.cnum 49 k) = 57589052196290 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 20 49
    fullFactorRow20 fullFactorRow49 full_factor_row20_query full_factor_row49_query).trans
    (by decide +kernel)

theorem full_entry_20_49 :
    IntegerResidualGenerated.K0.EntryIdentity 20 49 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 20 49
    415779953383582884 69241217641830 57589052196290
    (full_gram_row20_query 49) (full_residual_row20_query 49)
    complete_dot_20_49 (by decide +kernel)

theorem complete_dot_20_50 :
    (∑ k, IntegerResidualGenerated.K0.cnum 20 k * IntegerResidualGenerated.K0.cnum 50 k) = 57589054031444 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 20 50
    fullFactorRow20 fullFactorRow50 full_factor_row20_query full_factor_row50_query).trans
    (by decide +kernel)

theorem full_entry_20_50 :
    IntegerResidualGenerated.K0.EntryIdentity 20 50 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 20 50
    415779953383582884 55991822341788 57589054031444
    (full_gram_row20_query 50) (full_residual_row20_query 50)
    complete_dot_20_50 (by decide +kernel)

theorem complete_dot_20_51 :
    (∑ k, IntegerResidualGenerated.K0.cnum 20 k * IntegerResidualGenerated.K0.cnum 51 k) = 17551932956425 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 20 51
    fullFactorRow20 fullFactorRow51 full_factor_row20_query full_factor_row51_query).trans
    (by decide +kernel)

theorem full_entry_20_51 :
    IntegerResidualGenerated.K0.EntryIdentity 20 51 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 20 51
    126720950987036340 (-20669571051525) 17551932956425
    (full_gram_row20_query 51) (full_residual_row20_query 51)
    complete_dot_20_51 (by decide +kernel)

theorem complete_dot_20_52 :
    (∑ k, IntegerResidualGenerated.K0.cnum 20 k * IntegerResidualGenerated.K0.cnum 52 k) = 23843235654288 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 20 52
    fullFactorRow20 fullFactorRow52 full_factor_row20_query full_factor_row52_query).trans
    (by decide +kernel)

theorem full_entry_20_52 :
    IntegerResidualGenerated.K0.EntryIdentity 20 52 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 20 52
    172142765725633560 16716167723376 23843235654288
    (full_gram_row20_query 52) (full_residual_row20_query 52)
    complete_dot_20_52 (by decide +kernel)

theorem complete_dot_20_53 :
    (∑ k, IntegerResidualGenerated.K0.cnum 20 k * IntegerResidualGenerated.K0.cnum 53 k) = 23843238562869 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 20 53
    fullFactorRow20 fullFactorRow53 full_factor_row20_query full_factor_row53_query).trans
    (by decide +kernel)

theorem full_entry_20_53 :
    IntegerResidualGenerated.K0.EntryIdentity 20 53 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 20 53
    172142765725633560 (-4283126848737) 23843238562869
    (full_gram_row20_query 53) (full_residual_row20_query 53)
    complete_dot_20_53 (by decide +kernel)

theorem complete_dot_20_54 :
    (∑ k, IntegerResidualGenerated.K0.cnum 20 k * IntegerResidualGenerated.K0.cnum 54 k) = 17551926432358 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 20 54
    fullFactorRow20 fullFactorRow54 full_factor_row20_query full_factor_row54_query).trans
    (by decide +kernel)

theorem full_entry_20_54 :
    IntegerResidualGenerated.K0.EntryIdentity 20 54 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 20 54
    126720950987036340 26432711725266 17551926432358
    (full_gram_row20_query 54) (full_residual_row20_query 54)
    complete_dot_20_54 (by decide +kernel)

theorem complete_dot_20_55 :
    (∑ k, IntegerResidualGenerated.K0.cnum 20 k * IntegerResidualGenerated.K0.cnum 55 k) = 23843231628441 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 20 55
    fullFactorRow20 fullFactorRow55 full_factor_row20_query full_factor_row55_query).trans
    (by decide +kernel)

theorem full_entry_20_55 :
    IntegerResidualGenerated.K0.EntryIdentity 20 55 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 20 55
    172142765725633560 45781869196107 23843231628441
    (full_gram_row20_query 55) (full_residual_row20_query 55)
    complete_dot_20_55 (by decide +kernel)

theorem complete_dot_20_56 :
    (∑ k, IntegerResidualGenerated.K0.cnum 20 k * IntegerResidualGenerated.K0.cnum 56 k) = 23843231628441 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 20 56
    fullFactorRow20 fullFactorRow56 full_factor_row20_query full_factor_row56_query).trans
    (by decide +kernel)

theorem full_entry_20_56 :
    IntegerResidualGenerated.K0.EntryIdentity 20 56 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 20 56
    172142765725633560 45781869196107 23843231628441
    (full_gram_row20_query 56) (full_residual_row20_query 56)
    complete_dot_20_56 (by decide +kernel)

theorem complete_dot_20_57 :
    (∑ k, IntegerResidualGenerated.K0.cnum 20 k * IntegerResidualGenerated.K0.cnum 57 k) = (-88279379613751) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 20 57
    fullFactorRow20 fullFactorRow57 full_factor_row20_query full_factor_row57_query).trans
    (by decide +kernel)

theorem full_entry_20_57 :
    IntegerResidualGenerated.K0.EntryIdentity 20 57 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 20 57
    (-637357154710120020) (-73318010121477) (-88279379613751)
    (full_gram_row20_query 57) (full_residual_row20_query 57)
    complete_dot_20_57 (by decide +kernel)

theorem complete_dot_20_58 :
    (∑ k, IntegerResidualGenerated.K0.cnum 20 k * IntegerResidualGenerated.K0.cnum 58 k) = 57589054944449 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 20 58
    fullFactorRow20 fullFactorRow58 full_factor_row20_query full_factor_row58_query).trans
    (by decide +kernel)

theorem full_entry_20_58 :
    IntegerResidualGenerated.K0.EntryIdentity 20 58 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 20 58
    415779953383582884 49400133493923 57589054944449
    (full_gram_row20_query 58) (full_residual_row20_query 58)
    complete_dot_20_58 (by decide +kernel)

theorem complete_dot_20_59 :
    (∑ k, IntegerResidualGenerated.K0.cnum 20 k * IntegerResidualGenerated.K0.cnum 59 k) = 57589052196290 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 20 59
    fullFactorRow20 fullFactorRow59 full_factor_row20_query full_factor_row59_query).trans
    (by decide +kernel)

theorem full_entry_20_59 :
    IntegerResidualGenerated.K0.EntryIdentity 20 59 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 20 59
    415779953383582884 69241217641830 57589052196290
    (full_gram_row20_query 59) (full_residual_row20_query 59)
    complete_dot_20_59 (by decide +kernel)

theorem complete_dot_20_60 :
    (∑ k, IntegerResidualGenerated.K0.cnum 20 k * IntegerResidualGenerated.K0.cnum 60 k) = 57589054031444 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 20 60
    fullFactorRow20 fullFactorRow60 full_factor_row20_query full_factor_row60_query).trans
    (by decide +kernel)

theorem full_entry_20_60 :
    IntegerResidualGenerated.K0.EntryIdentity 20 60 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 20 60
    415779953383582884 55991822341788 57589054031444
    (full_gram_row20_query 60) (full_residual_row20_query 60)
    complete_dot_20_60 (by decide +kernel)

theorem complete_dot_20_61 :
    (∑ k, IntegerResidualGenerated.K0.cnum 20 k * IntegerResidualGenerated.K0.cnum 61 k) = 17551932956425 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 20 61
    fullFactorRow20 fullFactorRow61 full_factor_row20_query full_factor_row61_query).trans
    (by decide +kernel)

theorem full_entry_20_61 :
    IntegerResidualGenerated.K0.EntryIdentity 20 61 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 20 61
    126720950987036340 (-20669571051525) 17551932956425
    (full_gram_row20_query 61) (full_residual_row20_query 61)
    complete_dot_20_61 (by decide +kernel)

theorem complete_dot_20_62 :
    (∑ k, IntegerResidualGenerated.K0.cnum 20 k * IntegerResidualGenerated.K0.cnum 62 k) = 23843235654288 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 20 62
    fullFactorRow20 fullFactorRow62 full_factor_row20_query full_factor_row62_query).trans
    (by decide +kernel)

theorem full_entry_20_62 :
    IntegerResidualGenerated.K0.EntryIdentity 20 62 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 20 62
    172142765725633560 16716167723376 23843235654288
    (full_gram_row20_query 62) (full_residual_row20_query 62)
    complete_dot_20_62 (by decide +kernel)

theorem complete_dot_20_63 :
    (∑ k, IntegerResidualGenerated.K0.cnum 20 k * IntegerResidualGenerated.K0.cnum 63 k) = 23843238562869 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 20 63
    fullFactorRow20 fullFactorRow63 full_factor_row20_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_20_63 :
    IntegerResidualGenerated.K0.EntryIdentity 20 63 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 20 63
    172142765725633560 (-4283126848737) 23843238562869
    (full_gram_row20_query 63) (full_residual_row20_query 63)
    complete_dot_20_63 (by decide +kernel)

theorem complete_dot_20_64 :
    (∑ k, IntegerResidualGenerated.K0.cnum 20 k * IntegerResidualGenerated.K0.cnum 64 k) = 17551926432358 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 20 64
    fullFactorRow20 fullFactorRow64 full_factor_row20_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_20_64 :
    IntegerResidualGenerated.K0.EntryIdentity 20 64 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 20 64
    126720950987036340 26432711725266 17551926432358
    (full_gram_row20_query 64) (full_residual_row20_query 64)
    complete_dot_20_64 (by decide +kernel)

theorem complete_dot_20_65 :
    (∑ k, IntegerResidualGenerated.K0.cnum 20 k * IntegerResidualGenerated.K0.cnum 65 k) = 23843231628441 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 20 65
    fullFactorRow20 fullFactorRow65 full_factor_row20_query full_factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_20_65 :
    IntegerResidualGenerated.K0.EntryIdentity 20 65 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 20 65
    172142765725633560 45781869196107 23843231628441
    (full_gram_row20_query 65) (full_residual_row20_query 65)
    complete_dot_20_65 (by decide +kernel)

theorem complete_dot_20_66 :
    (∑ k, IntegerResidualGenerated.K0.cnum 20 k * IntegerResidualGenerated.K0.cnum 66 k) = 23843231628441 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 20 66
    fullFactorRow20 fullFactorRow66 full_factor_row20_query full_factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_20_66 :
    IntegerResidualGenerated.K0.EntryIdentity 20 66 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 20 66
    172142765725633560 45781869196107 23843231628441
    (full_gram_row20_query 66) (full_residual_row20_query 66)
    complete_dot_20_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
