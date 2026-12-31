/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows24/Row33Part01
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows24/Row33Part01.PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.complete_dot_33_57
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row33
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row57
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row58
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row59
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row60
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row61
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row62
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row63
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row64
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Gram.Row33
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Residual.Row33
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow66
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Pilot
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row66

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_dot_33_57 :
    (∑ k, IntegerResidualGenerated.H0.cnum 33 k * IntegerResidualGenerated.H0.cnum 57 k) = (-94683523688268) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 33 57
    fullFactorRow33 fullFactorRow57 full_factor_row33_query full_factor_row57_query).trans
    (by decide +kernel)

theorem full_entry_33_57 :
    IntegerResidualGenerated.H0.EntryIdentity 33 57 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 33 57
    (-181527332438635040) 13860036057868 (-94683523688268)
    (full_gram_row33_query 57) (full_residual_row33_query 57)
    complete_dot_33_57 (by decide +kernel)

theorem complete_dot_33_58 :
    (∑ k, IntegerResidualGenerated.H0.cnum 33 k * IntegerResidualGenerated.H0.cnum 58 k) = 984642835947 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 33 58
    fullFactorRow33 fullFactorRow58 full_factor_row33_query full_factor_row58_query).trans
    (by decide +kernel)

theorem full_entry_33_58 :
    IntegerResidualGenerated.H0.EntryIdentity 33 58 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 33 58
    1887770547152490 12317432065653 984642835947
    (full_gram_row33_query 58) (full_residual_row33_query 58)
    complete_dot_33_58 (by decide +kernel)

theorem complete_dot_33_59 :
    (∑ k, IntegerResidualGenerated.H0.cnum 33 k * IntegerResidualGenerated.H0.cnum 59 k) = 984656584617 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 33 59
    fullFactorRow33 fullFactorRow59 full_factor_row33_query full_factor_row59_query).trans
    (by decide +kernel)

theorem full_entry_33_59 :
    IntegerResidualGenerated.H0.EntryIdentity 33 59 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 33 59
    1887770547152490 (-14041531807017) 984656584617
    (full_gram_row33_query 59) (full_residual_row33_query 59)
    complete_dot_33_59 (by decide +kernel)

theorem complete_dot_33_60 :
    (∑ k, IntegerResidualGenerated.H0.cnum 33 k * IntegerResidualGenerated.H0.cnum 60 k) = (-45535403892407) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 33 60
    fullFactorRow33 fullFactorRow60 full_factor_row33_query full_factor_row60_query).trans
    (by decide +kernel)

theorem full_entry_33_60 :
    IntegerResidualGenerated.H0.EntryIdentity 33 60 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 33 60
    (-87300526805747190) (-4927820597193) (-45535403892407)
    (full_gram_row33_query 60) (full_residual_row33_query 60)
    complete_dot_33_60 (by decide +kernel)

theorem complete_dot_33_61 :
    (∑ k, IntegerResidualGenerated.H0.cnum 33 k * IntegerResidualGenerated.H0.cnum 61 k) = (-78723916564869) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 33 61
    fullFactorRow33 fullFactorRow61 full_factor_row33_query full_factor_row61_query).trans
    (by decide +kernel)

theorem full_entry_33_61 :
    IntegerResidualGenerated.H0.EntryIdentity 33 61 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 33 61
    (-150929568841545780) 2720537631669 (-78723916564869)
    (full_gram_row33_query 61) (full_residual_row33_query 61)
    complete_dot_33_61 (by decide +kernel)

theorem complete_dot_33_62 :
    (∑ k, IntegerResidualGenerated.H0.cnum 33 k * IntegerResidualGenerated.H0.cnum 62 k) = (-78723916548154) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 33 62
    fullFactorRow33 fullFactorRow62 full_factor_row33_query full_factor_row62_query).trans
    (by decide +kernel)

theorem full_entry_33_62 :
    IntegerResidualGenerated.H0.EntryIdentity 33 62 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 33 62
    (-150929568841545780) 2688491616954 (-78723916548154)
    (full_gram_row33_query 62) (full_residual_row33_query 62)
    complete_dot_33_62 (by decide +kernel)

theorem complete_dot_33_63 :
    (∑ k, IntegerResidualGenerated.H0.cnum 33 k * IntegerResidualGenerated.H0.cnum 63 k) = (-78723916387092) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 33 63
    fullFactorRow33 fullFactorRow63 full_factor_row33_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_33_63 :
    IntegerResidualGenerated.H0.EntryIdentity 33 63 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 33 63
    (-150929568841545780) 2379703389492 (-78723916387092)
    (full_gram_row33_query 63) (full_residual_row33_query 63)
    complete_dot_33_63 (by decide +kernel)

theorem complete_dot_33_64 :
    (∑ k, IntegerResidualGenerated.H0.cnum 33 k * IntegerResidualGenerated.H0.cnum 64 k) = 984652268866 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 33 64
    fullFactorRow33 fullFactorRow64 full_factor_row33_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_33_64 :
    IntegerResidualGenerated.H0.EntryIdentity 33 64 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 33 64
    1887770547152490 (-5767369674066) 984652268866
    (full_gram_row33_query 64) (full_residual_row33_query 64)
    complete_dot_33_64 (by decide +kernel)

theorem complete_dot_33_65 :
    (∑ k, IntegerResidualGenerated.H0.cnum 33 k * IntegerResidualGenerated.H0.cnum 65 k) = 984647705897 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 33 65
    fullFactorRow33 factorRow65 full_factor_row33_query factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_33_65 :
    IntegerResidualGenerated.H0.EntryIdentity 33 65 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 33 65
    1887770547152490 2980759055703 984647705897
    (full_gram_row33_query 65) (full_residual_row33_query 65)
    complete_dot_33_65 (by decide +kernel)

theorem complete_dot_33_66 :
    (∑ k, IntegerResidualGenerated.H0.cnum 33 k * IntegerResidualGenerated.H0.cnum 66 k) = (-45535406241002) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 33 66
    fullFactorRow33 factorRow66 full_factor_row33_query factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_33_66 :
    IntegerResidualGenerated.H0.EntryIdentity 33 66 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 33 66
    (-87300526805747190) (-425091914598) (-45535406241002)
    (full_gram_row33_query 66) (full_residual_row33_query 66)
    complete_dot_33_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_33_57 :
    (∑ k, IntegerResidualGenerated.K0.cnum 33 k * IntegerResidualGenerated.K0.cnum 57 k) = (-88279385775521) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 33 57
    fullFactorRow33 fullFactorRow57 full_factor_row33_query full_factor_row57_query).trans
    (by decide +kernel)

theorem full_entry_33_57 :
    IntegerResidualGenerated.K0.EntryIdentity 33 57 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 33 57
    (-637357154710120020) (-28831429443267) (-88279385775521)
    (full_gram_row33_query 57) (full_residual_row33_query 57)
    complete_dot_33_57 (by decide +kernel)

theorem complete_dot_33_58 :
    (∑ k, IntegerResidualGenerated.K0.cnum 33 k * IntegerResidualGenerated.K0.cnum 58 k) = 23843238847114 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 33 58
    fullFactorRow33 fullFactorRow58 full_factor_row33_query full_factor_row58_query).trans
    (by decide +kernel)

theorem full_entry_33_58 :
    IntegerResidualGenerated.K0.EntryIdentity 33 58 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 33 58
    172142765725633560 (-6335311225122) 23843238847114
    (full_gram_row33_query 58) (full_residual_row33_query 58)
    complete_dot_33_58 (by decide +kernel)

theorem complete_dot_33_59 :
    (∑ k, IntegerResidualGenerated.K0.cnum 33 k * IntegerResidualGenerated.K0.cnum 59 k) = 23843240604880 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 33 59
    fullFactorRow33 fullFactorRow59 full_factor_row33_query full_factor_row59_query).trans
    (by decide +kernel)

theorem full_entry_33_59 :
    IntegerResidualGenerated.K0.EntryIdentity 33 59 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 33 59
    172142765725633560 (-19025982732240) 23843240604880
    (full_gram_row33_query 59) (full_residual_row33_query 59)
    complete_dot_33_59 (by decide +kernel)

theorem complete_dot_33_60 :
    (∑ k, IntegerResidualGenerated.K0.cnum 33 k * IntegerResidualGenerated.K0.cnum 60 k) = 17551927686829 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 33 60
    fullFactorRow33 fullFactorRow60 full_factor_row33_query full_factor_row60_query).trans
    (by decide +kernel)

theorem full_entry_33_60 :
    IntegerResidualGenerated.K0.EntryIdentity 33 60 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 33 60
    126720950987036340 17375715870183 17551927686829
    (full_gram_row33_query 60) (full_residual_row33_query 60)
    complete_dot_33_60 (by decide +kernel)

theorem complete_dot_33_61 :
    (∑ k, IntegerResidualGenerated.K0.cnum 33 k * IntegerResidualGenerated.K0.cnum 61 k) = 57589058141018 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 33 61
    fullFactorRow33 fullFactorRow61 full_factor_row33_query full_factor_row61_query).trans
    (by decide +kernel)

theorem full_entry_33_61 :
    IntegerResidualGenerated.K0.EntryIdentity 33 61 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 33 61
    415779953383582884 26321630935086 57589058141018
    (full_gram_row33_query 61) (full_residual_row33_query 61)
    complete_dot_33_61 (by decide +kernel)

theorem complete_dot_33_62 :
    (∑ k, IntegerResidualGenerated.K0.cnum 33 k * IntegerResidualGenerated.K0.cnum 62 k) = 57589063058981 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 33 62
    fullFactorRow33 fullFactorRow62 full_factor_row33_query full_factor_row62_query).trans
    (by decide +kernel)

theorem full_entry_33_62 :
    IntegerResidualGenerated.K0.EntryIdentity 33 62 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 33 62
    415779953383582884 (-9184945547313) 57589063058981
    (full_gram_row33_query 62) (full_residual_row33_query 62)
    complete_dot_33_62 (by decide +kernel)

theorem complete_dot_33_63 :
    (∑ k, IntegerResidualGenerated.K0.cnum 33 k * IntegerResidualGenerated.K0.cnum 63 k) = 57589063055518 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 33 63
    fullFactorRow33 fullFactorRow63 full_factor_row33_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_33_63 :
    IntegerResidualGenerated.K0.EntryIdentity 33 63 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 33 63
    415779953383582884 (-9159943473414) 57589063055518
    (full_gram_row33_query 63) (full_residual_row33_query 63)
    complete_dot_33_63 (by decide +kernel)

theorem complete_dot_33_64 :
    (∑ k, IntegerResidualGenerated.K0.cnum 33 k * IntegerResidualGenerated.K0.cnum 64 k) = 23843234313390 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 33 64
    fullFactorRow33 fullFactorRow64 full_factor_row33_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_33_64 :
    IntegerResidualGenerated.K0.EntryIdentity 33 64 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 33 64
    172142765725633560 26397146899530 23843234313390
    (full_gram_row33_query 64) (full_residual_row33_query 64)
    complete_dot_33_64 (by decide +kernel)

theorem complete_dot_33_65 :
    (∑ k, IntegerResidualGenerated.K0.cnum 33 k * IntegerResidualGenerated.K0.cnum 65 k) = 23843237279666 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 33 65
    fullFactorRow33 fullFactorRow65 full_factor_row33_query full_factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_33_65 :
    IntegerResidualGenerated.K0.EntryIdentity 33 65 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 33 65
    172142765725633560 4981307524182 23843237279666
    (full_gram_row33_query 65) (full_residual_row33_query 65)
    complete_dot_33_65 (by decide +kernel)

theorem complete_dot_33_66 :
    (∑ k, IntegerResidualGenerated.K0.cnum 33 k * IntegerResidualGenerated.K0.cnum 66 k) = 17551930907412 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 33 66
    fullFactorRow33 fullFactorRow66 full_factor_row33_query full_factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_33_66 :
    IntegerResidualGenerated.K0.EntryIdentity 33 66 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 33 66
    126720950987036340 (-5876162317476) 17551930907412
    (full_gram_row33_query 66) (full_residual_row33_query 66)
    complete_dot_33_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
