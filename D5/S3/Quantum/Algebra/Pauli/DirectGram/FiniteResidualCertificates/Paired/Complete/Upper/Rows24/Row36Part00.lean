/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows24/Row36Part00
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows24/Row36Part00.PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.complete_dot_36_36
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row55
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row56
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row57
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row58
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row59
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Gram.Row36
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Residual.Row36
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Pilot

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_dot_36_36 :
    (∑ k, IntegerResidualGenerated.H0.cnum 36 k * IntegerResidualGenerated.H0.cnum 36 k) = 538254978708135 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 36 36
    fullFactorRow36 fullFactorRow36 full_factor_row36_query full_factor_row36_query).trans
    (by decide +kernel)

theorem full_entry_36_36 :
    IntegerResidualGenerated.H0.EntryIdentity 36 36 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 36 36
    1033860157683250755 1917174249035624865 538254978708135
    (full_gram_row36_query 36) (full_residual_row36_query 36)
    complete_dot_36_36 (by decide +kernel)

theorem complete_dot_36_37 :
    (∑ k, IntegerResidualGenerated.H0.cnum 36 k * IntegerResidualGenerated.H0.cnum 37 k) = (-94683515889249) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 36 37
    fullFactorRow36 fullFactorRow37 full_factor_row36_query full_factor_row37_query).trans
    (by decide +kernel)

theorem full_entry_36_37 :
    IntegerResidualGenerated.H0.EntryIdentity 36 37 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 36 37
    (-181527332438635040) (-1092250967951) (-94683515889249)
    (full_gram_row36_query 37) (full_residual_row36_query 37)
    complete_dot_36_37 (by decide +kernel)

theorem complete_dot_36_38 :
    (∑ k, IntegerResidualGenerated.H0.cnum 36 k * IntegerResidualGenerated.H0.cnum 38 k) = (-78723907211392) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 36 38
    fullFactorRow36 fullFactorRow38 full_factor_row36_query full_factor_row38_query).trans
    (by decide +kernel)

theorem full_entry_36_38 :
    IntegerResidualGenerated.H0.EntryIdentity 36 38 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 36 38
    (-150929568841545780) (-15211957826208) (-78723907211392)
    (full_gram_row36_query 38) (full_residual_row36_query 38)
    complete_dot_36_38 (by decide +kernel)

theorem complete_dot_36_39 :
    (∑ k, IntegerResidualGenerated.H0.cnum 36 k * IntegerResidualGenerated.H0.cnum 39 k) = (-78723910220403) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 36 39
    fullFactorRow36 fullFactorRow39 full_factor_row36_query full_factor_row39_query).trans
    (by decide +kernel)

theorem full_entry_36_39 :
    IntegerResidualGenerated.H0.EntryIdentity 36 39 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 36 39
    (-150929568841545780) (-9443078927997) (-78723910220403)
    (full_gram_row36_query 39) (full_residual_row36_query 39)
    complete_dot_36_39 (by decide +kernel)

theorem complete_dot_36_40 :
    (∑ k, IntegerResidualGenerated.H0.cnum 36 k * IntegerResidualGenerated.H0.cnum 40 k) = (-78723906971737) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 36 40
    fullFactorRow36 fullFactorRow40 full_factor_row36_query full_factor_row40_query).trans
    (by decide +kernel)

theorem full_entry_36_40 :
    IntegerResidualGenerated.H0.EntryIdentity 36 40 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 36 40
    (-150929568841545780) (-15671424631863) (-78723906971737)
    (full_gram_row36_query 40) (full_residual_row36_query 40)
    complete_dot_36_40 (by decide +kernel)

theorem complete_dot_36_41 :
    (∑ k, IntegerResidualGenerated.H0.cnum 36 k * IntegerResidualGenerated.H0.cnum 41 k) = 984662084903 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 36 41
    fullFactorRow36 fullFactorRow41 full_factor_row36_query full_factor_row41_query).trans
    (by decide +kernel)

theorem full_entry_36_41 :
    IntegerResidualGenerated.H0.EntryIdentity 36 41 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 36 41
    1887770547152490 (-24586685626503) 984662084903
    (full_gram_row36_query 41) (full_residual_row36_query 41)
    complete_dot_36_41 (by decide +kernel)

theorem complete_dot_36_42 :
    (∑ k, IntegerResidualGenerated.H0.cnum 36 k * IntegerResidualGenerated.H0.cnum 42 k) = 984651214032 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 36 42
    fullFactorRow36 fullFactorRow42 full_factor_row36_query full_factor_row42_query).trans
    (by decide +kernel)

theorem full_entry_36_42 :
    IntegerResidualGenerated.H0.EntryIdentity 36 42 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 36 42
    1887770547152490 (-3745040874432) 984651214032
    (full_gram_row36_query 42) (full_residual_row36_query 42)
    complete_dot_36_42 (by decide +kernel)

theorem complete_dot_36_43 :
    (∑ k, IntegerResidualGenerated.H0.cnum 36 k * IntegerResidualGenerated.H0.cnum 43 k) = (-45535414723884) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 36 43
    fullFactorRow36 fullFactorRow43 full_factor_row36_query full_factor_row43_query).trans
    (by decide +kernel)

theorem full_entry_36_43 :
    IntegerResidualGenerated.H0.EntryIdentity 36 43 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 36 43
    (-87300526805747190) 15838297938684 (-45535414723884)
    (full_gram_row36_query 43) (full_residual_row36_query 43)
    complete_dot_36_43 (by decide +kernel)

theorem complete_dot_36_44 :
    (∑ k, IntegerResidualGenerated.H0.cnum 36 k * IntegerResidualGenerated.H0.cnum 44 k) = 984643624056 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 36 44
    fullFactorRow36 fullFactorRow44 full_factor_row36_query full_factor_row44_query).trans
    (by decide +kernel)

theorem full_entry_36_44 :
    IntegerResidualGenerated.H0.EntryIdentity 36 44 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 36 44
    1887770547152490 10806468702744 984643624056
    (full_gram_row36_query 44) (full_residual_row36_query 44)
    complete_dot_36_44 (by decide +kernel)

theorem complete_dot_36_45 :
    (∑ k, IntegerResidualGenerated.H0.cnum 36 k * IntegerResidualGenerated.H0.cnum 45 k) = 984644754135 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 36 45
    fullFactorRow36 fullFactorRow45 full_factor_row36_query full_factor_row45_query).trans
    (by decide +kernel)

theorem full_entry_36_45 :
    IntegerResidualGenerated.H0.EntryIdentity 36 45 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 36 45
    1887770547152490 8639880113865 984644754135
    (full_gram_row36_query 45) (full_residual_row36_query 45)
    complete_dot_36_45 (by decide +kernel)

theorem complete_dot_36_46 :
    (∑ k, IntegerResidualGenerated.H0.cnum 36 k * IntegerResidualGenerated.H0.cnum 46 k) = (-45535409630772) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 36 46
    fullFactorRow36 fullFactorRow46 full_factor_row36_query full_factor_row46_query).trans
    (by decide +kernel)

theorem full_entry_36_46 :
    IntegerResidualGenerated.H0.EntryIdentity 36 46 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 36 46
    (-87300526805747190) 6073778519172 (-45535409630772)
    (full_gram_row36_query 46) (full_residual_row36_query 46)
    complete_dot_36_46 (by decide +kernel)

theorem complete_dot_36_47 :
    (∑ k, IntegerResidualGenerated.H0.cnum 36 k * IntegerResidualGenerated.H0.cnum 47 k) = (-94683515889249) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 36 47
    fullFactorRow36 fullFactorRow47 full_factor_row36_query full_factor_row47_query).trans
    (by decide +kernel)

theorem full_entry_36_47 :
    IntegerResidualGenerated.H0.EntryIdentity 36 47 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 36 47
    (-181527332438635040) (-1092250967951) (-94683515889249)
    (full_gram_row36_query 47) (full_residual_row36_query 47)
    complete_dot_36_47 (by decide +kernel)

theorem complete_dot_36_48 :
    (∑ k, IntegerResidualGenerated.H0.cnum 36 k * IntegerResidualGenerated.H0.cnum 48 k) = (-78723907211392) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 36 48
    fullFactorRow36 fullFactorRow48 full_factor_row36_query full_factor_row48_query).trans
    (by decide +kernel)

theorem full_entry_36_48 :
    IntegerResidualGenerated.H0.EntryIdentity 36 48 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 36 48
    (-150929568841545780) (-15211957826208) (-78723907211392)
    (full_gram_row36_query 48) (full_residual_row36_query 48)
    complete_dot_36_48 (by decide +kernel)

theorem complete_dot_36_49 :
    (∑ k, IntegerResidualGenerated.H0.cnum 36 k * IntegerResidualGenerated.H0.cnum 49 k) = (-78723910220403) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 36 49
    fullFactorRow36 fullFactorRow49 full_factor_row36_query full_factor_row49_query).trans
    (by decide +kernel)

theorem full_entry_36_49 :
    IntegerResidualGenerated.H0.EntryIdentity 36 49 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 36 49
    (-150929568841545780) (-9443078927997) (-78723910220403)
    (full_gram_row36_query 49) (full_residual_row36_query 49)
    complete_dot_36_49 (by decide +kernel)

theorem complete_dot_36_50 :
    (∑ k, IntegerResidualGenerated.H0.cnum 36 k * IntegerResidualGenerated.H0.cnum 50 k) = (-78723906971737) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 36 50
    fullFactorRow36 fullFactorRow50 full_factor_row36_query full_factor_row50_query).trans
    (by decide +kernel)

theorem full_entry_36_50 :
    IntegerResidualGenerated.H0.EntryIdentity 36 50 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 36 50
    (-150929568841545780) (-15671424631863) (-78723906971737)
    (full_gram_row36_query 50) (full_residual_row36_query 50)
    complete_dot_36_50 (by decide +kernel)

theorem complete_dot_36_51 :
    (∑ k, IntegerResidualGenerated.H0.cnum 36 k * IntegerResidualGenerated.H0.cnum 51 k) = 984662084903 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 36 51
    fullFactorRow36 fullFactorRow51 full_factor_row36_query full_factor_row51_query).trans
    (by decide +kernel)

theorem full_entry_36_51 :
    IntegerResidualGenerated.H0.EntryIdentity 36 51 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 36 51
    1887770547152490 (-24586685626503) 984662084903
    (full_gram_row36_query 51) (full_residual_row36_query 51)
    complete_dot_36_51 (by decide +kernel)

theorem complete_dot_36_52 :
    (∑ k, IntegerResidualGenerated.H0.cnum 36 k * IntegerResidualGenerated.H0.cnum 52 k) = 984651214032 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 36 52
    fullFactorRow36 fullFactorRow52 full_factor_row36_query full_factor_row52_query).trans
    (by decide +kernel)

theorem full_entry_36_52 :
    IntegerResidualGenerated.H0.EntryIdentity 36 52 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 36 52
    1887770547152490 (-3745040874432) 984651214032
    (full_gram_row36_query 52) (full_residual_row36_query 52)
    complete_dot_36_52 (by decide +kernel)

theorem complete_dot_36_53 :
    (∑ k, IntegerResidualGenerated.H0.cnum 36 k * IntegerResidualGenerated.H0.cnum 53 k) = (-45535414723884) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 36 53
    fullFactorRow36 fullFactorRow53 full_factor_row36_query full_factor_row53_query).trans
    (by decide +kernel)

theorem full_entry_36_53 :
    IntegerResidualGenerated.H0.EntryIdentity 36 53 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 36 53
    (-87300526805747190) 15838297938684 (-45535414723884)
    (full_gram_row36_query 53) (full_residual_row36_query 53)
    complete_dot_36_53 (by decide +kernel)

theorem complete_dot_36_54 :
    (∑ k, IntegerResidualGenerated.H0.cnum 36 k * IntegerResidualGenerated.H0.cnum 54 k) = 984643624056 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 36 54
    fullFactorRow36 fullFactorRow54 full_factor_row36_query full_factor_row54_query).trans
    (by decide +kernel)

theorem full_entry_36_54 :
    IntegerResidualGenerated.H0.EntryIdentity 36 54 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 36 54
    1887770547152490 10806468702744 984643624056
    (full_gram_row36_query 54) (full_residual_row36_query 54)
    complete_dot_36_54 (by decide +kernel)

theorem complete_dot_36_55 :
    (∑ k, IntegerResidualGenerated.H0.cnum 36 k * IntegerResidualGenerated.H0.cnum 55 k) = 984644754135 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 36 55
    fullFactorRow36 fullFactorRow55 full_factor_row36_query full_factor_row55_query).trans
    (by decide +kernel)

theorem full_entry_36_55 :
    IntegerResidualGenerated.H0.EntryIdentity 36 55 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 36 55
    1887770547152490 8639880113865 984644754135
    (full_gram_row36_query 55) (full_residual_row36_query 55)
    complete_dot_36_55 (by decide +kernel)

theorem complete_dot_36_56 :
    (∑ k, IntegerResidualGenerated.H0.cnum 36 k * IntegerResidualGenerated.H0.cnum 56 k) = (-45535409630772) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 36 56
    fullFactorRow36 fullFactorRow56 full_factor_row36_query full_factor_row56_query).trans
    (by decide +kernel)

theorem full_entry_36_56 :
    IntegerResidualGenerated.H0.EntryIdentity 36 56 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 36 56
    (-87300526805747190) 6073778519172 (-45535409630772)
    (full_gram_row36_query 56) (full_residual_row36_query 56)
    complete_dot_36_56 (by decide +kernel)

theorem complete_dot_36_57 :
    (∑ k, IntegerResidualGenerated.H0.cnum 36 k * IntegerResidualGenerated.H0.cnum 57 k) = (-94683515889249) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 36 57
    fullFactorRow36 fullFactorRow57 full_factor_row36_query full_factor_row57_query).trans
    (by decide +kernel)

theorem full_entry_36_57 :
    IntegerResidualGenerated.H0.EntryIdentity 36 57 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 36 57
    (-181527332438635040) (-1092250967951) (-94683515889249)
    (full_gram_row36_query 57) (full_residual_row36_query 57)
    complete_dot_36_57 (by decide +kernel)

theorem complete_dot_36_58 :
    (∑ k, IntegerResidualGenerated.H0.cnum 36 k * IntegerResidualGenerated.H0.cnum 58 k) = (-78723907211392) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 36 58
    fullFactorRow36 fullFactorRow58 full_factor_row36_query full_factor_row58_query).trans
    (by decide +kernel)

theorem full_entry_36_58 :
    IntegerResidualGenerated.H0.EntryIdentity 36 58 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 36 58
    (-150929568841545780) (-15211957826208) (-78723907211392)
    (full_gram_row36_query 58) (full_residual_row36_query 58)
    complete_dot_36_58 (by decide +kernel)

theorem complete_dot_36_59 :
    (∑ k, IntegerResidualGenerated.H0.cnum 36 k * IntegerResidualGenerated.H0.cnum 59 k) = (-78723910220403) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 36 59
    fullFactorRow36 fullFactorRow59 full_factor_row36_query full_factor_row59_query).trans
    (by decide +kernel)

theorem full_entry_36_59 :
    IntegerResidualGenerated.H0.EntryIdentity 36 59 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 36 59
    (-150929568841545780) (-9443078927997) (-78723910220403)
    (full_gram_row36_query 59) (full_residual_row36_query 59)
    complete_dot_36_59 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_36_36 :
    (∑ k, IntegerResidualGenerated.K0.cnum 36 k * IntegerResidualGenerated.K0.cnum 36 k) = 159745030631580 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 36 36
    fullFactorRow36 fullFactorRow36 full_factor_row36_query full_factor_row36_query).trans
    (by decide +kernel)

theorem full_entry_36_36 :
    IntegerResidualGenerated.K0.EntryIdentity 36 36 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 36 36
    1160542665345899385 7219806307845153660 159745030631580
    (full_gram_row36_query 36) (full_residual_row36_query 36)
    complete_dot_36_36 (by decide +kernel)

theorem complete_dot_36_37 :
    (∑ k, IntegerResidualGenerated.K0.cnum 36 k * IntegerResidualGenerated.K0.cnum 37 k) = (-88279385808919) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 36 37
    fullFactorRow36 fullFactorRow37 full_factor_row36_query full_factor_row37_query).trans
    (by decide +kernel)

theorem full_entry_36_37 :
    IntegerResidualGenerated.K0.EntryIdentity 36 37 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 36 37
    (-637357154710120020) (-28590303464613) (-88279385808919)
    (full_gram_row36_query 37) (full_residual_row36_query 37)
    complete_dot_36_37 (by decide +kernel)

theorem complete_dot_36_38 :
    (∑ k, IntegerResidualGenerated.K0.cnum 36 k * IntegerResidualGenerated.K0.cnum 38 k) = 57589060189871 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 36 38
    fullFactorRow36 fullFactorRow38 full_factor_row36_query full_factor_row38_query).trans
    (by decide +kernel)

theorem full_entry_36_38 :
    IntegerResidualGenerated.K0.EntryIdentity 36 38 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 36 38
    415779953383582884 11529377364717 57589060189871
    (full_gram_row36_query 38) (full_residual_row36_query 38)
    complete_dot_36_38 (by decide +kernel)

theorem complete_dot_36_39 :
    (∑ k, IntegerResidualGenerated.K0.cnum 36 k * IntegerResidualGenerated.K0.cnum 39 k) = 57589055762754 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 36 39
    fullFactorRow36 fullFactorRow39 full_factor_row36_query full_factor_row39_query).trans
    (by decide +kernel)

theorem full_entry_36_39 :
    IntegerResidualGenerated.K0.EntryIdentity 36 39 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 36 39
    415779953383582884 43492157149158 57589055762754
    (full_gram_row36_query 39) (full_residual_row36_query 39)
    complete_dot_36_39 (by decide +kernel)

theorem complete_dot_36_40 :
    (∑ k, IntegerResidualGenerated.K0.cnum 36 k * IntegerResidualGenerated.K0.cnum 40 k) = 57589057238486 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 36 40
    fullFactorRow36 fullFactorRow40 full_factor_row36_query full_factor_row40_query).trans
    (by decide +kernel)

theorem full_entry_36_40 :
    IntegerResidualGenerated.K0.EntryIdentity 36 40 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 36 40
    415779953383582884 32837707100322 57589057238486
    (full_gram_row36_query 40) (full_residual_row36_query 40)
    complete_dot_36_40 (by decide +kernel)

theorem complete_dot_36_41 :
    (∑ k, IntegerResidualGenerated.K0.cnum 36 k * IntegerResidualGenerated.K0.cnum 41 k) = 23843235145559 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 36 41
    fullFactorRow36 fullFactorRow41 full_factor_row36_query full_factor_row41_query).trans
    (by decide +kernel)

theorem full_entry_36_41 :
    IntegerResidualGenerated.K0.EntryIdentity 36 41 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 36 41
    172142765725633560 20389075621893 23843235145559
    (full_gram_row36_query 41) (full_residual_row36_query 41)
    complete_dot_36_41 (by decide +kernel)

theorem complete_dot_36_42 :
    (∑ k, IntegerResidualGenerated.K0.cnum 36 k * IntegerResidualGenerated.K0.cnum 42 k) = 23843231917846 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 36 42
    fullFactorRow36 fullFactorRow42 full_factor_row36_query full_factor_row42_query).trans
    (by decide +kernel)

theorem full_entry_36_42 :
    IntegerResidualGenerated.K0.EntryIdentity 36 42 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 36 42
    172142765725633560 43692430791042 23843231917846
    (full_gram_row36_query 42) (full_residual_row36_query 42)
    complete_dot_36_42 (by decide +kernel)

theorem complete_dot_36_43 :
    (∑ k, IntegerResidualGenerated.K0.cnum 36 k * IntegerResidualGenerated.K0.cnum 43 k) = 17551927353730 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 36 43
    fullFactorRow36 fullFactorRow43 full_factor_row36_query full_factor_row43_query).trans
    (by decide +kernel)

theorem full_entry_36_43 :
    IntegerResidualGenerated.K0.EntryIdentity 36 43 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 36 43
    126720950987036340 19780615036710 17551927353730
    (full_gram_row36_query 43) (full_residual_row36_query 43)
    complete_dot_36_43 (by decide +kernel)

theorem complete_dot_36_44 :
    (∑ k, IntegerResidualGenerated.K0.cnum 36 k * IntegerResidualGenerated.K0.cnum 44 k) = 23843242818381 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 36 44
    fullFactorRow36 fullFactorRow44 full_factor_row36_query full_factor_row44_query).trans
    (by decide +kernel)

theorem full_entry_36_44 :
    IntegerResidualGenerated.K0.EntryIdentity 36 44 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 36 44
    172142765725633560 (-35006957487513) 23843242818381
    (full_gram_row36_query 44) (full_residual_row36_query 44)
    complete_dot_36_44 (by decide +kernel)

theorem complete_dot_36_45 :
    (∑ k, IntegerResidualGenerated.K0.cnum 36 k * IntegerResidualGenerated.K0.cnum 45 k) = 23843241306357 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 36 45
    fullFactorRow36 fullFactorRow45 full_factor_row36_query full_factor_row45_query).trans
    (by decide +kernel)

theorem full_entry_36_45 :
    IntegerResidualGenerated.K0.EntryIdentity 36 45 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 36 45
    172142765725633560 (-24090487436961) 23843241306357
    (full_gram_row36_query 45) (full_residual_row36_query 45)
    complete_dot_36_45 (by decide +kernel)

theorem complete_dot_36_46 :
    (∑ k, IntegerResidualGenerated.K0.cnum 36 k * IntegerResidualGenerated.K0.cnum 46 k) = 17551931353971 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 36 46
    fullFactorRow36 fullFactorRow46 full_factor_row36_query full_factor_row46_query).trans
    (by decide +kernel)

theorem full_entry_36_46 :
    IntegerResidualGenerated.K0.EntryIdentity 36 46 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 36 46
    126720950987036340 (-9100216928583) 17551931353971
    (full_gram_row36_query 46) (full_residual_row36_query 46)
    complete_dot_36_46 (by decide +kernel)

theorem complete_dot_36_47 :
    (∑ k, IntegerResidualGenerated.K0.cnum 36 k * IntegerResidualGenerated.K0.cnum 47 k) = (-88279385808919) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 36 47
    fullFactorRow36 fullFactorRow47 full_factor_row36_query full_factor_row47_query).trans
    (by decide +kernel)

theorem full_entry_36_47 :
    IntegerResidualGenerated.K0.EntryIdentity 36 47 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 36 47
    (-637357154710120020) (-28590303464613) (-88279385808919)
    (full_gram_row36_query 47) (full_residual_row36_query 47)
    complete_dot_36_47 (by decide +kernel)

theorem complete_dot_36_48 :
    (∑ k, IntegerResidualGenerated.K0.cnum 36 k * IntegerResidualGenerated.K0.cnum 48 k) = 57589060189871 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 36 48
    fullFactorRow36 fullFactorRow48 full_factor_row36_query full_factor_row48_query).trans
    (by decide +kernel)

theorem full_entry_36_48 :
    IntegerResidualGenerated.K0.EntryIdentity 36 48 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 36 48
    415779953383582884 11529377364717 57589060189871
    (full_gram_row36_query 48) (full_residual_row36_query 48)
    complete_dot_36_48 (by decide +kernel)

theorem complete_dot_36_49 :
    (∑ k, IntegerResidualGenerated.K0.cnum 36 k * IntegerResidualGenerated.K0.cnum 49 k) = 57589055762754 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 36 49
    fullFactorRow36 fullFactorRow49 full_factor_row36_query full_factor_row49_query).trans
    (by decide +kernel)

theorem full_entry_36_49 :
    IntegerResidualGenerated.K0.EntryIdentity 36 49 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 36 49
    415779953383582884 43492157149158 57589055762754
    (full_gram_row36_query 49) (full_residual_row36_query 49)
    complete_dot_36_49 (by decide +kernel)

theorem complete_dot_36_50 :
    (∑ k, IntegerResidualGenerated.K0.cnum 36 k * IntegerResidualGenerated.K0.cnum 50 k) = 57589057238486 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 36 50
    fullFactorRow36 fullFactorRow50 full_factor_row36_query full_factor_row50_query).trans
    (by decide +kernel)

theorem full_entry_36_50 :
    IntegerResidualGenerated.K0.EntryIdentity 36 50 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 36 50
    415779953383582884 32837707100322 57589057238486
    (full_gram_row36_query 50) (full_residual_row36_query 50)
    complete_dot_36_50 (by decide +kernel)

theorem complete_dot_36_51 :
    (∑ k, IntegerResidualGenerated.K0.cnum 36 k * IntegerResidualGenerated.K0.cnum 51 k) = 23843235145559 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 36 51
    fullFactorRow36 fullFactorRow51 full_factor_row36_query full_factor_row51_query).trans
    (by decide +kernel)

theorem full_entry_36_51 :
    IntegerResidualGenerated.K0.EntryIdentity 36 51 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 36 51
    172142765725633560 20389075621893 23843235145559
    (full_gram_row36_query 51) (full_residual_row36_query 51)
    complete_dot_36_51 (by decide +kernel)

theorem complete_dot_36_52 :
    (∑ k, IntegerResidualGenerated.K0.cnum 36 k * IntegerResidualGenerated.K0.cnum 52 k) = 23843231917846 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 36 52
    fullFactorRow36 fullFactorRow52 full_factor_row36_query full_factor_row52_query).trans
    (by decide +kernel)

theorem full_entry_36_52 :
    IntegerResidualGenerated.K0.EntryIdentity 36 52 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 36 52
    172142765725633560 43692430791042 23843231917846
    (full_gram_row36_query 52) (full_residual_row36_query 52)
    complete_dot_36_52 (by decide +kernel)

theorem complete_dot_36_53 :
    (∑ k, IntegerResidualGenerated.K0.cnum 36 k * IntegerResidualGenerated.K0.cnum 53 k) = 17551927353730 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 36 53
    fullFactorRow36 fullFactorRow53 full_factor_row36_query full_factor_row53_query).trans
    (by decide +kernel)

theorem full_entry_36_53 :
    IntegerResidualGenerated.K0.EntryIdentity 36 53 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 36 53
    126720950987036340 19780615036710 17551927353730
    (full_gram_row36_query 53) (full_residual_row36_query 53)
    complete_dot_36_53 (by decide +kernel)

theorem complete_dot_36_54 :
    (∑ k, IntegerResidualGenerated.K0.cnum 36 k * IntegerResidualGenerated.K0.cnum 54 k) = 23843242818381 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 36 54
    fullFactorRow36 fullFactorRow54 full_factor_row36_query full_factor_row54_query).trans
    (by decide +kernel)

theorem full_entry_36_54 :
    IntegerResidualGenerated.K0.EntryIdentity 36 54 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 36 54
    172142765725633560 (-35006957487513) 23843242818381
    (full_gram_row36_query 54) (full_residual_row36_query 54)
    complete_dot_36_54 (by decide +kernel)

theorem complete_dot_36_55 :
    (∑ k, IntegerResidualGenerated.K0.cnum 36 k * IntegerResidualGenerated.K0.cnum 55 k) = 23843241306357 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 36 55
    fullFactorRow36 fullFactorRow55 full_factor_row36_query full_factor_row55_query).trans
    (by decide +kernel)

theorem full_entry_36_55 :
    IntegerResidualGenerated.K0.EntryIdentity 36 55 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 36 55
    172142765725633560 (-24090487436961) 23843241306357
    (full_gram_row36_query 55) (full_residual_row36_query 55)
    complete_dot_36_55 (by decide +kernel)

theorem complete_dot_36_56 :
    (∑ k, IntegerResidualGenerated.K0.cnum 36 k * IntegerResidualGenerated.K0.cnum 56 k) = 17551931353971 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 36 56
    fullFactorRow36 fullFactorRow56 full_factor_row36_query full_factor_row56_query).trans
    (by decide +kernel)

theorem full_entry_36_56 :
    IntegerResidualGenerated.K0.EntryIdentity 36 56 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 36 56
    126720950987036340 (-9100216928583) 17551931353971
    (full_gram_row36_query 56) (full_residual_row36_query 56)
    complete_dot_36_56 (by decide +kernel)

theorem complete_dot_36_57 :
    (∑ k, IntegerResidualGenerated.K0.cnum 36 k * IntegerResidualGenerated.K0.cnum 57 k) = (-88279385808919) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 36 57
    fullFactorRow36 fullFactorRow57 full_factor_row36_query full_factor_row57_query).trans
    (by decide +kernel)

theorem full_entry_36_57 :
    IntegerResidualGenerated.K0.EntryIdentity 36 57 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 36 57
    (-637357154710120020) (-28590303464613) (-88279385808919)
    (full_gram_row36_query 57) (full_residual_row36_query 57)
    complete_dot_36_57 (by decide +kernel)

theorem complete_dot_36_58 :
    (∑ k, IntegerResidualGenerated.K0.cnum 36 k * IntegerResidualGenerated.K0.cnum 58 k) = 57589060189871 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 36 58
    fullFactorRow36 fullFactorRow58 full_factor_row36_query full_factor_row58_query).trans
    (by decide +kernel)

theorem full_entry_36_58 :
    IntegerResidualGenerated.K0.EntryIdentity 36 58 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 36 58
    415779953383582884 11529377364717 57589060189871
    (full_gram_row36_query 58) (full_residual_row36_query 58)
    complete_dot_36_58 (by decide +kernel)

theorem complete_dot_36_59 :
    (∑ k, IntegerResidualGenerated.K0.cnum 36 k * IntegerResidualGenerated.K0.cnum 59 k) = 57589055762754 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 36 59
    fullFactorRow36 fullFactorRow59 full_factor_row36_query full_factor_row59_query).trans
    (by decide +kernel)

theorem full_entry_36_59 :
    IntegerResidualGenerated.K0.EntryIdentity 36 59 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 36 59
    415779953383582884 43492157149158 57589055762754
    (full_gram_row36_query 59) (full_residual_row36_query 59)
    complete_dot_36_59 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
