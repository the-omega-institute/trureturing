/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Upper/Rows24/Row25Part01
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_entry_25_49 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Upper/Rows24/Row25Part01.full_entry_25_49
   digest: Exact full_entry_25_49 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row25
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Gram.Row25
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Residual.Row25
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow66
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Pilot

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_dot_25_49 :
    (∑ k, IntegerResidualGenerated.H0.cnum 25 k * IntegerResidualGenerated.H0.cnum 49 k) = (-45535395989671) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 25 49
    fullFactorRow25 fullFactorRow49 full_factor_row25_query full_factor_row49_query).trans
    (by decide +kernel)

theorem full_entry_25_49 :
    IntegerResidualGenerated.H0.EntryIdentity 25 49 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 25 49
    (-87300526805747190) (-20078953959129) (-45535395989671)
    (full_gram_row25_query 49) (full_residual_row25_query 49)
    complete_dot_25_49 (by decide +kernel)

theorem complete_dot_25_50 :
    (∑ k, IntegerResidualGenerated.H0.cnum 25 k * IntegerResidualGenerated.H0.cnum 50 k) = 984668887763 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 25 50
    fullFactorRow25 fullFactorRow50 full_factor_row25_query full_factor_row50_query).trans
    (by decide +kernel)

theorem full_entry_25_50 :
    IntegerResidualGenerated.H0.EntryIdentity 25 50 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 25 50
    1887770547152490 (-37629135621363) 984668887763
    (full_gram_row25_query 50) (full_residual_row25_query 50)
    complete_dot_25_50 (by decide +kernel)

theorem complete_dot_25_51 :
    (∑ k, IntegerResidualGenerated.H0.cnum 25 k * IntegerResidualGenerated.H0.cnum 51 k) = (-78723911868291) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 25 51
    fullFactorRow25 fullFactorRow51 full_factor_row25_query full_factor_row51_query).trans
    (by decide +kernel)

theorem full_entry_25_51 :
    IntegerResidualGenerated.H0.EntryIdentity 25 51 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 25 51
    (-150929568841545780) (-6283746406509) (-78723911868291)
    (full_gram_row25_query 51) (full_residual_row25_query 51)
    complete_dot_25_51 (by decide +kernel)

theorem complete_dot_25_52 :
    (∑ k, IntegerResidualGenerated.H0.cnum 25 k * IntegerResidualGenerated.H0.cnum 52 k) = (-78723915481996) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 25 52
    fullFactorRow25 fullFactorRow52 full_factor_row25_query full_factor_row52_query).trans
    (by decide +kernel)

theorem full_entry_25_52 :
    IntegerResidualGenerated.H0.EntryIdentity 25 52 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 25 52
    (-150929568841545780) 644452433196 (-78723915481996)
    (full_gram_row25_query 52) (full_residual_row25_query 52)
    complete_dot_25_52 (by decide +kernel)

theorem complete_dot_25_53 :
    (∑ k, IntegerResidualGenerated.H0.cnum 25 k * IntegerResidualGenerated.H0.cnum 53 k) = (-78723915397113) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 25 53
    fullFactorRow25 fullFactorRow53 full_factor_row25_query full_factor_row53_query).trans
    (by decide +kernel)

theorem full_entry_25_53 :
    IntegerResidualGenerated.H0.EntryIdentity 25 53 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 25 53
    (-150929568841545780) 481714660713 (-78723915397113)
    (full_gram_row25_query 53) (full_residual_row25_query 53)
    complete_dot_25_53 (by decide +kernel)

theorem complete_dot_25_54 :
    (∑ k, IntegerResidualGenerated.H0.cnum 25 k * IntegerResidualGenerated.H0.cnum 54 k) = 984649609294 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 25 54
    fullFactorRow25 fullFactorRow54 full_factor_row25_query full_factor_row54_query).trans
    (by decide +kernel)

theorem full_entry_25_54 :
    IntegerResidualGenerated.H0.EntryIdentity 25 54 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 25 54
    1887770547152490 (-668435576094) 984649609294
    (full_gram_row25_query 54) (full_residual_row25_query 54)
    complete_dot_25_54 (by decide +kernel)

theorem complete_dot_25_55 :
    (∑ k, IntegerResidualGenerated.H0.cnum 25 k * IntegerResidualGenerated.H0.cnum 55 k) = (-45535391313358) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 25 55
    fullFactorRow25 fullFactorRow55 full_factor_row25_query full_factor_row55_query).trans
    (by decide +kernel)

theorem full_entry_25_55 :
    IntegerResidualGenerated.H0.EntryIdentity 25 55 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 25 55
    (-87300526805747190) (-29044385919042) (-45535391313358)
    (full_gram_row25_query 55) (full_residual_row25_query 55)
    complete_dot_25_55 (by decide +kernel)

theorem complete_dot_25_56 :
    (∑ k, IntegerResidualGenerated.H0.cnum 25 k * IntegerResidualGenerated.H0.cnum 56 k) = 984655752153 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 25 56
    fullFactorRow25 fullFactorRow56 full_factor_row25_query full_factor_row56_query).trans
    (by decide +kernel)

theorem full_entry_25_56 :
    IntegerResidualGenerated.H0.EntryIdentity 25 56 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 25 56
    1887770547152490 (-12445530993753) 984655752153
    (full_gram_row25_query 56) (full_residual_row25_query 56)
    complete_dot_25_56 (by decide +kernel)

theorem complete_dot_25_57 :
    (∑ k, IntegerResidualGenerated.H0.cnum 25 k * IntegerResidualGenerated.H0.cnum 57 k) = (-94683508882435) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 25 57
    fullFactorRow25 fullFactorRow57 full_factor_row25_query full_factor_row57_query).trans
    (by decide +kernel)

theorem full_entry_25_57 :
    IntegerResidualGenerated.H0.EntryIdentity 25 57 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 25 57
    (-181527332438635040) (-14525721775565) (-94683508882435)
    (full_gram_row25_query 57) (full_residual_row25_query 57)
    complete_dot_25_57 (by decide +kernel)

theorem complete_dot_25_58 :
    (∑ k, IntegerResidualGenerated.H0.cnum 25 k * IntegerResidualGenerated.H0.cnum 58 k) = 984651605530 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 25 58
    fullFactorRow25 fullFactorRow58 full_factor_row25_query full_factor_row58_query).trans
    (by decide +kernel)

theorem full_entry_25_58 :
    IntegerResidualGenerated.H0.EntryIdentity 25 58 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 25 58
    1887770547152490 (-4495621231530) 984651605530
    (full_gram_row25_query 58) (full_residual_row25_query 58)
    complete_dot_25_58 (by decide +kernel)

theorem complete_dot_25_59 :
    (∑ k, IntegerResidualGenerated.H0.cnum 25 k * IntegerResidualGenerated.H0.cnum 59 k) = (-45535395989671) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 25 59
    fullFactorRow25 fullFactorRow59 full_factor_row25_query full_factor_row59_query).trans
    (by decide +kernel)

theorem full_entry_25_59 :
    IntegerResidualGenerated.H0.EntryIdentity 25 59 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 25 59
    (-87300526805747190) (-20078953959129) (-45535395989671)
    (full_gram_row25_query 59) (full_residual_row25_query 59)
    complete_dot_25_59 (by decide +kernel)

theorem complete_dot_25_60 :
    (∑ k, IntegerResidualGenerated.H0.cnum 25 k * IntegerResidualGenerated.H0.cnum 60 k) = 984668887763 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 25 60
    fullFactorRow25 fullFactorRow60 full_factor_row25_query full_factor_row60_query).trans
    (by decide +kernel)

theorem full_entry_25_60 :
    IntegerResidualGenerated.H0.EntryIdentity 25 60 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 25 60
    1887770547152490 (-37629135621363) 984668887763
    (full_gram_row25_query 60) (full_residual_row25_query 60)
    complete_dot_25_60 (by decide +kernel)

theorem complete_dot_25_61 :
    (∑ k, IntegerResidualGenerated.H0.cnum 25 k * IntegerResidualGenerated.H0.cnum 61 k) = (-78723911868291) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 25 61
    fullFactorRow25 fullFactorRow61 full_factor_row25_query full_factor_row61_query).trans
    (by decide +kernel)

theorem full_entry_25_61 :
    IntegerResidualGenerated.H0.EntryIdentity 25 61 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 25 61
    (-150929568841545780) (-6283746406509) (-78723911868291)
    (full_gram_row25_query 61) (full_residual_row25_query 61)
    complete_dot_25_61 (by decide +kernel)

theorem complete_dot_25_62 :
    (∑ k, IntegerResidualGenerated.H0.cnum 25 k * IntegerResidualGenerated.H0.cnum 62 k) = (-78723915481996) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 25 62
    fullFactorRow25 fullFactorRow62 full_factor_row25_query full_factor_row62_query).trans
    (by decide +kernel)

theorem full_entry_25_62 :
    IntegerResidualGenerated.H0.EntryIdentity 25 62 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 25 62
    (-150929568841545780) 644452433196 (-78723915481996)
    (full_gram_row25_query 62) (full_residual_row25_query 62)
    complete_dot_25_62 (by decide +kernel)

theorem complete_dot_25_63 :
    (∑ k, IntegerResidualGenerated.H0.cnum 25 k * IntegerResidualGenerated.H0.cnum 63 k) = (-78723915397113) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 25 63
    fullFactorRow25 fullFactorRow63 full_factor_row25_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_25_63 :
    IntegerResidualGenerated.H0.EntryIdentity 25 63 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 25 63
    (-150929568841545780) 481714660713 (-78723915397113)
    (full_gram_row25_query 63) (full_residual_row25_query 63)
    complete_dot_25_63 (by decide +kernel)

theorem complete_dot_25_64 :
    (∑ k, IntegerResidualGenerated.H0.cnum 25 k * IntegerResidualGenerated.H0.cnum 64 k) = 984649609294 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 25 64
    fullFactorRow25 fullFactorRow64 full_factor_row25_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_25_64 :
    IntegerResidualGenerated.H0.EntryIdentity 25 64 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 25 64
    1887770547152490 (-668435576094) 984649609294
    (full_gram_row25_query 64) (full_residual_row25_query 64)
    complete_dot_25_64 (by decide +kernel)

theorem complete_dot_25_65 :
    (∑ k, IntegerResidualGenerated.H0.cnum 25 k * IntegerResidualGenerated.H0.cnum 65 k) = (-45535391313358) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 25 65
    fullFactorRow25 factorRow65 full_factor_row25_query factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_25_65 :
    IntegerResidualGenerated.H0.EntryIdentity 25 65 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 25 65
    (-87300526805747190) (-29044385919042) (-45535391313358)
    (full_gram_row25_query 65) (full_residual_row25_query 65)
    complete_dot_25_65 (by decide +kernel)

theorem complete_dot_25_66 :
    (∑ k, IntegerResidualGenerated.H0.cnum 25 k * IntegerResidualGenerated.H0.cnum 66 k) = 984655752153 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 25 66
    fullFactorRow25 factorRow66 full_factor_row25_query factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_25_66 :
    IntegerResidualGenerated.H0.EntryIdentity 25 66 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 25 66
    1887770547152490 (-12445530993753) 984655752153
    (full_gram_row25_query 66) (full_residual_row25_query 66)
    complete_dot_25_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
