/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows00/Row03Part02
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows00/Row03Part02.PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.complete_dot_03_51
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row03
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Gram.Row03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Residual.Row03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow66
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Pilot
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row66

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_dot_03_51 :
    (∑ k, IntegerResidualGenerated.H0.cnum 3 k * IntegerResidualGenerated.H0.cnum 51 k) = (-94683521097870) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 3 51
    fullFactorRow03 fullFactorRow51 full_factor_row03_query full_factor_row51_query).trans
    (by decide +kernel)

theorem full_entry_03_51 :
    IntegerResidualGenerated.H0.EntryIdentity 3 51 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 3 51
    (-181527332438635040) 8893722421870 (-94683521097870)
    (full_gram_row03_query 51) (full_residual_row03_query 51)
    complete_dot_03_51 (by decide +kernel)

theorem complete_dot_03_52 :
    (∑ k, IntegerResidualGenerated.H0.cnum 3 k * IntegerResidualGenerated.H0.cnum 52 k) = (-94683521097870) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 3 52
    fullFactorRow03 fullFactorRow52 full_factor_row03_query full_factor_row52_query).trans
    (by decide +kernel)

theorem full_entry_03_52 :
    IntegerResidualGenerated.H0.EntryIdentity 3 52 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 3 52
    (-181527332438635040) 8893722421870 (-94683521097870)
    (full_gram_row03_query 52) (full_residual_row03_query 52)
    complete_dot_03_52 (by decide +kernel)

theorem complete_dot_03_53 :
    (∑ k, IntegerResidualGenerated.H0.cnum 3 k * IntegerResidualGenerated.H0.cnum 53 k) = (-94683521097870) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 3 53
    fullFactorRow03 fullFactorRow53 full_factor_row03_query full_factor_row53_query).trans
    (by decide +kernel)

theorem full_entry_03_53 :
    IntegerResidualGenerated.H0.EntryIdentity 3 53 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 3 53
    (-181527332438635040) 8893722421870 (-94683521097870)
    (full_gram_row03_query 53) (full_residual_row03_query 53)
    complete_dot_03_53 (by decide +kernel)

theorem complete_dot_03_54 :
    (∑ k, IntegerResidualGenerated.H0.cnum 3 k * IntegerResidualGenerated.H0.cnum 54 k) = (-94683521097870) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 3 54
    fullFactorRow03 fullFactorRow54 full_factor_row03_query full_factor_row54_query).trans
    (by decide +kernel)

theorem full_entry_03_54 :
    IntegerResidualGenerated.H0.EntryIdentity 3 54 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 3 54
    (-181527332438635040) 8893722421870 (-94683521097870)
    (full_gram_row03_query 54) (full_residual_row03_query 54)
    complete_dot_03_54 (by decide +kernel)

theorem complete_dot_03_55 :
    (∑ k, IntegerResidualGenerated.H0.cnum 3 k * IntegerResidualGenerated.H0.cnum 55 k) = (-94683521097870) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 3 55
    fullFactorRow03 fullFactorRow55 full_factor_row03_query full_factor_row55_query).trans
    (by decide +kernel)

theorem full_entry_03_55 :
    IntegerResidualGenerated.H0.EntryIdentity 3 55 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 3 55
    (-181527332438635040) 8893722421870 (-94683521097870)
    (full_gram_row03_query 55) (full_residual_row03_query 55)
    complete_dot_03_55 (by decide +kernel)

theorem complete_dot_03_56 :
    (∑ k, IntegerResidualGenerated.H0.cnum 3 k * IntegerResidualGenerated.H0.cnum 56 k) = (-94683521097870) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 3 56
    fullFactorRow03 fullFactorRow56 full_factor_row03_query full_factor_row56_query).trans
    (by decide +kernel)

theorem full_entry_03_56 :
    IntegerResidualGenerated.H0.EntryIdentity 3 56 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 3 56
    (-181527332438635040) 8893722421870 (-94683521097870)
    (full_gram_row03_query 56) (full_residual_row03_query 56)
    complete_dot_03_56 (by decide +kernel)

theorem complete_dot_03_57 :
    (∑ k, IntegerResidualGenerated.H0.cnum 3 k * IntegerResidualGenerated.H0.cnum 57 k) = 112481454970102 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 3 57
    fullFactorRow03 fullFactorRow57 full_factor_row03_query full_factor_row57_query).trans
    (by decide +kernel)

theorem full_entry_03_57 :
    IntegerResidualGenerated.H0.EntryIdentity 3 57 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 3 57
    215649548603409804 (-9346724720502) 112481454970102
    (full_gram_row03_query 57) (full_residual_row03_query 57)
    complete_dot_03_57 (by decide +kernel)

theorem complete_dot_03_58 :
    (∑ k, IntegerResidualGenerated.H0.cnum 3 k * IntegerResidualGenerated.H0.cnum 58 k) = 18031315313706 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 3 58
    fullFactorRow03 fullFactorRow58 full_factor_row03_query full_factor_row58_query).trans
    (by decide +kernel)

theorem full_entry_03_58 :
    IntegerResidualGenerated.H0.EntryIdentity 3 58 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 3 58
    34569671460686817 15709934360094 18031315313706
    (full_gram_row03_query 58) (full_residual_row03_query 58)
    complete_dot_03_58 (by decide +kernel)

theorem complete_dot_03_59 :
    (∑ k, IntegerResidualGenerated.H0.cnum 3 k * IntegerResidualGenerated.H0.cnum 59 k) = 18031315509974 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 3 59
    fullFactorRow03 fullFactorRow59 full_factor_row03_query full_factor_row59_query).trans
    (by decide +kernel)

theorem full_entry_03_59 :
    IntegerResidualGenerated.H0.EntryIdentity 3 59 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 3 59
    34569671460686817 15333649154226 18031315509974
    (full_gram_row03_query 59) (full_residual_row03_query 59)
    complete_dot_03_59 (by decide +kernel)

theorem complete_dot_03_60 :
    (∑ k, IntegerResidualGenerated.H0.cnum 3 k * IntegerResidualGenerated.H0.cnum 60 k) = (-70623365179080) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 3 60
    fullFactorRow03 fullFactorRow60 full_factor_row03_query full_factor_row60_query).trans
    (by decide +kernel)

theorem full_entry_03_60 :
    IntegerResidualGenerated.H0.EntryIdentity 3 60 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 3 60
    (-135399175439062260) 10905635095080 (-70623365179080)
    (full_gram_row03_query 60) (full_residual_row03_query 60)
    complete_dot_03_60 (by decide +kernel)

theorem complete_dot_03_61 :
    (∑ k, IntegerResidualGenerated.H0.cnum 3 k * IntegerResidualGenerated.H0.cnum 61 k) = (-94683521097870) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 3 61
    fullFactorRow03 fullFactorRow61 full_factor_row03_query full_factor_row61_query).trans
    (by decide +kernel)

theorem full_entry_03_61 :
    IntegerResidualGenerated.H0.EntryIdentity 3 61 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 3 61
    (-181527332438635040) 8893722421870 (-94683521097870)
    (full_gram_row03_query 61) (full_residual_row03_query 61)
    complete_dot_03_61 (by decide +kernel)

theorem complete_dot_03_62 :
    (∑ k, IntegerResidualGenerated.H0.cnum 3 k * IntegerResidualGenerated.H0.cnum 62 k) = (-94683521097870) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 3 62
    fullFactorRow03 fullFactorRow62 full_factor_row03_query full_factor_row62_query).trans
    (by decide +kernel)

theorem full_entry_03_62 :
    IntegerResidualGenerated.H0.EntryIdentity 3 62 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 3 62
    (-181527332438635040) 8893722421870 (-94683521097870)
    (full_gram_row03_query 62) (full_residual_row03_query 62)
    complete_dot_03_62 (by decide +kernel)

theorem complete_dot_03_63 :
    (∑ k, IntegerResidualGenerated.H0.cnum 3 k * IntegerResidualGenerated.H0.cnum 63 k) = (-94683521097870) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 3 63
    fullFactorRow03 fullFactorRow63 full_factor_row03_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_03_63 :
    IntegerResidualGenerated.H0.EntryIdentity 3 63 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 3 63
    (-181527332438635040) 8893722421870 (-94683521097870)
    (full_gram_row03_query 63) (full_residual_row03_query 63)
    complete_dot_03_63 (by decide +kernel)

theorem complete_dot_03_64 :
    (∑ k, IntegerResidualGenerated.H0.cnum 3 k * IntegerResidualGenerated.H0.cnum 64 k) = (-94683521097870) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 3 64
    fullFactorRow03 fullFactorRow64 full_factor_row03_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_03_64 :
    IntegerResidualGenerated.H0.EntryIdentity 3 64 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 3 64
    (-181527332438635040) 8893722421870 (-94683521097870)
    (full_gram_row03_query 64) (full_residual_row03_query 64)
    complete_dot_03_64 (by decide +kernel)

theorem complete_dot_03_65 :
    (∑ k, IntegerResidualGenerated.H0.cnum 3 k * IntegerResidualGenerated.H0.cnum 65 k) = (-94683521097870) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 3 65
    fullFactorRow03 factorRow65 full_factor_row03_query factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_03_65 :
    IntegerResidualGenerated.H0.EntryIdentity 3 65 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 3 65
    (-181527332438635040) 8893722421870 (-94683521097870)
    (full_gram_row03_query 65) (full_residual_row03_query 65)
    complete_dot_03_65 (by decide +kernel)

theorem complete_dot_03_66 :
    (∑ k, IntegerResidualGenerated.H0.cnum 3 k * IntegerResidualGenerated.H0.cnum 66 k) = (-94683521097870) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 3 66
    fullFactorRow03 factorRow66 full_factor_row03_query factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_03_66 :
    IntegerResidualGenerated.H0.EntryIdentity 3 66 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 3 66
    (-181527332438635040) 8893722421870 (-94683521097870)
    (full_gram_row03_query 66) (full_residual_row03_query 66)
    complete_dot_03_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_03_51 :
    (∑ k, IntegerResidualGenerated.K0.cnum 3 k * IntegerResidualGenerated.K0.cnum 51 k) = (-88279389040244) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 3 51
    fullFactorRow03 fullFactorRow51 full_factor_row03_query full_factor_row51_query).trans
    (by decide +kernel)

theorem full_entry_03_51 :
    IntegerResidualGenerated.K0.EntryIdentity 3 51 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 3 51
    (-637357154710120020) (-5260870475388) (-88279389040244)
    (full_gram_row03_query 51) (full_residual_row03_query 51)
    complete_dot_03_51 (by decide +kernel)

theorem complete_dot_03_52 :
    (∑ k, IntegerResidualGenerated.K0.cnum 3 k * IntegerResidualGenerated.K0.cnum 52 k) = (-88279389040244) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 3 52
    fullFactorRow03 fullFactorRow52 full_factor_row03_query full_factor_row52_query).trans
    (by decide +kernel)

theorem full_entry_03_52 :
    IntegerResidualGenerated.K0.EntryIdentity 3 52 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 3 52
    (-637357154710120020) (-5260870475388) (-88279389040244)
    (full_gram_row03_query 52) (full_residual_row03_query 52)
    complete_dot_03_52 (by decide +kernel)

theorem complete_dot_03_53 :
    (∑ k, IntegerResidualGenerated.K0.cnum 3 k * IntegerResidualGenerated.K0.cnum 53 k) = (-88279389040244) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 3 53
    fullFactorRow03 fullFactorRow53 full_factor_row03_query full_factor_row53_query).trans
    (by decide +kernel)

theorem full_entry_03_53 :
    IntegerResidualGenerated.K0.EntryIdentity 3 53 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 3 53
    (-637357154710120020) (-5260870475388) (-88279389040244)
    (full_gram_row03_query 53) (full_residual_row03_query 53)
    complete_dot_03_53 (by decide +kernel)

theorem complete_dot_03_54 :
    (∑ k, IntegerResidualGenerated.K0.cnum 3 k * IntegerResidualGenerated.K0.cnum 54 k) = (-88279389040244) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 3 54
    fullFactorRow03 fullFactorRow54 full_factor_row03_query full_factor_row54_query).trans
    (by decide +kernel)

theorem full_entry_03_54 :
    IntegerResidualGenerated.K0.EntryIdentity 3 54 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 3 54
    (-637357154710120020) (-5260870475388) (-88279389040244)
    (full_gram_row03_query 54) (full_residual_row03_query 54)
    complete_dot_03_54 (by decide +kernel)

theorem complete_dot_03_55 :
    (∑ k, IntegerResidualGenerated.K0.cnum 3 k * IntegerResidualGenerated.K0.cnum 55 k) = (-88279389040244) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 3 55
    fullFactorRow03 fullFactorRow55 full_factor_row03_query full_factor_row55_query).trans
    (by decide +kernel)

theorem full_entry_03_55 :
    IntegerResidualGenerated.K0.EntryIdentity 3 55 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 3 55
    (-637357154710120020) (-5260870475388) (-88279389040244)
    (full_gram_row03_query 55) (full_residual_row03_query 55)
    complete_dot_03_55 (by decide +kernel)

theorem complete_dot_03_56 :
    (∑ k, IntegerResidualGenerated.K0.cnum 3 k * IntegerResidualGenerated.K0.cnum 56 k) = (-88279389040244) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 3 56
    fullFactorRow03 fullFactorRow56 full_factor_row03_query full_factor_row56_query).trans
    (by decide +kernel)

theorem full_entry_03_56 :
    IntegerResidualGenerated.K0.EntryIdentity 3 56 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 3 56
    (-637357154710120020) (-5260870475388) (-88279389040244)
    (full_gram_row03_query 56) (full_residual_row03_query 56)
    complete_dot_03_56 (by decide +kernel)

theorem complete_dot_03_57 :
    (∑ k, IntegerResidualGenerated.K0.cnum 3 k * IntegerResidualGenerated.K0.cnum 57 k) = 197798651550139 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 3 57
    fullFactorRow03 fullFactorRow57 full_factor_row03_query full_factor_row57_query).trans
    (by decide +kernel)

theorem full_entry_03_57 :
    IntegerResidualGenerated.K0.EntryIdentity 3 57 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 3 57
    1428061476628975320 112730873621553 197798651550139
    (full_gram_row03_query 57) (full_residual_row03_query 57)
    complete_dot_03_57 (by decide +kernel)

theorem complete_dot_03_58 :
    (∑ k, IntegerResidualGenerated.K0.cnum 3 k * IntegerResidualGenerated.K0.cnum 58 k) = (-65128776874184) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 3 58
    fullFactorRow03 fullFactorRow58 full_factor_row03_query full_factor_row58_query).trans
    (by decide +kernel)

theorem full_entry_03_58 :
    IntegerResidualGenerated.K0.EntryIdentity 3 58 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 3 58
    (-470215009082123910) (-24282865869768) (-65128776874184)
    (full_gram_row03_query 58) (full_residual_row03_query 58)
    complete_dot_03_58 (by decide +kernel)

theorem complete_dot_03_59 :
    (∑ k, IntegerResidualGenerated.K0.cnum 3 k * IntegerResidualGenerated.K0.cnum 59 k) = (-65128776558266) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 3 59
    fullFactorRow03 fullFactorRow59 full_factor_row03_query full_factor_row59_query).trans
    (by decide +kernel)

theorem full_entry_03_59 :
    IntegerResidualGenerated.K0.EntryIdentity 3 59 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 3 59
    (-470215009082123910) (-26563722116382) (-65128776558266)
    (full_gram_row03_query 59) (full_residual_row03_query 59)
    complete_dot_03_59 (by decide +kernel)

theorem complete_dot_03_60 :
    (∑ k, IntegerResidualGenerated.K0.cnum 3 k * IntegerResidualGenerated.K0.cnum 60 k) = (-112905097398928) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 3 60
    fullFactorRow03 fullFactorRow60 full_factor_row03_query full_factor_row60_query).trans
    (by decide +kernel)

theorem full_entry_03_60 :
    IntegerResidualGenerated.K0.EntryIdentity 3 60 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 3 60
    (-815149241816210840) (-68053060236656) (-112905097398928)
    (full_gram_row03_query 60) (full_residual_row03_query 60)
    complete_dot_03_60 (by decide +kernel)

theorem complete_dot_03_61 :
    (∑ k, IntegerResidualGenerated.K0.cnum 3 k * IntegerResidualGenerated.K0.cnum 61 k) = (-88279389040244) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 3 61
    fullFactorRow03 fullFactorRow61 full_factor_row03_query full_factor_row61_query).trans
    (by decide +kernel)

theorem full_entry_03_61 :
    IntegerResidualGenerated.K0.EntryIdentity 3 61 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 3 61
    (-637357154710120020) (-5260870475388) (-88279389040244)
    (full_gram_row03_query 61) (full_residual_row03_query 61)
    complete_dot_03_61 (by decide +kernel)

theorem complete_dot_03_62 :
    (∑ k, IntegerResidualGenerated.K0.cnum 3 k * IntegerResidualGenerated.K0.cnum 62 k) = (-88279389040244) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 3 62
    fullFactorRow03 fullFactorRow62 full_factor_row03_query full_factor_row62_query).trans
    (by decide +kernel)

theorem full_entry_03_62 :
    IntegerResidualGenerated.K0.EntryIdentity 3 62 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 3 62
    (-637357154710120020) (-5260870475388) (-88279389040244)
    (full_gram_row03_query 62) (full_residual_row03_query 62)
    complete_dot_03_62 (by decide +kernel)

theorem complete_dot_03_63 :
    (∑ k, IntegerResidualGenerated.K0.cnum 3 k * IntegerResidualGenerated.K0.cnum 63 k) = (-88279389040244) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 3 63
    fullFactorRow03 fullFactorRow63 full_factor_row03_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_03_63 :
    IntegerResidualGenerated.K0.EntryIdentity 3 63 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 3 63
    (-637357154710120020) (-5260870475388) (-88279389040244)
    (full_gram_row03_query 63) (full_residual_row03_query 63)
    complete_dot_03_63 (by decide +kernel)

theorem complete_dot_03_64 :
    (∑ k, IntegerResidualGenerated.K0.cnum 3 k * IntegerResidualGenerated.K0.cnum 64 k) = (-88279389040244) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 3 64
    fullFactorRow03 fullFactorRow64 full_factor_row03_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_03_64 :
    IntegerResidualGenerated.K0.EntryIdentity 3 64 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 3 64
    (-637357154710120020) (-5260870475388) (-88279389040244)
    (full_gram_row03_query 64) (full_residual_row03_query 64)
    complete_dot_03_64 (by decide +kernel)

theorem complete_dot_03_65 :
    (∑ k, IntegerResidualGenerated.K0.cnum 3 k * IntegerResidualGenerated.K0.cnum 65 k) = (-88279389040244) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 3 65
    fullFactorRow03 fullFactorRow65 full_factor_row03_query full_factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_03_65 :
    IntegerResidualGenerated.K0.EntryIdentity 3 65 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 3 65
    (-637357154710120020) (-5260870475388) (-88279389040244)
    (full_gram_row03_query 65) (full_residual_row03_query 65)
    complete_dot_03_65 (by decide +kernel)

theorem complete_dot_03_66 :
    (∑ k, IntegerResidualGenerated.K0.cnum 3 k * IntegerResidualGenerated.K0.cnum 66 k) = (-88279389040244) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 3 66
    fullFactorRow03 fullFactorRow66 full_factor_row03_query full_factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_03_66 :
    IntegerResidualGenerated.K0.EntryIdentity 3 66 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 3 66
    (-637357154710120020) (-5260870475388) (-88279389040244)
    (full_gram_row03_query 66) (full_residual_row03_query 66)
    complete_dot_03_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
