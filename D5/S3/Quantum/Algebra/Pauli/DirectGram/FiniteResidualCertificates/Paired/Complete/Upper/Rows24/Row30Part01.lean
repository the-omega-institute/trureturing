/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows24/Row30Part01
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows24/Row30Part01.PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.complete_dot_30_54
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row30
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Gram.Row30
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Residual.Row30
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow66
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Pilot
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row66

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_dot_30_54 :
    (∑ k, IntegerResidualGenerated.H0.cnum 30 k * IntegerResidualGenerated.H0.cnum 54 k) = 18031323477468 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 30 54
    fullFactorRow30 fullFactorRow54 full_factor_row30_query full_factor_row54_query).trans
    (by decide +kernel)

theorem full_entry_30_54 :
    IntegerResidualGenerated.H0.EntryIdentity 30 54 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 30 54
    34569671460686817 58361689932 18031323477468
    (full_gram_row30_query 54) (full_residual_row30_query 54)
    complete_dot_30_54 (by decide +kernel)

theorem complete_dot_30_55 :
    (∑ k, IntegerResidualGenerated.H0.cnum 30 k * IntegerResidualGenerated.H0.cnum 55 k) = 18031334992699 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 30 55
    fullFactorRow30 fullFactorRow55 full_factor_row30_query full_factor_row55_query).trans
    (by decide +kernel)

theorem full_entry_30_55 :
    IntegerResidualGenerated.H0.EntryIdentity 30 55 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 30 55
    34569671460686817 (-22018650698499) 18031334992699
    (full_gram_row30_query 55) (full_residual_row30_query 55)
    complete_dot_30_55 (by decide +kernel)

theorem complete_dot_30_56 :
    (∑ k, IntegerResidualGenerated.H0.cnum 30 k * IntegerResidualGenerated.H0.cnum 56 k) = (-70623370062949) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 30 56
    fullFactorRow30 fullFactorRow56 full_factor_row30_query full_factor_row56_query).trans
    (by decide +kernel)

theorem full_entry_30_56 :
    IntegerResidualGenerated.H0.EntryIdentity 30 56 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 30 56
    (-135399175439062260) 20268993625749 (-70623370062949)
    (full_gram_row30_query 56) (full_residual_row30_query 56)
    complete_dot_30_56 (by decide +kernel)

theorem complete_dot_30_57 :
    (∑ k, IntegerResidualGenerated.H0.cnum 30 k * IntegerResidualGenerated.H0.cnum 57 k) = 112481444317840 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 30 57
    fullFactorRow30 fullFactorRow57 full_factor_row30_query full_factor_row57_query).trans
    (by decide +kernel)

theorem full_entry_30_57 :
    IntegerResidualGenerated.H0.EntryIdentity 30 57 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 30 57
    215649548603409804 11075802638160 112481444317840
    (full_gram_row30_query 57) (full_residual_row30_query 57)
    complete_dot_30_57 (by decide +kernel)

theorem complete_dot_30_58 :
    (∑ k, IntegerResidualGenerated.H0.cnum 30 k * IntegerResidualGenerated.H0.cnum 58 k) = (-94683518957826) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 30 58
    fullFactorRow30 fullFactorRow58 full_factor_row30_query full_factor_row58_query).trans
    (by decide +kernel)

theorem full_entry_30_58 :
    IntegerResidualGenerated.H0.EntryIdentity 30 58 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 30 58
    (-181527332438635040) 4790827925026 (-94683518957826)
    (full_gram_row30_query 58) (full_residual_row30_query 58)
    complete_dot_30_58 (by decide +kernel)

theorem complete_dot_30_59 :
    (∑ k, IntegerResidualGenerated.H0.cnum 30 k * IntegerResidualGenerated.H0.cnum 59 k) = (-94683516678440) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 30 59
    fullFactorRow30 fullFactorRow59 full_factor_row30_query full_factor_row59_query).trans
    (by decide +kernel)

theorem full_entry_30_59 :
    IntegerResidualGenerated.H0.EntryIdentity 30 59 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 30 59
    (-181527332438635040) 420786806440 (-94683516678440)
    (full_gram_row30_query 59) (full_residual_row30_query 59)
    complete_dot_30_59 (by decide +kernel)

theorem complete_dot_30_60 :
    (∑ k, IntegerResidualGenerated.H0.cnum 30 k * IntegerResidualGenerated.H0.cnum 60 k) = (-94683513811882) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 30 60
    fullFactorRow30 fullFactorRow60 full_factor_row30_query full_factor_row60_query).trans
    (by decide +kernel)

theorem full_entry_30_60 :
    IntegerResidualGenerated.H0.EntryIdentity 30 60 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 30 60
    (-181527332438635040) (-5074981057718) (-94683513811882)
    (full_gram_row30_query 60) (full_residual_row30_query 60)
    complete_dot_30_60 (by decide +kernel)

theorem complete_dot_30_61 :
    (∑ k, IntegerResidualGenerated.H0.cnum 30 k * IntegerResidualGenerated.H0.cnum 61 k) = (-94683518695984) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 30 61
    fullFactorRow30 fullFactorRow61 full_factor_row30_query full_factor_row61_query).trans
    (by decide +kernel)

theorem full_entry_30_61 :
    IntegerResidualGenerated.H0.EntryIdentity 30 61 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 30 61
    (-181527332438635040) 4288824180784 (-94683518695984)
    (full_gram_row30_query 61) (full_residual_row30_query 61)
    complete_dot_30_61 (by decide +kernel)

theorem complete_dot_30_62 :
    (∑ k, IntegerResidualGenerated.H0.cnum 30 k * IntegerResidualGenerated.H0.cnum 62 k) = (-94683513556654) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 30 62
    fullFactorRow30 fullFactorRow62 full_factor_row30_query full_factor_row62_query).trans
    (by decide +kernel)

theorem full_entry_30_62 :
    IntegerResidualGenerated.H0.EntryIdentity 30 62 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 30 62
    (-181527332438635040) (-5564304434546) (-94683513556654)
    (full_gram_row30_query 62) (full_residual_row30_query 62)
    complete_dot_30_62 (by decide +kernel)

theorem complete_dot_30_63 :
    (∑ k, IntegerResidualGenerated.H0.cnum 30 k * IntegerResidualGenerated.H0.cnum 63 k) = (-94683518241320) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 30 63
    fullFactorRow30 fullFactorRow63 full_factor_row30_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_30_63 :
    IntegerResidualGenerated.H0.EntryIdentity 30 63 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 30 63
    (-181527332438635040) 3417141905320 (-94683518241320)
    (full_gram_row30_query 63) (full_residual_row30_query 63)
    complete_dot_30_63 (by decide +kernel)

theorem complete_dot_30_64 :
    (∑ k, IntegerResidualGenerated.H0.cnum 30 k * IntegerResidualGenerated.H0.cnum 64 k) = 18031323477468 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 30 64
    fullFactorRow30 fullFactorRow64 full_factor_row30_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_30_64 :
    IntegerResidualGenerated.H0.EntryIdentity 30 64 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 30 64
    34569671460686817 58361689932 18031323477468
    (full_gram_row30_query 64) (full_residual_row30_query 64)
    complete_dot_30_64 (by decide +kernel)

theorem complete_dot_30_65 :
    (∑ k, IntegerResidualGenerated.H0.cnum 30 k * IntegerResidualGenerated.H0.cnum 65 k) = 18031334992699 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 30 65
    fullFactorRow30 factorRow65 full_factor_row30_query factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_30_65 :
    IntegerResidualGenerated.H0.EntryIdentity 30 65 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 30 65
    34569671460686817 (-22018650698499) 18031334992699
    (full_gram_row30_query 65) (full_residual_row30_query 65)
    complete_dot_30_65 (by decide +kernel)

theorem complete_dot_30_66 :
    (∑ k, IntegerResidualGenerated.H0.cnum 30 k * IntegerResidualGenerated.H0.cnum 66 k) = (-70623370062949) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 30 66
    fullFactorRow30 factorRow66 full_factor_row30_query factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_30_66 :
    IntegerResidualGenerated.H0.EntryIdentity 30 66 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 30 66
    (-135399175439062260) 20268993625749 (-70623370062949)
    (full_gram_row30_query 66) (full_residual_row30_query 66)
    complete_dot_30_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_30_54 :
    (∑ k, IntegerResidualGenerated.K0.cnum 30 k * IntegerResidualGenerated.K0.cnum 54 k) = (-65128776296338) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 30 54
    fullFactorRow30 fullFactorRow54 full_factor_row30_query full_factor_row54_query).trans
    (by decide +kernel)

theorem full_entry_30_54 :
    IntegerResidualGenerated.K0.EntryIdentity 30 54 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 30 54
    (-470215009082123910) (-28454782818726) (-65128776296338)
    (full_gram_row30_query 54) (full_residual_row30_query 54)
    complete_dot_30_54 (by decide +kernel)

theorem complete_dot_30_55 :
    (∑ k, IntegerResidualGenerated.K0.cnum 30 k * IntegerResidualGenerated.K0.cnum 55 k) = (-65128782270949) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 30 55
    fullFactorRow30 fullFactorRow55 full_factor_row30_query full_factor_row55_query).trans
    (by decide +kernel)

theorem full_entry_30_55 :
    IntegerResidualGenerated.K0.EntryIdentity 30 55 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 30 55
    (-470215009082123910) 14680552364577 (-65128782270949)
    (full_gram_row30_query 55) (full_residual_row30_query 55)
    complete_dot_30_55 (by decide +kernel)

theorem complete_dot_30_56 :
    (∑ k, IntegerResidualGenerated.K0.cnum 30 k * IntegerResidualGenerated.K0.cnum 56 k) = (-112905107643669) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 30 56
    fullFactorRow30 fullFactorRow56 full_factor_row30_query full_factor_row56_query).trans
    (by decide +kernel)

theorem full_entry_30_56 :
    IntegerResidualGenerated.K0.EntryIdentity 30 56 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 30 56
    (-815149241816210840) 5911644227137 (-112905107643669)
    (full_gram_row30_query 56) (full_residual_row30_query 56)
    complete_dot_30_56 (by decide +kernel)

theorem complete_dot_30_57 :
    (∑ k, IntegerResidualGenerated.K0.cnum 30 k * IntegerResidualGenerated.K0.cnum 57 k) = 197798657713730 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 30 57
    fullFactorRow30 fullFactorRow57 full_factor_row30_query full_factor_row57_query).trans
    (by decide +kernel)

theorem full_entry_30_57 :
    IntegerResidualGenerated.K0.EntryIdentity 30 57 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 30 57
    1428061476628975320 68231145736710 197798657713730
    (full_gram_row30_query 57) (full_residual_row30_query 57)
    complete_dot_30_57 (by decide +kernel)

theorem complete_dot_30_58 :
    (∑ k, IntegerResidualGenerated.K0.cnum 30 k * IntegerResidualGenerated.K0.cnum 58 k) = (-88279384650900) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 30 58
    fullFactorRow30 fullFactorRow58 full_factor_row30_query full_factor_row58_query).trans
    (by decide +kernel)

theorem full_entry_30_58 :
    IntegerResidualGenerated.K0.EntryIdentity 30 58 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 30 58
    (-637357154710120020) (-36950937774300) (-88279384650900)
    (full_gram_row30_query 58) (full_residual_row30_query 58)
    complete_dot_30_58 (by decide +kernel)

theorem complete_dot_30_59 :
    (∑ k, IntegerResidualGenerated.K0.cnum 30 k * IntegerResidualGenerated.K0.cnum 59 k) = (-88279385272084) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 30 59
    fullFactorRow30 fullFactorRow59 full_factor_row30_query full_factor_row59_query).trans
    (by decide +kernel)

theorem full_entry_30_59 :
    IntegerResidualGenerated.K0.EntryIdentity 30 59 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 30 59
    (-637357154710120020) (-32466130303068) (-88279385272084)
    (full_gram_row30_query 59) (full_residual_row30_query 59)
    complete_dot_30_59 (by decide +kernel)

theorem complete_dot_30_60 :
    (∑ k, IntegerResidualGenerated.K0.cnum 30 k * IntegerResidualGenerated.K0.cnum 60 k) = (-88279381703037) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 30 60
    fullFactorRow30 fullFactorRow60 full_factor_row30_query full_factor_row60_query).trans
    (by decide +kernel)

theorem full_entry_30_60 :
    IntegerResidualGenerated.K0.EntryIdentity 30 60 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 30 60
    (-637357154710120020) (-58233839469399) (-88279381703037)
    (full_gram_row30_query 60) (full_residual_row30_query 60)
    complete_dot_30_60 (by decide +kernel)

theorem complete_dot_30_61 :
    (∑ k, IntegerResidualGenerated.K0.cnum 30 k * IntegerResidualGenerated.K0.cnum 61 k) = (-88279383498900) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 30 61
    fullFactorRow30 fullFactorRow61 full_factor_row30_query full_factor_row61_query).trans
    (by decide +kernel)

theorem full_entry_30_61 :
    IntegerResidualGenerated.K0.EntryIdentity 30 61 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 30 61
    (-637357154710120020) (-45268116270300) (-88279383498900)
    (full_gram_row30_query 61) (full_residual_row30_query 61)
    complete_dot_30_61 (by decide +kernel)

theorem complete_dot_30_62 :
    (∑ k, IntegerResidualGenerated.K0.cnum 30 k * IntegerResidualGenerated.K0.cnum 62 k) = (-88279386137092) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 30 62
    fullFactorRow30 fullFactorRow62 full_factor_row30_query full_factor_row62_query).trans
    (by decide +kernel)

theorem full_entry_30_62 :
    IntegerResidualGenerated.K0.EntryIdentity 30 62 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 30 62
    (-637357154710120020) (-26220968899884) (-88279386137092)
    (full_gram_row30_query 62) (full_residual_row30_query 62)
    complete_dot_30_62 (by decide +kernel)

theorem complete_dot_30_63 :
    (∑ k, IntegerResidualGenerated.K0.cnum 30 k * IntegerResidualGenerated.K0.cnum 63 k) = (-88279383812878) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 30 63
    fullFactorRow30 fullFactorRow63 full_factor_row30_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_30_63 :
    IntegerResidualGenerated.K0.EntryIdentity 30 63 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 30 63
    (-637357154710120020) (-43001266383306) (-88279383812878)
    (full_gram_row30_query 63) (full_residual_row30_query 63)
    complete_dot_30_63 (by decide +kernel)

theorem complete_dot_30_64 :
    (∑ k, IntegerResidualGenerated.K0.cnum 30 k * IntegerResidualGenerated.K0.cnum 64 k) = (-65128776296338) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 30 64
    fullFactorRow30 fullFactorRow64 full_factor_row30_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_30_64 :
    IntegerResidualGenerated.K0.EntryIdentity 30 64 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 30 64
    (-470215009082123910) (-28454782818726) (-65128776296338)
    (full_gram_row30_query 64) (full_residual_row30_query 64)
    complete_dot_30_64 (by decide +kernel)

theorem complete_dot_30_65 :
    (∑ k, IntegerResidualGenerated.K0.cnum 30 k * IntegerResidualGenerated.K0.cnum 65 k) = (-65128782270949) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 30 65
    fullFactorRow30 fullFactorRow65 full_factor_row30_query full_factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_30_65 :
    IntegerResidualGenerated.K0.EntryIdentity 30 65 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 30 65
    (-470215009082123910) 14680552364577 (-65128782270949)
    (full_gram_row30_query 65) (full_residual_row30_query 65)
    complete_dot_30_65 (by decide +kernel)

theorem complete_dot_30_66 :
    (∑ k, IntegerResidualGenerated.K0.cnum 30 k * IntegerResidualGenerated.K0.cnum 66 k) = (-112905107643669) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 30 66
    fullFactorRow30 fullFactorRow66 full_factor_row30_query full_factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_30_66 :
    IntegerResidualGenerated.K0.EntryIdentity 30 66 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 30 66
    (-815149241816210840) 5911644227137 (-112905107643669)
    (full_gram_row30_query 66) (full_residual_row30_query 66)
    complete_dot_30_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
