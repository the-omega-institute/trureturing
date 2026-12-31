/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows00/Row01Part02
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows00/Row01Part02.PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.complete_dot_01_49
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Gram.Row01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Residual.Row01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow66
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Pilot
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row66

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_dot_01_49 :
    (∑ k, IntegerResidualGenerated.H0.cnum 1 k * IntegerResidualGenerated.H0.cnum 49 k) = 18031326159742 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 1 49
    fullFactorRow01 fullFactorRow49 full_factor_row01_query full_factor_row49_query).trans
    (by decide +kernel)

theorem full_entry_01_49 :
    IntegerResidualGenerated.H0.EntryIdentity 1 49 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 1 49
    34569671460686817 (-5084096705142) 18031326159742
    (full_gram_row01_query 49) (full_residual_row01_query 49)
    complete_dot_01_49 (by decide +kernel)

theorem complete_dot_01_50 :
    (∑ k, IntegerResidualGenerated.H0.cnum 1 k * IntegerResidualGenerated.H0.cnum 50 k) = 18031326159742 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 1 50
    fullFactorRow01 fullFactorRow50 full_factor_row01_query full_factor_row50_query).trans
    (by decide +kernel)

theorem full_entry_01_50 :
    IntegerResidualGenerated.H0.EntryIdentity 1 50 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 1 50
    34569671460686817 (-5084096705142) 18031326159742
    (full_gram_row01_query 50) (full_residual_row01_query 50)
    complete_dot_01_50 (by decide +kernel)

theorem complete_dot_01_51 :
    (∑ k, IntegerResidualGenerated.H0.cnum 1 k * IntegerResidualGenerated.H0.cnum 51 k) = (-94683513823514) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 1 51
    fullFactorRow01 fullFactorRow51 full_factor_row01_query full_factor_row51_query).trans
    (by decide +kernel)

theorem full_entry_01_51 :
    IntegerResidualGenerated.H0.EntryIdentity 1 51 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 1 51
    (-181527332438635040) (-5052680175686) (-94683513823514)
    (full_gram_row01_query 51) (full_residual_row01_query 51)
    complete_dot_01_51 (by decide +kernel)

theorem complete_dot_01_52 :
    (∑ k, IntegerResidualGenerated.H0.cnum 1 k * IntegerResidualGenerated.H0.cnum 52 k) = (-94683513823514) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 1 52
    fullFactorRow01 fullFactorRow52 full_factor_row01_query full_factor_row52_query).trans
    (by decide +kernel)

theorem full_entry_01_52 :
    IntegerResidualGenerated.H0.EntryIdentity 1 52 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 1 52
    (-181527332438635040) (-5052680175686) (-94683513823514)
    (full_gram_row01_query 52) (full_residual_row01_query 52)
    complete_dot_01_52 (by decide +kernel)

theorem complete_dot_01_53 :
    (∑ k, IntegerResidualGenerated.H0.cnum 1 k * IntegerResidualGenerated.H0.cnum 53 k) = (-94683513823514) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 1 53
    fullFactorRow01 fullFactorRow53 full_factor_row01_query full_factor_row53_query).trans
    (by decide +kernel)

theorem full_entry_01_53 :
    IntegerResidualGenerated.H0.EntryIdentity 1 53 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 1 53
    (-181527332438635040) (-5052680175686) (-94683513823514)
    (full_gram_row01_query 53) (full_residual_row01_query 53)
    complete_dot_01_53 (by decide +kernel)

theorem complete_dot_01_54 :
    (∑ k, IntegerResidualGenerated.H0.cnum 1 k * IntegerResidualGenerated.H0.cnum 54 k) = (-94683513823514) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 1 54
    fullFactorRow01 fullFactorRow54 full_factor_row01_query full_factor_row54_query).trans
    (by decide +kernel)

theorem full_entry_01_54 :
    IntegerResidualGenerated.H0.EntryIdentity 1 54 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 1 54
    (-181527332438635040) (-5052680175686) (-94683513823514)
    (full_gram_row01_query 54) (full_residual_row01_query 54)
    complete_dot_01_54 (by decide +kernel)

theorem complete_dot_01_55 :
    (∑ k, IntegerResidualGenerated.H0.cnum 1 k * IntegerResidualGenerated.H0.cnum 55 k) = (-94683513823514) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 1 55
    fullFactorRow01 fullFactorRow55 full_factor_row01_query full_factor_row55_query).trans
    (by decide +kernel)

theorem full_entry_01_55 :
    IntegerResidualGenerated.H0.EntryIdentity 1 55 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 1 55
    (-181527332438635040) (-5052680175686) (-94683513823514)
    (full_gram_row01_query 55) (full_residual_row01_query 55)
    complete_dot_01_55 (by decide +kernel)

theorem complete_dot_01_56 :
    (∑ k, IntegerResidualGenerated.H0.cnum 1 k * IntegerResidualGenerated.H0.cnum 56 k) = (-94683513823514) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 1 56
    fullFactorRow01 fullFactorRow56 full_factor_row01_query full_factor_row56_query).trans
    (by decide +kernel)

theorem full_entry_01_56 :
    IntegerResidualGenerated.H0.EntryIdentity 1 56 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 1 56
    (-181527332438635040) (-5052680175686) (-94683513823514)
    (full_gram_row01_query 56) (full_residual_row01_query 56)
    complete_dot_01_56 (by decide +kernel)

theorem complete_dot_01_57 :
    (∑ k, IntegerResidualGenerated.H0.cnum 1 k * IntegerResidualGenerated.H0.cnum 57 k) = 112481453883220 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 1 57
    fullFactorRow01 fullFactorRow57 full_factor_row01_query full_factor_row57_query).trans
    (by decide +kernel)

theorem full_entry_01_57 :
    IntegerResidualGenerated.H0.EntryIdentity 1 57 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 1 57
    215649548603409804 (-7262953463220) 112481453883220
    (full_gram_row01_query 57) (full_residual_row01_query 57)
    complete_dot_01_57 (by decide +kernel)

theorem complete_dot_01_58 :
    (∑ k, IntegerResidualGenerated.H0.cnum 1 k * IntegerResidualGenerated.H0.cnum 58 k) = (-70623368895702) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 1 58
    fullFactorRow01 fullFactorRow58 full_factor_row01_query full_factor_row58_query).trans
    (by decide +kernel)

theorem full_entry_01_58 :
    IntegerResidualGenerated.H0.EntryIdentity 1 58 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 1 58
    (-135399175439062260) 18031146510102 (-70623368895702)
    (full_gram_row01_query 58) (full_residual_row01_query 58)
    complete_dot_01_58 (by decide +kernel)

theorem complete_dot_01_59 :
    (∑ k, IntegerResidualGenerated.H0.cnum 1 k * IntegerResidualGenerated.H0.cnum 59 k) = 18031326159742 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 1 59
    fullFactorRow01 fullFactorRow59 full_factor_row01_query full_factor_row59_query).trans
    (by decide +kernel)

theorem full_entry_01_59 :
    IntegerResidualGenerated.H0.EntryIdentity 1 59 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 1 59
    34569671460686817 (-5084096705142) 18031326159742
    (full_gram_row01_query 59) (full_residual_row01_query 59)
    complete_dot_01_59 (by decide +kernel)

theorem complete_dot_01_60 :
    (∑ k, IntegerResidualGenerated.H0.cnum 1 k * IntegerResidualGenerated.H0.cnum 60 k) = 18031326159742 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 1 60
    fullFactorRow01 fullFactorRow60 full_factor_row01_query full_factor_row60_query).trans
    (by decide +kernel)

theorem full_entry_01_60 :
    IntegerResidualGenerated.H0.EntryIdentity 1 60 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 1 60
    34569671460686817 (-5084096705142) 18031326159742
    (full_gram_row01_query 60) (full_residual_row01_query 60)
    complete_dot_01_60 (by decide +kernel)

theorem complete_dot_01_61 :
    (∑ k, IntegerResidualGenerated.H0.cnum 1 k * IntegerResidualGenerated.H0.cnum 61 k) = (-94683513823514) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 1 61
    fullFactorRow01 fullFactorRow61 full_factor_row01_query full_factor_row61_query).trans
    (by decide +kernel)

theorem full_entry_01_61 :
    IntegerResidualGenerated.H0.EntryIdentity 1 61 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 1 61
    (-181527332438635040) (-5052680175686) (-94683513823514)
    (full_gram_row01_query 61) (full_residual_row01_query 61)
    complete_dot_01_61 (by decide +kernel)

theorem complete_dot_01_62 :
    (∑ k, IntegerResidualGenerated.H0.cnum 1 k * IntegerResidualGenerated.H0.cnum 62 k) = (-94683513823514) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 1 62
    fullFactorRow01 fullFactorRow62 full_factor_row01_query full_factor_row62_query).trans
    (by decide +kernel)

theorem full_entry_01_62 :
    IntegerResidualGenerated.H0.EntryIdentity 1 62 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 1 62
    (-181527332438635040) (-5052680175686) (-94683513823514)
    (full_gram_row01_query 62) (full_residual_row01_query 62)
    complete_dot_01_62 (by decide +kernel)

theorem complete_dot_01_63 :
    (∑ k, IntegerResidualGenerated.H0.cnum 1 k * IntegerResidualGenerated.H0.cnum 63 k) = (-94683513823514) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 1 63
    fullFactorRow01 fullFactorRow63 full_factor_row01_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_01_63 :
    IntegerResidualGenerated.H0.EntryIdentity 1 63 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 1 63
    (-181527332438635040) (-5052680175686) (-94683513823514)
    (full_gram_row01_query 63) (full_residual_row01_query 63)
    complete_dot_01_63 (by decide +kernel)

theorem complete_dot_01_64 :
    (∑ k, IntegerResidualGenerated.H0.cnum 1 k * IntegerResidualGenerated.H0.cnum 64 k) = (-94683513823514) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 1 64
    fullFactorRow01 fullFactorRow64 full_factor_row01_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_01_64 :
    IntegerResidualGenerated.H0.EntryIdentity 1 64 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 1 64
    (-181527332438635040) (-5052680175686) (-94683513823514)
    (full_gram_row01_query 64) (full_residual_row01_query 64)
    complete_dot_01_64 (by decide +kernel)

theorem complete_dot_01_65 :
    (∑ k, IntegerResidualGenerated.H0.cnum 1 k * IntegerResidualGenerated.H0.cnum 65 k) = (-94683513823514) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 1 65
    fullFactorRow01 factorRow65 full_factor_row01_query factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_01_65 :
    IntegerResidualGenerated.H0.EntryIdentity 1 65 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 1 65
    (-181527332438635040) (-5052680175686) (-94683513823514)
    (full_gram_row01_query 65) (full_residual_row01_query 65)
    complete_dot_01_65 (by decide +kernel)

theorem complete_dot_01_66 :
    (∑ k, IntegerResidualGenerated.H0.cnum 1 k * IntegerResidualGenerated.H0.cnum 66 k) = (-94683513823514) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 1 66
    fullFactorRow01 factorRow66 full_factor_row01_query factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_01_66 :
    IntegerResidualGenerated.H0.EntryIdentity 1 66 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 1 66
    (-181527332438635040) (-5052680175686) (-94683513823514)
    (full_gram_row01_query 66) (full_residual_row01_query 66)
    complete_dot_01_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_01_49 :
    (∑ k, IntegerResidualGenerated.K0.cnum 1 k * IntegerResidualGenerated.K0.cnum 49 k) = (-65128779789300) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 1 49
    fullFactorRow01 fullFactorRow49 full_factor_row01_query full_factor_row49_query).trans
    (by decide +kernel)

theorem full_entry_01_49 :
    IntegerResidualGenerated.K0.EntryIdentity 1 49 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 1 49
    (-470215009082123910) (-3236390081100) (-65128779789300)
    (full_gram_row01_query 49) (full_residual_row01_query 49)
    complete_dot_01_49 (by decide +kernel)

theorem complete_dot_01_50 :
    (∑ k, IntegerResidualGenerated.K0.cnum 1 k * IntegerResidualGenerated.K0.cnum 50 k) = (-65128779789300) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 1 50
    fullFactorRow01 fullFactorRow50 full_factor_row01_query full_factor_row50_query).trans
    (by decide +kernel)

theorem full_entry_01_50 :
    IntegerResidualGenerated.K0.EntryIdentity 1 50 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 1 50
    (-470215009082123910) (-3236390081100) (-65128779789300)
    (full_gram_row01_query 50) (full_residual_row01_query 50)
    complete_dot_01_50 (by decide +kernel)

theorem complete_dot_01_51 :
    (∑ k, IntegerResidualGenerated.K0.cnum 1 k * IntegerResidualGenerated.K0.cnum 51 k) = (-88279386636472) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 1 51
    fullFactorRow01 fullFactorRow51 full_factor_row01_query full_factor_row51_query).trans
    (by decide +kernel)

theorem full_entry_01_51 :
    IntegerResidualGenerated.K0.EntryIdentity 1 51 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 1 51
    (-637357154710120020) (-22615558659144) (-88279386636472)
    (full_gram_row01_query 51) (full_residual_row01_query 51)
    complete_dot_01_51 (by decide +kernel)

theorem complete_dot_01_52 :
    (∑ k, IntegerResidualGenerated.K0.cnum 1 k * IntegerResidualGenerated.K0.cnum 52 k) = (-88279386636472) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 1 52
    fullFactorRow01 fullFactorRow52 full_factor_row01_query full_factor_row52_query).trans
    (by decide +kernel)

theorem full_entry_01_52 :
    IntegerResidualGenerated.K0.EntryIdentity 1 52 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 1 52
    (-637357154710120020) (-22615558659144) (-88279386636472)
    (full_gram_row01_query 52) (full_residual_row01_query 52)
    complete_dot_01_52 (by decide +kernel)

theorem complete_dot_01_53 :
    (∑ k, IntegerResidualGenerated.K0.cnum 1 k * IntegerResidualGenerated.K0.cnum 53 k) = (-88279386636472) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 1 53
    fullFactorRow01 fullFactorRow53 full_factor_row01_query full_factor_row53_query).trans
    (by decide +kernel)

theorem full_entry_01_53 :
    IntegerResidualGenerated.K0.EntryIdentity 1 53 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 1 53
    (-637357154710120020) (-22615558659144) (-88279386636472)
    (full_gram_row01_query 53) (full_residual_row01_query 53)
    complete_dot_01_53 (by decide +kernel)

theorem complete_dot_01_54 :
    (∑ k, IntegerResidualGenerated.K0.cnum 1 k * IntegerResidualGenerated.K0.cnum 54 k) = (-88279386636472) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 1 54
    fullFactorRow01 fullFactorRow54 full_factor_row01_query full_factor_row54_query).trans
    (by decide +kernel)

theorem full_entry_01_54 :
    IntegerResidualGenerated.K0.EntryIdentity 1 54 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 1 54
    (-637357154710120020) (-22615558659144) (-88279386636472)
    (full_gram_row01_query 54) (full_residual_row01_query 54)
    complete_dot_01_54 (by decide +kernel)

theorem complete_dot_01_55 :
    (∑ k, IntegerResidualGenerated.K0.cnum 1 k * IntegerResidualGenerated.K0.cnum 55 k) = (-88279386636472) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 1 55
    fullFactorRow01 fullFactorRow55 full_factor_row01_query full_factor_row55_query).trans
    (by decide +kernel)

theorem full_entry_01_55 :
    IntegerResidualGenerated.K0.EntryIdentity 1 55 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 1 55
    (-637357154710120020) (-22615558659144) (-88279386636472)
    (full_gram_row01_query 55) (full_residual_row01_query 55)
    complete_dot_01_55 (by decide +kernel)

theorem complete_dot_01_56 :
    (∑ k, IntegerResidualGenerated.K0.cnum 1 k * IntegerResidualGenerated.K0.cnum 56 k) = (-88279386636472) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 1 56
    fullFactorRow01 fullFactorRow56 full_factor_row01_query full_factor_row56_query).trans
    (by decide +kernel)

theorem full_entry_01_56 :
    IntegerResidualGenerated.K0.EntryIdentity 1 56 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 1 56
    (-637357154710120020) (-22615558659144) (-88279386636472)
    (full_gram_row01_query 56) (full_residual_row01_query 56)
    complete_dot_01_56 (by decide +kernel)

theorem complete_dot_01_57 :
    (∑ k, IntegerResidualGenerated.K0.cnum 1 k * IntegerResidualGenerated.K0.cnum 57 k) = 197798651504841 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 1 57
    fullFactorRow01 fullFactorRow57 full_factor_row01_query full_factor_row57_query).trans
    (by decide +kernel)

theorem full_entry_01_57 :
    IntegerResidualGenerated.K0.EntryIdentity 1 57 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 1 57
    1428061476628975320 113057914898907 197798651504841
    (full_gram_row01_query 57) (full_residual_row01_query 57)
    complete_dot_01_57 (by decide +kernel)

theorem complete_dot_01_58 :
    (∑ k, IntegerResidualGenerated.K0.cnum 1 k * IntegerResidualGenerated.K0.cnum 58 k) = (-112905099451028) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 1 58
    fullFactorRow01 fullFactorRow58 full_factor_row01_query full_factor_row58_query).trans
    (by decide +kernel)

theorem full_entry_01_58 :
    IntegerResidualGenerated.K0.EntryIdentity 1 58 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 1 58
    (-815149241816210840) (-53237364063356) (-112905099451028)
    (full_gram_row01_query 58) (full_residual_row01_query 58)
    complete_dot_01_58 (by decide +kernel)

theorem complete_dot_01_59 :
    (∑ k, IntegerResidualGenerated.K0.cnum 1 k * IntegerResidualGenerated.K0.cnum 59 k) = (-65128779789300) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 1 59
    fullFactorRow01 fullFactorRow59 full_factor_row01_query full_factor_row59_query).trans
    (by decide +kernel)

theorem full_entry_01_59 :
    IntegerResidualGenerated.K0.EntryIdentity 1 59 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 1 59
    (-470215009082123910) (-3236390081100) (-65128779789300)
    (full_gram_row01_query 59) (full_residual_row01_query 59)
    complete_dot_01_59 (by decide +kernel)

theorem complete_dot_01_60 :
    (∑ k, IntegerResidualGenerated.K0.cnum 1 k * IntegerResidualGenerated.K0.cnum 60 k) = (-65128779789300) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 1 60
    fullFactorRow01 fullFactorRow60 full_factor_row01_query full_factor_row60_query).trans
    (by decide +kernel)

theorem full_entry_01_60 :
    IntegerResidualGenerated.K0.EntryIdentity 1 60 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 1 60
    (-470215009082123910) (-3236390081100) (-65128779789300)
    (full_gram_row01_query 60) (full_residual_row01_query 60)
    complete_dot_01_60 (by decide +kernel)

theorem complete_dot_01_61 :
    (∑ k, IntegerResidualGenerated.K0.cnum 1 k * IntegerResidualGenerated.K0.cnum 61 k) = (-88279386636472) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 1 61
    fullFactorRow01 fullFactorRow61 full_factor_row01_query full_factor_row61_query).trans
    (by decide +kernel)

theorem full_entry_01_61 :
    IntegerResidualGenerated.K0.EntryIdentity 1 61 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 1 61
    (-637357154710120020) (-22615558659144) (-88279386636472)
    (full_gram_row01_query 61) (full_residual_row01_query 61)
    complete_dot_01_61 (by decide +kernel)

theorem complete_dot_01_62 :
    (∑ k, IntegerResidualGenerated.K0.cnum 1 k * IntegerResidualGenerated.K0.cnum 62 k) = (-88279386636472) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 1 62
    fullFactorRow01 fullFactorRow62 full_factor_row01_query full_factor_row62_query).trans
    (by decide +kernel)

theorem full_entry_01_62 :
    IntegerResidualGenerated.K0.EntryIdentity 1 62 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 1 62
    (-637357154710120020) (-22615558659144) (-88279386636472)
    (full_gram_row01_query 62) (full_residual_row01_query 62)
    complete_dot_01_62 (by decide +kernel)

theorem complete_dot_01_63 :
    (∑ k, IntegerResidualGenerated.K0.cnum 1 k * IntegerResidualGenerated.K0.cnum 63 k) = (-88279386636472) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 1 63
    fullFactorRow01 fullFactorRow63 full_factor_row01_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_01_63 :
    IntegerResidualGenerated.K0.EntryIdentity 1 63 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 1 63
    (-637357154710120020) (-22615558659144) (-88279386636472)
    (full_gram_row01_query 63) (full_residual_row01_query 63)
    complete_dot_01_63 (by decide +kernel)

theorem complete_dot_01_64 :
    (∑ k, IntegerResidualGenerated.K0.cnum 1 k * IntegerResidualGenerated.K0.cnum 64 k) = (-88279386636472) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 1 64
    fullFactorRow01 fullFactorRow64 full_factor_row01_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_01_64 :
    IntegerResidualGenerated.K0.EntryIdentity 1 64 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 1 64
    (-637357154710120020) (-22615558659144) (-88279386636472)
    (full_gram_row01_query 64) (full_residual_row01_query 64)
    complete_dot_01_64 (by decide +kernel)

theorem complete_dot_01_65 :
    (∑ k, IntegerResidualGenerated.K0.cnum 1 k * IntegerResidualGenerated.K0.cnum 65 k) = (-88279386636472) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 1 65
    fullFactorRow01 fullFactorRow65 full_factor_row01_query full_factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_01_65 :
    IntegerResidualGenerated.K0.EntryIdentity 1 65 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 1 65
    (-637357154710120020) (-22615558659144) (-88279386636472)
    (full_gram_row01_query 65) (full_residual_row01_query 65)
    complete_dot_01_65 (by decide +kernel)

theorem complete_dot_01_66 :
    (∑ k, IntegerResidualGenerated.K0.cnum 1 k * IntegerResidualGenerated.K0.cnum 66 k) = (-88279386636472) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 1 66
    fullFactorRow01 fullFactorRow66 full_factor_row01_query full_factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_01_66 :
    IntegerResidualGenerated.K0.EntryIdentity 1 66 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 1 66
    (-637357154710120020) (-22615558659144) (-88279386636472)
    (full_gram_row01_query 66) (full_residual_row01_query 66)
    complete_dot_01_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
