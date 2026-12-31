/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows00/Row02Part02
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows00/Row02Part02.PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.complete_dot_02_50
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Gram.Row02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Residual.Row02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow66
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Pilot
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row66

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_dot_02_50 :
    (∑ k, IntegerResidualGenerated.H0.cnum 2 k * IntegerResidualGenerated.H0.cnum 50 k) = 18031319035390 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 2 50
    fullFactorRow02 fullFactorRow50 full_factor_row02_query full_factor_row50_query).trans
    (by decide +kernel)

theorem full_entry_02_50 :
    IntegerResidualGenerated.H0.EntryIdentity 2 50 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 2 50
    34569671460686817 8574718073610 18031319035390
    (full_gram_row02_query 50) (full_residual_row02_query 50)
    complete_dot_02_50 (by decide +kernel)

theorem complete_dot_02_51 :
    (∑ k, IntegerResidualGenerated.H0.cnum 2 k * IntegerResidualGenerated.H0.cnum 51 k) = (-94683518436770) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 2 51
    fullFactorRow02 fullFactorRow51 full_factor_row02_query full_factor_row51_query).trans
    (by decide +kernel)

theorem full_entry_02_51 :
    IntegerResidualGenerated.H0.EntryIdentity 2 51 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 2 51
    (-181527332438635040) 3791858840770 (-94683518436770)
    (full_gram_row02_query 51) (full_residual_row02_query 51)
    complete_dot_02_51 (by decide +kernel)

theorem complete_dot_02_52 :
    (∑ k, IntegerResidualGenerated.H0.cnum 2 k * IntegerResidualGenerated.H0.cnum 52 k) = (-94683518436770) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 2 52
    fullFactorRow02 fullFactorRow52 full_factor_row02_query full_factor_row52_query).trans
    (by decide +kernel)

theorem full_entry_02_52 :
    IntegerResidualGenerated.H0.EntryIdentity 2 52 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 2 52
    (-181527332438635040) 3791858840770 (-94683518436770)
    (full_gram_row02_query 52) (full_residual_row02_query 52)
    complete_dot_02_52 (by decide +kernel)

theorem complete_dot_02_53 :
    (∑ k, IntegerResidualGenerated.H0.cnum 2 k * IntegerResidualGenerated.H0.cnum 53 k) = (-94683518436770) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 2 53
    fullFactorRow02 fullFactorRow53 full_factor_row02_query full_factor_row53_query).trans
    (by decide +kernel)

theorem full_entry_02_53 :
    IntegerResidualGenerated.H0.EntryIdentity 2 53 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 2 53
    (-181527332438635040) 3791858840770 (-94683518436770)
    (full_gram_row02_query 53) (full_residual_row02_query 53)
    complete_dot_02_53 (by decide +kernel)

theorem complete_dot_02_54 :
    (∑ k, IntegerResidualGenerated.H0.cnum 2 k * IntegerResidualGenerated.H0.cnum 54 k) = (-94683518436770) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 2 54
    fullFactorRow02 fullFactorRow54 full_factor_row02_query full_factor_row54_query).trans
    (by decide +kernel)

theorem full_entry_02_54 :
    IntegerResidualGenerated.H0.EntryIdentity 2 54 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 2 54
    (-181527332438635040) 3791858840770 (-94683518436770)
    (full_gram_row02_query 54) (full_residual_row02_query 54)
    complete_dot_02_54 (by decide +kernel)

theorem complete_dot_02_55 :
    (∑ k, IntegerResidualGenerated.H0.cnum 2 k * IntegerResidualGenerated.H0.cnum 55 k) = (-94683518436770) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 2 55
    fullFactorRow02 fullFactorRow55 full_factor_row02_query full_factor_row55_query).trans
    (by decide +kernel)

theorem full_entry_02_55 :
    IntegerResidualGenerated.H0.EntryIdentity 2 55 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 2 55
    (-181527332438635040) 3791858840770 (-94683518436770)
    (full_gram_row02_query 55) (full_residual_row02_query 55)
    complete_dot_02_55 (by decide +kernel)

theorem complete_dot_02_56 :
    (∑ k, IntegerResidualGenerated.H0.cnum 2 k * IntegerResidualGenerated.H0.cnum 56 k) = (-94683518436770) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 2 56
    fullFactorRow02 fullFactorRow56 full_factor_row02_query full_factor_row56_query).trans
    (by decide +kernel)

theorem full_entry_02_56 :
    IntegerResidualGenerated.H0.EntryIdentity 2 56 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 2 56
    (-181527332438635040) 3791858840770 (-94683518436770)
    (full_gram_row02_query 56) (full_residual_row02_query 56)
    complete_dot_02_56 (by decide +kernel)

theorem complete_dot_02_57 :
    (∑ k, IntegerResidualGenerated.H0.cnum 2 k * IntegerResidualGenerated.H0.cnum 57 k) = 112481444066044 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 2 57
    fullFactorRow02 fullFactorRow57 full_factor_row02_query full_factor_row57_query).trans
    (by decide +kernel)

theorem full_entry_02_57 :
    IntegerResidualGenerated.H0.EntryIdentity 2 57 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 2 57
    215649548603409804 11558546181156 112481444066044
    (full_gram_row02_query 57) (full_residual_row02_query 57)
    complete_dot_02_57 (by decide +kernel)

theorem complete_dot_02_58 :
    (∑ k, IntegerResidualGenerated.H0.cnum 2 k * IntegerResidualGenerated.H0.cnum 58 k) = 18031326906610 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 2 58
    fullFactorRow02 fullFactorRow58 full_factor_row02_query full_factor_row58_query).trans
    (by decide +kernel)

theorem full_entry_02_58 :
    IntegerResidualGenerated.H0.EntryIdentity 2 58 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 2 58
    34569671460686817 (-6515992781610) 18031326906610
    (full_gram_row02_query 58) (full_residual_row02_query 58)
    complete_dot_02_58 (by decide +kernel)

theorem complete_dot_02_59 :
    (∑ k, IntegerResidualGenerated.H0.cnum 2 k * IntegerResidualGenerated.H0.cnum 59 k) = (-70623363519170) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 2 59
    fullFactorRow02 fullFactorRow59 full_factor_row02_query full_factor_row59_query).trans
    (by decide +kernel)

theorem full_entry_02_59 :
    IntegerResidualGenerated.H0.EntryIdentity 2 59 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 2 59
    (-135399175439062260) 7723253983170 (-70623363519170)
    (full_gram_row02_query 59) (full_residual_row02_query 59)
    complete_dot_02_59 (by decide +kernel)

theorem complete_dot_02_60 :
    (∑ k, IntegerResidualGenerated.H0.cnum 2 k * IntegerResidualGenerated.H0.cnum 60 k) = 18031319035390 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 2 60
    fullFactorRow02 fullFactorRow60 full_factor_row02_query full_factor_row60_query).trans
    (by decide +kernel)

theorem full_entry_02_60 :
    IntegerResidualGenerated.H0.EntryIdentity 2 60 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 2 60
    34569671460686817 8574718073610 18031319035390
    (full_gram_row02_query 60) (full_residual_row02_query 60)
    complete_dot_02_60 (by decide +kernel)

theorem complete_dot_02_61 :
    (∑ k, IntegerResidualGenerated.H0.cnum 2 k * IntegerResidualGenerated.H0.cnum 61 k) = (-94683518436770) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 2 61
    fullFactorRow02 fullFactorRow61 full_factor_row02_query full_factor_row61_query).trans
    (by decide +kernel)

theorem full_entry_02_61 :
    IntegerResidualGenerated.H0.EntryIdentity 2 61 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 2 61
    (-181527332438635040) 3791858840770 (-94683518436770)
    (full_gram_row02_query 61) (full_residual_row02_query 61)
    complete_dot_02_61 (by decide +kernel)

theorem complete_dot_02_62 :
    (∑ k, IntegerResidualGenerated.H0.cnum 2 k * IntegerResidualGenerated.H0.cnum 62 k) = (-94683518436770) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 2 62
    fullFactorRow02 fullFactorRow62 full_factor_row02_query full_factor_row62_query).trans
    (by decide +kernel)

theorem full_entry_02_62 :
    IntegerResidualGenerated.H0.EntryIdentity 2 62 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 2 62
    (-181527332438635040) 3791858840770 (-94683518436770)
    (full_gram_row02_query 62) (full_residual_row02_query 62)
    complete_dot_02_62 (by decide +kernel)

theorem complete_dot_02_63 :
    (∑ k, IntegerResidualGenerated.H0.cnum 2 k * IntegerResidualGenerated.H0.cnum 63 k) = (-94683518436770) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 2 63
    fullFactorRow02 fullFactorRow63 full_factor_row02_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_02_63 :
    IntegerResidualGenerated.H0.EntryIdentity 2 63 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 2 63
    (-181527332438635040) 3791858840770 (-94683518436770)
    (full_gram_row02_query 63) (full_residual_row02_query 63)
    complete_dot_02_63 (by decide +kernel)

theorem complete_dot_02_64 :
    (∑ k, IntegerResidualGenerated.H0.cnum 2 k * IntegerResidualGenerated.H0.cnum 64 k) = (-94683518436770) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 2 64
    fullFactorRow02 fullFactorRow64 full_factor_row02_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_02_64 :
    IntegerResidualGenerated.H0.EntryIdentity 2 64 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 2 64
    (-181527332438635040) 3791858840770 (-94683518436770)
    (full_gram_row02_query 64) (full_residual_row02_query 64)
    complete_dot_02_64 (by decide +kernel)

theorem complete_dot_02_65 :
    (∑ k, IntegerResidualGenerated.H0.cnum 2 k * IntegerResidualGenerated.H0.cnum 65 k) = (-94683518436770) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 2 65
    fullFactorRow02 factorRow65 full_factor_row02_query factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_02_65 :
    IntegerResidualGenerated.H0.EntryIdentity 2 65 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 2 65
    (-181527332438635040) 3791858840770 (-94683518436770)
    (full_gram_row02_query 65) (full_residual_row02_query 65)
    complete_dot_02_65 (by decide +kernel)

theorem complete_dot_02_66 :
    (∑ k, IntegerResidualGenerated.H0.cnum 2 k * IntegerResidualGenerated.H0.cnum 66 k) = (-94683518436770) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 2 66
    fullFactorRow02 factorRow66 full_factor_row02_query factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_02_66 :
    IntegerResidualGenerated.H0.EntryIdentity 2 66 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 2 66
    (-181527332438635040) 3791858840770 (-94683518436770)
    (full_gram_row02_query 66) (full_residual_row02_query 66)
    complete_dot_02_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_02_50 :
    (∑ k, IntegerResidualGenerated.K0.cnum 2 k * IntegerResidualGenerated.K0.cnum 50 k) = (-65128780336696) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 2 50
    fullFactorRow02 fullFactorRow50 full_factor_row02_query full_factor_row50_query).trans
    (by decide +kernel)

theorem full_entry_02_50 :
    IntegerResidualGenerated.K0.EntryIdentity 2 50 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 2 50
    (-470215009082123910) 715684780008 (-65128780336696)
    (full_gram_row02_query 50) (full_residual_row02_query 50)
    complete_dot_02_50 (by decide +kernel)

theorem complete_dot_02_51 :
    (∑ k, IntegerResidualGenerated.K0.cnum 2 k * IntegerResidualGenerated.K0.cnum 51 k) = (-88279383928004) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 2 51
    fullFactorRow02 fullFactorRow51 full_factor_row02_query full_factor_row51_query).trans
    (by decide +kernel)

theorem full_entry_02_51 :
    IntegerResidualGenerated.K0.EntryIdentity 2 51 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 2 51
    (-637357154710120020) (-42170082796908) (-88279383928004)
    (full_gram_row02_query 51) (full_residual_row02_query 51)
    complete_dot_02_51 (by decide +kernel)

theorem complete_dot_02_52 :
    (∑ k, IntegerResidualGenerated.K0.cnum 2 k * IntegerResidualGenerated.K0.cnum 52 k) = (-88279383928004) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 2 52
    fullFactorRow02 fullFactorRow52 full_factor_row02_query full_factor_row52_query).trans
    (by decide +kernel)

theorem full_entry_02_52 :
    IntegerResidualGenerated.K0.EntryIdentity 2 52 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 2 52
    (-637357154710120020) (-42170082796908) (-88279383928004)
    (full_gram_row02_query 52) (full_residual_row02_query 52)
    complete_dot_02_52 (by decide +kernel)

theorem complete_dot_02_53 :
    (∑ k, IntegerResidualGenerated.K0.cnum 2 k * IntegerResidualGenerated.K0.cnum 53 k) = (-88279383928004) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 2 53
    fullFactorRow02 fullFactorRow53 full_factor_row02_query full_factor_row53_query).trans
    (by decide +kernel)

theorem full_entry_02_53 :
    IntegerResidualGenerated.K0.EntryIdentity 2 53 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 2 53
    (-637357154710120020) (-42170082796908) (-88279383928004)
    (full_gram_row02_query 53) (full_residual_row02_query 53)
    complete_dot_02_53 (by decide +kernel)

theorem complete_dot_02_54 :
    (∑ k, IntegerResidualGenerated.K0.cnum 2 k * IntegerResidualGenerated.K0.cnum 54 k) = (-88279383928004) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 2 54
    fullFactorRow02 fullFactorRow54 full_factor_row02_query full_factor_row54_query).trans
    (by decide +kernel)

theorem full_entry_02_54 :
    IntegerResidualGenerated.K0.EntryIdentity 2 54 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 2 54
    (-637357154710120020) (-42170082796908) (-88279383928004)
    (full_gram_row02_query 54) (full_residual_row02_query 54)
    complete_dot_02_54 (by decide +kernel)

theorem complete_dot_02_55 :
    (∑ k, IntegerResidualGenerated.K0.cnum 2 k * IntegerResidualGenerated.K0.cnum 55 k) = (-88279383928004) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 2 55
    fullFactorRow02 fullFactorRow55 full_factor_row02_query full_factor_row55_query).trans
    (by decide +kernel)

theorem full_entry_02_55 :
    IntegerResidualGenerated.K0.EntryIdentity 2 55 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 2 55
    (-637357154710120020) (-42170082796908) (-88279383928004)
    (full_gram_row02_query 55) (full_residual_row02_query 55)
    complete_dot_02_55 (by decide +kernel)

theorem complete_dot_02_56 :
    (∑ k, IntegerResidualGenerated.K0.cnum 2 k * IntegerResidualGenerated.K0.cnum 56 k) = (-88279383928004) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 2 56
    fullFactorRow02 fullFactorRow56 full_factor_row02_query full_factor_row56_query).trans
    (by decide +kernel)

theorem full_entry_02_56 :
    IntegerResidualGenerated.K0.EntryIdentity 2 56 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 2 56
    (-637357154710120020) (-42170082796908) (-88279383928004)
    (full_gram_row02_query 56) (full_residual_row02_query 56)
    complete_dot_02_56 (by decide +kernel)

theorem complete_dot_02_57 :
    (∑ k, IntegerResidualGenerated.K0.cnum 2 k * IntegerResidualGenerated.K0.cnum 57 k) = 197798660874979 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 2 57
    fullFactorRow02 fullFactorRow57 full_factor_row02_query full_factor_row57_query).trans
    (by decide +kernel)

theorem full_entry_02_57 :
    IntegerResidualGenerated.K0.EntryIdentity 2 57 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 2 57
    1428061476628975320 45407645560233 197798660874979
    (full_gram_row02_query 57) (full_residual_row02_query 57)
    complete_dot_02_57 (by decide +kernel)

theorem complete_dot_02_58 :
    (∑ k, IntegerResidualGenerated.K0.cnum 2 k * IntegerResidualGenerated.K0.cnum 58 k) = (-65128782677984) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 2 58
    fullFactorRow02 fullFactorRow58 full_factor_row02_query full_factor_row58_query).trans
    (by decide +kernel)

theorem full_entry_02_58 :
    IntegerResidualGenerated.K0.EntryIdentity 2 58 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 2 58
    (-470215009082123910) 17619252667632 (-65128782677984)
    (full_gram_row02_query 58) (full_residual_row02_query 58)
    complete_dot_02_58 (by decide +kernel)

theorem complete_dot_02_59 :
    (∑ k, IntegerResidualGenerated.K0.cnum 2 k * IntegerResidualGenerated.K0.cnum 59 k) = (-112905099183986) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 2 59
    fullFactorRow02 fullFactorRow59 full_factor_row02_query full_factor_row59_query).trans
    (by decide +kernel)

theorem full_entry_02_59 :
    IntegerResidualGenerated.K0.EntryIdentity 2 59 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 2 59
    (-815149241816210840) (-55165346684822) (-112905099183986)
    (full_gram_row02_query 59) (full_residual_row02_query 59)
    complete_dot_02_59 (by decide +kernel)

theorem complete_dot_02_60 :
    (∑ k, IntegerResidualGenerated.K0.cnum 2 k * IntegerResidualGenerated.K0.cnum 60 k) = (-65128780336696) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 2 60
    fullFactorRow02 fullFactorRow60 full_factor_row02_query full_factor_row60_query).trans
    (by decide +kernel)

theorem full_entry_02_60 :
    IntegerResidualGenerated.K0.EntryIdentity 2 60 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 2 60
    (-470215009082123910) 715684780008 (-65128780336696)
    (full_gram_row02_query 60) (full_residual_row02_query 60)
    complete_dot_02_60 (by decide +kernel)

theorem complete_dot_02_61 :
    (∑ k, IntegerResidualGenerated.K0.cnum 2 k * IntegerResidualGenerated.K0.cnum 61 k) = (-88279383928004) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 2 61
    fullFactorRow02 fullFactorRow61 full_factor_row02_query full_factor_row61_query).trans
    (by decide +kernel)

theorem full_entry_02_61 :
    IntegerResidualGenerated.K0.EntryIdentity 2 61 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 2 61
    (-637357154710120020) (-42170082796908) (-88279383928004)
    (full_gram_row02_query 61) (full_residual_row02_query 61)
    complete_dot_02_61 (by decide +kernel)

theorem complete_dot_02_62 :
    (∑ k, IntegerResidualGenerated.K0.cnum 2 k * IntegerResidualGenerated.K0.cnum 62 k) = (-88279383928004) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 2 62
    fullFactorRow02 fullFactorRow62 full_factor_row02_query full_factor_row62_query).trans
    (by decide +kernel)

theorem full_entry_02_62 :
    IntegerResidualGenerated.K0.EntryIdentity 2 62 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 2 62
    (-637357154710120020) (-42170082796908) (-88279383928004)
    (full_gram_row02_query 62) (full_residual_row02_query 62)
    complete_dot_02_62 (by decide +kernel)

theorem complete_dot_02_63 :
    (∑ k, IntegerResidualGenerated.K0.cnum 2 k * IntegerResidualGenerated.K0.cnum 63 k) = (-88279383928004) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 2 63
    fullFactorRow02 fullFactorRow63 full_factor_row02_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_02_63 :
    IntegerResidualGenerated.K0.EntryIdentity 2 63 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 2 63
    (-637357154710120020) (-42170082796908) (-88279383928004)
    (full_gram_row02_query 63) (full_residual_row02_query 63)
    complete_dot_02_63 (by decide +kernel)

theorem complete_dot_02_64 :
    (∑ k, IntegerResidualGenerated.K0.cnum 2 k * IntegerResidualGenerated.K0.cnum 64 k) = (-88279383928004) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 2 64
    fullFactorRow02 fullFactorRow64 full_factor_row02_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_02_64 :
    IntegerResidualGenerated.K0.EntryIdentity 2 64 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 2 64
    (-637357154710120020) (-42170082796908) (-88279383928004)
    (full_gram_row02_query 64) (full_residual_row02_query 64)
    complete_dot_02_64 (by decide +kernel)

theorem complete_dot_02_65 :
    (∑ k, IntegerResidualGenerated.K0.cnum 2 k * IntegerResidualGenerated.K0.cnum 65 k) = (-88279383928004) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 2 65
    fullFactorRow02 fullFactorRow65 full_factor_row02_query full_factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_02_65 :
    IntegerResidualGenerated.K0.EntryIdentity 2 65 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 2 65
    (-637357154710120020) (-42170082796908) (-88279383928004)
    (full_gram_row02_query 65) (full_residual_row02_query 65)
    complete_dot_02_65 (by decide +kernel)

theorem complete_dot_02_66 :
    (∑ k, IntegerResidualGenerated.K0.cnum 2 k * IntegerResidualGenerated.K0.cnum 66 k) = (-88279383928004) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 2 66
    fullFactorRow02 fullFactorRow66 full_factor_row02_query full_factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_02_66 :
    IntegerResidualGenerated.K0.EntryIdentity 2 66 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 2 66
    (-637357154710120020) (-42170082796908) (-88279383928004)
    (full_gram_row02_query 66) (full_residual_row02_query 66)
    complete_dot_02_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
