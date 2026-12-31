/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows00/Row23Part01
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows00/Row23Part01.PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.complete_dot_23_47
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row23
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Gram.Row23
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Residual.Row23
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow66
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Pilot
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row66

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_dot_23_47 :
    (∑ k, IntegerResidualGenerated.H0.cnum 23 k * IntegerResidualGenerated.H0.cnum 47 k) = 112481453162667 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 23 47
    fullFactorRow23 fullFactorRow47 full_factor_row23_query full_factor_row47_query).trans
    (by decide +kernel)

theorem full_entry_23_47 :
    IntegerResidualGenerated.H0.EntryIdentity 23 47 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 23 47
    215649548603409804 (-5881508531067) 112481453162667
    (full_gram_row23_query 47) (full_residual_row23_query 47)
    complete_dot_23_47 (by decide +kernel)

theorem complete_dot_23_48 :
    (∑ k, IntegerResidualGenerated.H0.cnum 23 k * IntegerResidualGenerated.H0.cnum 48 k) = (-94683523704290) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 23 48
    fullFactorRow23 fullFactorRow48 full_factor_row23_query full_factor_row48_query).trans
    (by decide +kernel)

theorem full_entry_23_48 :
    IntegerResidualGenerated.H0.EntryIdentity 23 48 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 23 48
    (-181527332438635040) 13890753452290 (-94683523704290)
    (full_gram_row23_query 48) (full_residual_row23_query 48)
    complete_dot_23_48 (by decide +kernel)

theorem complete_dot_23_49 :
    (∑ k, IntegerResidualGenerated.H0.cnum 23 k * IntegerResidualGenerated.H0.cnum 49 k) = (-94683519820393) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 23 49
    fullFactorRow23 fullFactorRow49 full_factor_row23_query full_factor_row49_query).trans
    (by decide +kernel)

theorem full_entry_23_49 :
    IntegerResidualGenerated.H0.EntryIdentity 23 49 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 23 49
    (-181527332438635040) 6444542239993 (-94683519820393)
    (full_gram_row23_query 49) (full_residual_row23_query 49)
    complete_dot_23_49 (by decide +kernel)

theorem complete_dot_23_50 :
    (∑ k, IntegerResidualGenerated.H0.cnum 23 k * IntegerResidualGenerated.H0.cnum 50 k) = (-94683518901587) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 23 50
    fullFactorRow23 fullFactorRow50 full_factor_row23_query full_factor_row50_query).trans
    (by decide +kernel)

theorem full_entry_23_50 :
    IntegerResidualGenerated.H0.EntryIdentity 23 50 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 23 50
    (-181527332438635040) 4683006457987 (-94683518901587)
    (full_gram_row23_query 50) (full_residual_row23_query 50)
    complete_dot_23_50 (by decide +kernel)

theorem complete_dot_23_51 :
    (∑ k, IntegerResidualGenerated.H0.cnum 23 k * IntegerResidualGenerated.H0.cnum 51 k) = (-94683523246867) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 23 51
    fullFactorRow23 fullFactorRow51 full_factor_row23_query full_factor_row51_query).trans
    (by decide +kernel)

theorem full_entry_23_51 :
    IntegerResidualGenerated.H0.EntryIdentity 23 51 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 23 51
    (-181527332438635040) 13013781619267 (-94683523246867)
    (full_gram_row23_query 51) (full_residual_row23_query 51)
    complete_dot_23_51 (by decide +kernel)

theorem complete_dot_23_52 :
    (∑ k, IntegerResidualGenerated.H0.cnum 23 k * IntegerResidualGenerated.H0.cnum 52 k) = (-94683518811798) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 23 52
    fullFactorRow23 fullFactorRow52 full_factor_row23_query full_factor_row52_query).trans
    (by decide +kernel)

theorem full_entry_23_52 :
    IntegerResidualGenerated.H0.EntryIdentity 23 52 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 23 52
    (-181527332438635040) 4510862897398 (-94683518811798)
    (full_gram_row23_query 52) (full_residual_row23_query 52)
    complete_dot_23_52 (by decide +kernel)

theorem complete_dot_23_53 :
    (∑ k, IntegerResidualGenerated.H0.cnum 23 k * IntegerResidualGenerated.H0.cnum 53 k) = (-94683522578720) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 23 53
    fullFactorRow23 fullFactorRow53 full_factor_row23_query full_factor_row53_query).trans
    (by decide +kernel)

theorem full_entry_23_53 :
    IntegerResidualGenerated.H0.EntryIdentity 23 53 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 23 53
    (-181527332438635040) 11732809522720 (-94683522578720)
    (full_gram_row23_query 53) (full_residual_row23_query 53)
    complete_dot_23_53 (by decide +kernel)

theorem complete_dot_23_54 :
    (∑ k, IntegerResidualGenerated.H0.cnum 23 k * IntegerResidualGenerated.H0.cnum 54 k) = 18031313259952 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 23 54
    fullFactorRow23 fullFactorRow54 full_factor_row23_query full_factor_row54_query).trans
    (by decide +kernel)

theorem full_entry_23_54 :
    IntegerResidualGenerated.H0.EntryIdentity 23 54 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 23 54
    34569671460686817 19647393582648 18031313259952
    (full_gram_row23_query 54) (full_residual_row23_query 54)
    complete_dot_23_54 (by decide +kernel)

theorem complete_dot_23_55 :
    (∑ k, IntegerResidualGenerated.H0.cnum 23 k * IntegerResidualGenerated.H0.cnum 55 k) = (-70623371485452) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 23 55
    fullFactorRow23 fullFactorRow55 full_factor_row23_query full_factor_row55_query).trans
    (by decide +kernel)

theorem full_entry_23_55 :
    IntegerResidualGenerated.H0.EntryIdentity 23 55 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 23 55
    (-135399175439062260) 22996217799852 (-70623371485452)
    (full_gram_row23_query 55) (full_residual_row23_query 55)
    complete_dot_23_55 (by decide +kernel)

theorem complete_dot_23_56 :
    (∑ k, IntegerResidualGenerated.H0.cnum 23 k * IntegerResidualGenerated.H0.cnum 56 k) = 18031319337168 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 23 56
    fullFactorRow23 fullFactorRow56 full_factor_row23_query full_factor_row56_query).trans
    (by decide +kernel)

theorem full_entry_23_56 :
    IntegerResidualGenerated.H0.EntryIdentity 23 56 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 23 56
    34569671460686817 7996148990232 18031319337168
    (full_gram_row23_query 56) (full_residual_row23_query 56)
    complete_dot_23_56 (by decide +kernel)

theorem complete_dot_23_57 :
    (∑ k, IntegerResidualGenerated.H0.cnum 23 k * IntegerResidualGenerated.H0.cnum 57 k) = 112481453162667 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 23 57
    fullFactorRow23 fullFactorRow57 full_factor_row23_query full_factor_row57_query).trans
    (by decide +kernel)

theorem full_entry_23_57 :
    IntegerResidualGenerated.H0.EntryIdentity 23 57 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 23 57
    215649548603409804 (-5881508531067) 112481453162667
    (full_gram_row23_query 57) (full_residual_row23_query 57)
    complete_dot_23_57 (by decide +kernel)

theorem complete_dot_23_58 :
    (∑ k, IntegerResidualGenerated.H0.cnum 23 k * IntegerResidualGenerated.H0.cnum 58 k) = (-94683523704290) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 23 58
    fullFactorRow23 fullFactorRow58 full_factor_row23_query full_factor_row58_query).trans
    (by decide +kernel)

theorem full_entry_23_58 :
    IntegerResidualGenerated.H0.EntryIdentity 23 58 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 23 58
    (-181527332438635040) 13890753452290 (-94683523704290)
    (full_gram_row23_query 58) (full_residual_row23_query 58)
    complete_dot_23_58 (by decide +kernel)

theorem complete_dot_23_59 :
    (∑ k, IntegerResidualGenerated.H0.cnum 23 k * IntegerResidualGenerated.H0.cnum 59 k) = (-94683519820393) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 23 59
    fullFactorRow23 fullFactorRow59 full_factor_row23_query full_factor_row59_query).trans
    (by decide +kernel)

theorem full_entry_23_59 :
    IntegerResidualGenerated.H0.EntryIdentity 23 59 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 23 59
    (-181527332438635040) 6444542239993 (-94683519820393)
    (full_gram_row23_query 59) (full_residual_row23_query 59)
    complete_dot_23_59 (by decide +kernel)

theorem complete_dot_23_60 :
    (∑ k, IntegerResidualGenerated.H0.cnum 23 k * IntegerResidualGenerated.H0.cnum 60 k) = (-94683518901587) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 23 60
    fullFactorRow23 fullFactorRow60 full_factor_row23_query full_factor_row60_query).trans
    (by decide +kernel)

theorem full_entry_23_60 :
    IntegerResidualGenerated.H0.EntryIdentity 23 60 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 23 60
    (-181527332438635040) 4683006457987 (-94683518901587)
    (full_gram_row23_query 60) (full_residual_row23_query 60)
    complete_dot_23_60 (by decide +kernel)

theorem complete_dot_23_61 :
    (∑ k, IntegerResidualGenerated.H0.cnum 23 k * IntegerResidualGenerated.H0.cnum 61 k) = (-94683523246867) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 23 61
    fullFactorRow23 fullFactorRow61 full_factor_row23_query full_factor_row61_query).trans
    (by decide +kernel)

theorem full_entry_23_61 :
    IntegerResidualGenerated.H0.EntryIdentity 23 61 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 23 61
    (-181527332438635040) 13013781619267 (-94683523246867)
    (full_gram_row23_query 61) (full_residual_row23_query 61)
    complete_dot_23_61 (by decide +kernel)

theorem complete_dot_23_62 :
    (∑ k, IntegerResidualGenerated.H0.cnum 23 k * IntegerResidualGenerated.H0.cnum 62 k) = (-94683518811798) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 23 62
    fullFactorRow23 fullFactorRow62 full_factor_row23_query full_factor_row62_query).trans
    (by decide +kernel)

theorem full_entry_23_62 :
    IntegerResidualGenerated.H0.EntryIdentity 23 62 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 23 62
    (-181527332438635040) 4510862897398 (-94683518811798)
    (full_gram_row23_query 62) (full_residual_row23_query 62)
    complete_dot_23_62 (by decide +kernel)

theorem complete_dot_23_63 :
    (∑ k, IntegerResidualGenerated.H0.cnum 23 k * IntegerResidualGenerated.H0.cnum 63 k) = (-94683522578720) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 23 63
    fullFactorRow23 fullFactorRow63 full_factor_row23_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_23_63 :
    IntegerResidualGenerated.H0.EntryIdentity 23 63 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 23 63
    (-181527332438635040) 11732809522720 (-94683522578720)
    (full_gram_row23_query 63) (full_residual_row23_query 63)
    complete_dot_23_63 (by decide +kernel)

theorem complete_dot_23_64 :
    (∑ k, IntegerResidualGenerated.H0.cnum 23 k * IntegerResidualGenerated.H0.cnum 64 k) = 18031313259952 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 23 64
    fullFactorRow23 fullFactorRow64 full_factor_row23_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_23_64 :
    IntegerResidualGenerated.H0.EntryIdentity 23 64 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 23 64
    34569671460686817 19647393582648 18031313259952
    (full_gram_row23_query 64) (full_residual_row23_query 64)
    complete_dot_23_64 (by decide +kernel)

theorem complete_dot_23_65 :
    (∑ k, IntegerResidualGenerated.H0.cnum 23 k * IntegerResidualGenerated.H0.cnum 65 k) = (-70623371485452) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 23 65
    fullFactorRow23 factorRow65 full_factor_row23_query factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_23_65 :
    IntegerResidualGenerated.H0.EntryIdentity 23 65 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 23 65
    (-135399175439062260) 22996217799852 (-70623371485452)
    (full_gram_row23_query 65) (full_residual_row23_query 65)
    complete_dot_23_65 (by decide +kernel)

theorem complete_dot_23_66 :
    (∑ k, IntegerResidualGenerated.H0.cnum 23 k * IntegerResidualGenerated.H0.cnum 66 k) = 18031319337168 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 23 66
    fullFactorRow23 factorRow66 full_factor_row23_query factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_23_66 :
    IntegerResidualGenerated.H0.EntryIdentity 23 66 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 23 66
    34569671460686817 7996148990232 18031319337168
    (full_gram_row23_query 66) (full_residual_row23_query 66)
    complete_dot_23_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_23_47 :
    (∑ k, IntegerResidualGenerated.K0.cnum 23 k * IntegerResidualGenerated.K0.cnum 47 k) = 197798657592362 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 23 47
    fullFactorRow23 fullFactorRow47 full_factor_row23_query full_factor_row47_query).trans
    (by decide +kernel)

theorem full_entry_23_47 :
    IntegerResidualGenerated.K0.EntryIdentity 23 47 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 23 47
    1428061476628975320 69107395146174 197798657592362
    (full_gram_row23_query 47) (full_residual_row23_query 47)
    complete_dot_23_47 (by decide +kernel)

theorem complete_dot_23_48 :
    (∑ k, IntegerResidualGenerated.K0.cnum 23 k * IntegerResidualGenerated.K0.cnum 48 k) = (-88279389067395) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 23 48
    fullFactorRow23 fullFactorRow48 full_factor_row23_query full_factor_row48_query).trans
    (by decide +kernel)

theorem full_entry_23_48 :
    IntegerResidualGenerated.K0.EntryIdentity 23 48 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 23 48
    (-637357154710120020) (-5064846418665) (-88279389067395)
    (full_gram_row23_query 48) (full_residual_row23_query 48)
    complete_dot_23_48 (by decide +kernel)

theorem complete_dot_23_49 :
    (∑ k, IntegerResidualGenerated.K0.cnum 23 k * IntegerResidualGenerated.K0.cnum 49 k) = (-88279391141471) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 23 49
    fullFactorRow23 fullFactorRow49 full_factor_row23_query full_factor_row49_query).trans
    (by decide +kernel)

theorem full_entry_23_49 :
    IntegerResidualGenerated.K0.EntryIdentity 23 49 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 23 49
    (-637357154710120020) 9909511486083 (-88279391141471)
    (full_gram_row23_query 49) (full_residual_row23_query 49)
    complete_dot_23_49 (by decide +kernel)

theorem complete_dot_23_50 :
    (∑ k, IntegerResidualGenerated.K0.cnum 23 k * IntegerResidualGenerated.K0.cnum 50 k) = (-88279387623050) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 23 50
    fullFactorRow23 fullFactorRow50 full_factor_row23_query full_factor_row50_query).trans
    (by decide +kernel)

theorem full_entry_23_50 :
    IntegerResidualGenerated.K0.EntryIdentity 23 50 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 23 50
    (-637357154710120020) (-15492689452350) (-88279387623050)
    (full_gram_row23_query 50) (full_residual_row23_query 50)
    complete_dot_23_50 (by decide +kernel)

theorem complete_dot_23_51 :
    (∑ k, IntegerResidualGenerated.K0.cnum 23 k * IntegerResidualGenerated.K0.cnum 51 k) = (-88279388259666) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 23 51
    fullFactorRow23 fullFactorRow51 full_factor_row23_query full_factor_row51_query).trans
    (by decide +kernel)

theorem full_entry_23_51 :
    IntegerResidualGenerated.K0.EntryIdentity 23 51 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 23 51
    (-637357154710120020) (-10896466444182) (-88279388259666)
    (full_gram_row23_query 51) (full_residual_row23_query 51)
    complete_dot_23_51 (by decide +kernel)

theorem complete_dot_23_52 :
    (∑ k, IntegerResidualGenerated.K0.cnum 23 k * IntegerResidualGenerated.K0.cnum 52 k) = (-88279391223475) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 23 52
    fullFactorRow23 fullFactorRow52 full_factor_row23_query full_factor_row52_query).trans
    (by decide +kernel)

theorem full_entry_23_52 :
    IntegerResidualGenerated.K0.EntryIdentity 23 52 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 23 52
    (-637357154710120020) 10501561751175 (-88279391223475)
    (full_gram_row23_query 52) (full_residual_row23_query 52)
    complete_dot_23_52 (by decide +kernel)

theorem complete_dot_23_53 :
    (∑ k, IntegerResidualGenerated.K0.cnum 23 k * IntegerResidualGenerated.K0.cnum 53 k) = (-88279389379369) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 23 53
    fullFactorRow23 fullFactorRow53 full_factor_row23_query full_factor_row53_query).trans
    (by decide +kernel)

theorem full_entry_23_53 :
    IntegerResidualGenerated.K0.EntryIdentity 23 53 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 23 53
    (-637357154710120020) (-2812464956763) (-88279389379369)
    (full_gram_row23_query 53) (full_residual_row23_query 53)
    complete_dot_23_53 (by decide +kernel)

theorem complete_dot_23_54 :
    (∑ k, IntegerResidualGenerated.K0.cnum 23 k * IntegerResidualGenerated.K0.cnum 54 k) = (-65128779439309) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 23 54
    fullFactorRow23 fullFactorRow54 full_factor_row23_query full_factor_row54_query).trans
    (by decide +kernel)

theorem full_entry_23_54 :
    IntegerResidualGenerated.K0.EntryIdentity 23 54 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 23 54
    (-470215009082123910) (-5763245653143) (-65128779439309)
    (full_gram_row23_query 54) (full_residual_row23_query 54)
    complete_dot_23_54 (by decide +kernel)

theorem complete_dot_23_55 :
    (∑ k, IntegerResidualGenerated.K0.cnum 23 k * IntegerResidualGenerated.K0.cnum 55 k) = (-112905103443620) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 23 55
    fullFactorRow23 fullFactorRow55 full_factor_row23_query full_factor_row55_query).trans
    (by decide +kernel)

theorem full_entry_23_55 :
    IntegerResidualGenerated.K0.EntryIdentity 23 55 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 23 55
    (-815149241816210840) (-24411756141740) (-112905103443620)
    (full_gram_row23_query 55) (full_residual_row23_query 55)
    complete_dot_23_55 (by decide +kernel)

theorem complete_dot_23_56 :
    (∑ k, IntegerResidualGenerated.K0.cnum 23 k * IntegerResidualGenerated.K0.cnum 56 k) = (-65128777172544) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 23 56
    fullFactorRow23 fullFactorRow56 full_factor_row23_query full_factor_row56_query).trans
    (by decide +kernel)

theorem full_entry_23_56 :
    IntegerResidualGenerated.K0.EntryIdentity 23 56 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 23 56
    (-470215009082123910) (-22128774397488) (-65128777172544)
    (full_gram_row23_query 56) (full_residual_row23_query 56)
    complete_dot_23_56 (by decide +kernel)

theorem complete_dot_23_57 :
    (∑ k, IntegerResidualGenerated.K0.cnum 23 k * IntegerResidualGenerated.K0.cnum 57 k) = 197798657592362 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 23 57
    fullFactorRow23 fullFactorRow57 full_factor_row23_query full_factor_row57_query).trans
    (by decide +kernel)

theorem full_entry_23_57 :
    IntegerResidualGenerated.K0.EntryIdentity 23 57 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 23 57
    1428061476628975320 69107395146174 197798657592362
    (full_gram_row23_query 57) (full_residual_row23_query 57)
    complete_dot_23_57 (by decide +kernel)

theorem complete_dot_23_58 :
    (∑ k, IntegerResidualGenerated.K0.cnum 23 k * IntegerResidualGenerated.K0.cnum 58 k) = (-88279389067395) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 23 58
    fullFactorRow23 fullFactorRow58 full_factor_row23_query full_factor_row58_query).trans
    (by decide +kernel)

theorem full_entry_23_58 :
    IntegerResidualGenerated.K0.EntryIdentity 23 58 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 23 58
    (-637357154710120020) (-5064846418665) (-88279389067395)
    (full_gram_row23_query 58) (full_residual_row23_query 58)
    complete_dot_23_58 (by decide +kernel)

theorem complete_dot_23_59 :
    (∑ k, IntegerResidualGenerated.K0.cnum 23 k * IntegerResidualGenerated.K0.cnum 59 k) = (-88279391141471) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 23 59
    fullFactorRow23 fullFactorRow59 full_factor_row23_query full_factor_row59_query).trans
    (by decide +kernel)

theorem full_entry_23_59 :
    IntegerResidualGenerated.K0.EntryIdentity 23 59 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 23 59
    (-637357154710120020) 9909511486083 (-88279391141471)
    (full_gram_row23_query 59) (full_residual_row23_query 59)
    complete_dot_23_59 (by decide +kernel)

theorem complete_dot_23_60 :
    (∑ k, IntegerResidualGenerated.K0.cnum 23 k * IntegerResidualGenerated.K0.cnum 60 k) = (-88279387623050) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 23 60
    fullFactorRow23 fullFactorRow60 full_factor_row23_query full_factor_row60_query).trans
    (by decide +kernel)

theorem full_entry_23_60 :
    IntegerResidualGenerated.K0.EntryIdentity 23 60 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 23 60
    (-637357154710120020) (-15492689452350) (-88279387623050)
    (full_gram_row23_query 60) (full_residual_row23_query 60)
    complete_dot_23_60 (by decide +kernel)

theorem complete_dot_23_61 :
    (∑ k, IntegerResidualGenerated.K0.cnum 23 k * IntegerResidualGenerated.K0.cnum 61 k) = (-88279388259666) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 23 61
    fullFactorRow23 fullFactorRow61 full_factor_row23_query full_factor_row61_query).trans
    (by decide +kernel)

theorem full_entry_23_61 :
    IntegerResidualGenerated.K0.EntryIdentity 23 61 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 23 61
    (-637357154710120020) (-10896466444182) (-88279388259666)
    (full_gram_row23_query 61) (full_residual_row23_query 61)
    complete_dot_23_61 (by decide +kernel)

theorem complete_dot_23_62 :
    (∑ k, IntegerResidualGenerated.K0.cnum 23 k * IntegerResidualGenerated.K0.cnum 62 k) = (-88279391223475) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 23 62
    fullFactorRow23 fullFactorRow62 full_factor_row23_query full_factor_row62_query).trans
    (by decide +kernel)

theorem full_entry_23_62 :
    IntegerResidualGenerated.K0.EntryIdentity 23 62 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 23 62
    (-637357154710120020) 10501561751175 (-88279391223475)
    (full_gram_row23_query 62) (full_residual_row23_query 62)
    complete_dot_23_62 (by decide +kernel)

theorem complete_dot_23_63 :
    (∑ k, IntegerResidualGenerated.K0.cnum 23 k * IntegerResidualGenerated.K0.cnum 63 k) = (-88279389379369) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 23 63
    fullFactorRow23 fullFactorRow63 full_factor_row23_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_23_63 :
    IntegerResidualGenerated.K0.EntryIdentity 23 63 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 23 63
    (-637357154710120020) (-2812464956763) (-88279389379369)
    (full_gram_row23_query 63) (full_residual_row23_query 63)
    complete_dot_23_63 (by decide +kernel)

theorem complete_dot_23_64 :
    (∑ k, IntegerResidualGenerated.K0.cnum 23 k * IntegerResidualGenerated.K0.cnum 64 k) = (-65128779439309) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 23 64
    fullFactorRow23 fullFactorRow64 full_factor_row23_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_23_64 :
    IntegerResidualGenerated.K0.EntryIdentity 23 64 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 23 64
    (-470215009082123910) (-5763245653143) (-65128779439309)
    (full_gram_row23_query 64) (full_residual_row23_query 64)
    complete_dot_23_64 (by decide +kernel)

theorem complete_dot_23_65 :
    (∑ k, IntegerResidualGenerated.K0.cnum 23 k * IntegerResidualGenerated.K0.cnum 65 k) = (-112905103443620) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 23 65
    fullFactorRow23 fullFactorRow65 full_factor_row23_query full_factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_23_65 :
    IntegerResidualGenerated.K0.EntryIdentity 23 65 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 23 65
    (-815149241816210840) (-24411756141740) (-112905103443620)
    (full_gram_row23_query 65) (full_residual_row23_query 65)
    complete_dot_23_65 (by decide +kernel)

theorem complete_dot_23_66 :
    (∑ k, IntegerResidualGenerated.K0.cnum 23 k * IntegerResidualGenerated.K0.cnum 66 k) = (-65128777172544) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 23 66
    fullFactorRow23 fullFactorRow66 full_factor_row23_query full_factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_23_66 :
    IntegerResidualGenerated.K0.EntryIdentity 23 66 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 23 66
    (-470215009082123910) (-22128774397488) (-65128777172544)
    (full_gram_row23_query 66) (full_residual_row23_query 66)
    complete_dot_23_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
