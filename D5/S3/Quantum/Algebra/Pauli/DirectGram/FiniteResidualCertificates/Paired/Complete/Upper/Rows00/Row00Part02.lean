/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows00/Row00Part02
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows00/Row00Part02.PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.complete_dot_00_48
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Gram.Row00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Residual.Row00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow66
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Pilot
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row66

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_dot_00_48 :
    (∑ k, IntegerResidualGenerated.H0.cnum 0 k * IntegerResidualGenerated.H0.cnum 48 k) = 55038988796750 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 0 48
    fullFactorRow00 fullFactorRow48 full_factor_row00_query full_factor_row48_query).trans
    (by decide +kernel)

theorem full_entry_00_48 :
    IntegerResidualGenerated.H0.EntryIdentity 0 48 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 0 48
    105520791548988660 (-12811129236750) 55038988796750
    (full_gram_row00_query 48) (full_residual_row00_query 48)
    complete_dot_00_48 (by decide +kernel)

theorem complete_dot_00_49 :
    (∑ k, IntegerResidualGenerated.H0.cnum 0 k * IntegerResidualGenerated.H0.cnum 49 k) = 55038988796750 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 0 49
    fullFactorRow00 fullFactorRow49 full_factor_row00_query full_factor_row49_query).trans
    (by decide +kernel)

theorem full_entry_00_49 :
    IntegerResidualGenerated.H0.EntryIdentity 0 49 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 0 49
    105520791548988660 (-12811129236750) 55038988796750
    (full_gram_row00_query 49) (full_residual_row00_query 49)
    complete_dot_00_49 (by decide +kernel)

theorem complete_dot_00_50 :
    (∑ k, IntegerResidualGenerated.H0.cnum 0 k * IntegerResidualGenerated.H0.cnum 50 k) = 55038988796750 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 0 50
    fullFactorRow00 fullFactorRow50 full_factor_row00_query full_factor_row50_query).trans
    (by decide +kernel)

theorem full_entry_00_50 :
    IntegerResidualGenerated.H0.EntryIdentity 0 50 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 0 50
    105520791548988660 (-12811129236750) 55038988796750
    (full_gram_row00_query 50) (full_residual_row00_query 50)
    complete_dot_00_50 (by decide +kernel)

theorem complete_dot_00_51 :
    (∑ k, IntegerResidualGenerated.H0.cnum 0 k * IntegerResidualGenerated.H0.cnum 51 k) = 55038988796750 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 0 51
    fullFactorRow00 fullFactorRow51 full_factor_row00_query full_factor_row51_query).trans
    (by decide +kernel)

theorem full_entry_00_51 :
    IntegerResidualGenerated.H0.EntryIdentity 0 51 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 0 51
    105520791548988660 (-12811129236750) 55038988796750
    (full_gram_row00_query 51) (full_residual_row00_query 51)
    complete_dot_00_51 (by decide +kernel)

theorem complete_dot_00_52 :
    (∑ k, IntegerResidualGenerated.H0.cnum 0 k * IntegerResidualGenerated.H0.cnum 52 k) = 55038988796750 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 0 52
    fullFactorRow00 fullFactorRow52 full_factor_row00_query full_factor_row52_query).trans
    (by decide +kernel)

theorem full_entry_00_52 :
    IntegerResidualGenerated.H0.EntryIdentity 0 52 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 0 52
    105520791548988660 (-12811129236750) 55038988796750
    (full_gram_row00_query 52) (full_residual_row00_query 52)
    complete_dot_00_52 (by decide +kernel)

theorem complete_dot_00_53 :
    (∑ k, IntegerResidualGenerated.H0.cnum 0 k * IntegerResidualGenerated.H0.cnum 53 k) = 55038988796750 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 0 53
    fullFactorRow00 fullFactorRow53 full_factor_row00_query full_factor_row53_query).trans
    (by decide +kernel)

theorem full_entry_00_53 :
    IntegerResidualGenerated.H0.EntryIdentity 0 53 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 0 53
    105520791548988660 (-12811129236750) 55038988796750
    (full_gram_row00_query 53) (full_residual_row00_query 53)
    complete_dot_00_53 (by decide +kernel)

theorem complete_dot_00_54 :
    (∑ k, IntegerResidualGenerated.H0.cnum 0 k * IntegerResidualGenerated.H0.cnum 54 k) = 55038988796750 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 0 54
    fullFactorRow00 fullFactorRow54 full_factor_row00_query full_factor_row54_query).trans
    (by decide +kernel)

theorem full_entry_00_54 :
    IntegerResidualGenerated.H0.EntryIdentity 0 54 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 0 54
    105520791548988660 (-12811129236750) 55038988796750
    (full_gram_row00_query 54) (full_residual_row00_query 54)
    complete_dot_00_54 (by decide +kernel)

theorem complete_dot_00_55 :
    (∑ k, IntegerResidualGenerated.H0.cnum 0 k * IntegerResidualGenerated.H0.cnum 55 k) = 55038988796750 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 0 55
    fullFactorRow00 fullFactorRow55 full_factor_row00_query full_factor_row55_query).trans
    (by decide +kernel)

theorem full_entry_00_55 :
    IntegerResidualGenerated.H0.EntryIdentity 0 55 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 0 55
    105520791548988660 (-12811129236750) 55038988796750
    (full_gram_row00_query 55) (full_residual_row00_query 55)
    complete_dot_00_55 (by decide +kernel)

theorem complete_dot_00_56 :
    (∑ k, IntegerResidualGenerated.H0.cnum 0 k * IntegerResidualGenerated.H0.cnum 56 k) = 55038988796750 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 0 56
    fullFactorRow00 fullFactorRow56 full_factor_row00_query full_factor_row56_query).trans
    (by decide +kernel)

theorem full_entry_00_56 :
    IntegerResidualGenerated.H0.EntryIdentity 0 56 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 0 56
    105520791548988660 (-12811129236750) 55038988796750
    (full_gram_row00_query 56) (full_residual_row00_query 56)
    complete_dot_00_56 (by decide +kernel)

theorem complete_dot_00_57 :
    (∑ k, IntegerResidualGenerated.H0.cnum 0 k * IntegerResidualGenerated.H0.cnum 57 k) = (-185965006656775) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 0 57
    fullFactorRow00 fullFactorRow57 full_factor_row00_query full_factor_row57_query).trans
    (by decide +kernel)

theorem full_entry_00_57 :
    IntegerResidualGenerated.H0.EntryIdentity 0 57 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 0 57
    (-356532288383410920) 8343964766775 (-185965006656775)
    (full_gram_row00_query 57) (full_residual_row00_query 57)
    complete_dot_00_57 (by decide +kernel)

theorem complete_dot_00_58 :
    (∑ k, IntegerResidualGenerated.H0.cnum 0 k * IntegerResidualGenerated.H0.cnum 58 k) = 55038988796750 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 0 58
    fullFactorRow00 fullFactorRow58 full_factor_row00_query full_factor_row58_query).trans
    (by decide +kernel)

theorem full_entry_00_58 :
    IntegerResidualGenerated.H0.EntryIdentity 0 58 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 0 58
    105520791548988660 (-12811129236750) 55038988796750
    (full_gram_row00_query 58) (full_residual_row00_query 58)
    complete_dot_00_58 (by decide +kernel)

theorem complete_dot_00_59 :
    (∑ k, IntegerResidualGenerated.H0.cnum 0 k * IntegerResidualGenerated.H0.cnum 59 k) = 55038988796750 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 0 59
    fullFactorRow00 fullFactorRow59 full_factor_row00_query full_factor_row59_query).trans
    (by decide +kernel)

theorem full_entry_00_59 :
    IntegerResidualGenerated.H0.EntryIdentity 0 59 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 0 59
    105520791548988660 (-12811129236750) 55038988796750
    (full_gram_row00_query 59) (full_residual_row00_query 59)
    complete_dot_00_59 (by decide +kernel)

theorem complete_dot_00_60 :
    (∑ k, IntegerResidualGenerated.H0.cnum 0 k * IntegerResidualGenerated.H0.cnum 60 k) = 55038988796750 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 0 60
    fullFactorRow00 fullFactorRow60 full_factor_row00_query full_factor_row60_query).trans
    (by decide +kernel)

theorem full_entry_00_60 :
    IntegerResidualGenerated.H0.EntryIdentity 0 60 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 0 60
    105520791548988660 (-12811129236750) 55038988796750
    (full_gram_row00_query 60) (full_residual_row00_query 60)
    complete_dot_00_60 (by decide +kernel)

theorem complete_dot_00_61 :
    (∑ k, IntegerResidualGenerated.H0.cnum 0 k * IntegerResidualGenerated.H0.cnum 61 k) = 55038988796750 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 0 61
    fullFactorRow00 fullFactorRow61 full_factor_row00_query full_factor_row61_query).trans
    (by decide +kernel)

theorem full_entry_00_61 :
    IntegerResidualGenerated.H0.EntryIdentity 0 61 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 0 61
    105520791548988660 (-12811129236750) 55038988796750
    (full_gram_row00_query 61) (full_residual_row00_query 61)
    complete_dot_00_61 (by decide +kernel)

theorem complete_dot_00_62 :
    (∑ k, IntegerResidualGenerated.H0.cnum 0 k * IntegerResidualGenerated.H0.cnum 62 k) = 55038988796750 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 0 62
    fullFactorRow00 fullFactorRow62 full_factor_row00_query full_factor_row62_query).trans
    (by decide +kernel)

theorem full_entry_00_62 :
    IntegerResidualGenerated.H0.EntryIdentity 0 62 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 0 62
    105520791548988660 (-12811129236750) 55038988796750
    (full_gram_row00_query 62) (full_residual_row00_query 62)
    complete_dot_00_62 (by decide +kernel)

theorem complete_dot_00_63 :
    (∑ k, IntegerResidualGenerated.H0.cnum 0 k * IntegerResidualGenerated.H0.cnum 63 k) = 55038988796750 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 0 63
    fullFactorRow00 fullFactorRow63 full_factor_row00_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_00_63 :
    IntegerResidualGenerated.H0.EntryIdentity 0 63 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 0 63
    105520791548988660 (-12811129236750) 55038988796750
    (full_gram_row00_query 63) (full_residual_row00_query 63)
    complete_dot_00_63 (by decide +kernel)

theorem complete_dot_00_64 :
    (∑ k, IntegerResidualGenerated.H0.cnum 0 k * IntegerResidualGenerated.H0.cnum 64 k) = 55038988796750 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 0 64
    fullFactorRow00 fullFactorRow64 full_factor_row00_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_00_64 :
    IntegerResidualGenerated.H0.EntryIdentity 0 64 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 0 64
    105520791548988660 (-12811129236750) 55038988796750
    (full_gram_row00_query 64) (full_residual_row00_query 64)
    complete_dot_00_64 (by decide +kernel)

theorem complete_dot_00_65 :
    (∑ k, IntegerResidualGenerated.H0.cnum 0 k * IntegerResidualGenerated.H0.cnum 65 k) = 55038988796750 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 0 65
    fullFactorRow00 factorRow65 full_factor_row00_query factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_00_65 :
    IntegerResidualGenerated.H0.EntryIdentity 0 65 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 0 65
    105520791548988660 (-12811129236750) 55038988796750
    (full_gram_row00_query 65) (full_residual_row00_query 65)
    complete_dot_00_65 (by decide +kernel)

theorem complete_dot_00_66 :
    (∑ k, IntegerResidualGenerated.H0.cnum 0 k * IntegerResidualGenerated.H0.cnum 66 k) = 55038988796750 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 0 66
    fullFactorRow00 factorRow66 full_factor_row00_query factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_00_66 :
    IntegerResidualGenerated.H0.EntryIdentity 0 66 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 0 66
    105520791548988660 (-12811129236750) 55038988796750
    (full_gram_row00_query 66) (full_residual_row00_query 66)
    complete_dot_00_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_00_48 :
    (∑ k, IntegerResidualGenerated.K0.cnum 0 k * IntegerResidualGenerated.K0.cnum 48 k) = 106742127069968 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 0 48
    fullFactorRow00 fullFactorRow48 full_factor_row00_query full_factor_row48_query).trans
    (by decide +kernel)

theorem full_entry_00_48 :
    IntegerResidualGenerated.K0.EntryIdentity 0 48 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 0 48
    770653921371295500 (-5611028577264) 106742127069968
    (full_gram_row00_query 48) (full_residual_row00_query 48)
    complete_dot_00_48 (by decide +kernel)

theorem complete_dot_00_49 :
    (∑ k, IntegerResidualGenerated.K0.cnum 0 k * IntegerResidualGenerated.K0.cnum 49 k) = 106742127069968 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 0 49
    fullFactorRow00 fullFactorRow49 full_factor_row00_query full_factor_row49_query).trans
    (by decide +kernel)

theorem full_entry_00_49 :
    IntegerResidualGenerated.K0.EntryIdentity 0 49 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 0 49
    770653921371295500 (-5611028577264) 106742127069968
    (full_gram_row00_query 49) (full_residual_row00_query 49)
    complete_dot_00_49 (by decide +kernel)

theorem complete_dot_00_50 :
    (∑ k, IntegerResidualGenerated.K0.cnum 0 k * IntegerResidualGenerated.K0.cnum 50 k) = 106742127069968 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 0 50
    fullFactorRow00 fullFactorRow50 full_factor_row00_query full_factor_row50_query).trans
    (by decide +kernel)

theorem full_entry_00_50 :
    IntegerResidualGenerated.K0.EntryIdentity 0 50 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 0 50
    770653921371295500 (-5611028577264) 106742127069968
    (full_gram_row00_query 50) (full_residual_row00_query 50)
    complete_dot_00_50 (by decide +kernel)

theorem complete_dot_00_51 :
    (∑ k, IntegerResidualGenerated.K0.cnum 0 k * IntegerResidualGenerated.K0.cnum 51 k) = 106742127069968 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 0 51
    fullFactorRow00 fullFactorRow51 full_factor_row00_query full_factor_row51_query).trans
    (by decide +kernel)

theorem full_entry_00_51 :
    IntegerResidualGenerated.K0.EntryIdentity 0 51 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 0 51
    770653921371295500 (-5611028577264) 106742127069968
    (full_gram_row00_query 51) (full_residual_row00_query 51)
    complete_dot_00_51 (by decide +kernel)

theorem complete_dot_00_52 :
    (∑ k, IntegerResidualGenerated.K0.cnum 0 k * IntegerResidualGenerated.K0.cnum 52 k) = 106742127069968 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 0 52
    fullFactorRow00 fullFactorRow52 full_factor_row00_query full_factor_row52_query).trans
    (by decide +kernel)

theorem full_entry_00_52 :
    IntegerResidualGenerated.K0.EntryIdentity 0 52 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 0 52
    770653921371295500 (-5611028577264) 106742127069968
    (full_gram_row00_query 52) (full_residual_row00_query 52)
    complete_dot_00_52 (by decide +kernel)

theorem complete_dot_00_53 :
    (∑ k, IntegerResidualGenerated.K0.cnum 0 k * IntegerResidualGenerated.K0.cnum 53 k) = 106742127069968 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 0 53
    fullFactorRow00 fullFactorRow53 full_factor_row00_query full_factor_row53_query).trans
    (by decide +kernel)

theorem full_entry_00_53 :
    IntegerResidualGenerated.K0.EntryIdentity 0 53 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 0 53
    770653921371295500 (-5611028577264) 106742127069968
    (full_gram_row00_query 53) (full_residual_row00_query 53)
    complete_dot_00_53 (by decide +kernel)

theorem complete_dot_00_54 :
    (∑ k, IntegerResidualGenerated.K0.cnum 0 k * IntegerResidualGenerated.K0.cnum 54 k) = 106742127069968 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 0 54
    fullFactorRow00 fullFactorRow54 full_factor_row00_query full_factor_row54_query).trans
    (by decide +kernel)

theorem full_entry_00_54 :
    IntegerResidualGenerated.K0.EntryIdentity 0 54 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 0 54
    770653921371295500 (-5611028577264) 106742127069968
    (full_gram_row00_query 54) (full_residual_row00_query 54)
    complete_dot_00_54 (by decide +kernel)

theorem complete_dot_00_55 :
    (∑ k, IntegerResidualGenerated.K0.cnum 0 k * IntegerResidualGenerated.K0.cnum 55 k) = 106742127069968 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 0 55
    fullFactorRow00 fullFactorRow55 full_factor_row00_query full_factor_row55_query).trans
    (by decide +kernel)

theorem full_entry_00_55 :
    IntegerResidualGenerated.K0.EntryIdentity 0 55 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 0 55
    770653921371295500 (-5611028577264) 106742127069968
    (full_gram_row00_query 55) (full_residual_row00_query 55)
    complete_dot_00_55 (by decide +kernel)

theorem complete_dot_00_56 :
    (∑ k, IntegerResidualGenerated.K0.cnum 0 k * IntegerResidualGenerated.K0.cnum 56 k) = 106742127069968 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 0 56
    fullFactorRow00 fullFactorRow56 full_factor_row00_query full_factor_row56_query).trans
    (by decide +kernel)

theorem full_entry_00_56 :
    IntegerResidualGenerated.K0.EntryIdentity 0 56 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 0 56
    770653921371295500 (-5611028577264) 106742127069968
    (full_gram_row00_query 56) (full_residual_row00_query 56)
    complete_dot_00_56 (by decide +kernel)

theorem complete_dot_00_57 :
    (∑ k, IntegerResidualGenerated.K0.cnum 0 k * IntegerResidualGenerated.K0.cnum 57 k) = (-253445991063252) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 0 57
    fullFactorRow00 fullFactorRow57 full_factor_row00_query full_factor_row57_query).trans
    (by decide +kernel)

theorem full_entry_00_57 :
    IntegerResidualGenerated.K0.EntryIdentity 0 57 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 0 57
    (-1829822547589322220) (-24352614138204) (-253445991063252)
    (full_gram_row00_query 57) (full_residual_row00_query 57)
    complete_dot_00_57 (by decide +kernel)

theorem complete_dot_00_58 :
    (∑ k, IntegerResidualGenerated.K0.cnum 0 k * IntegerResidualGenerated.K0.cnum 58 k) = 106742127069968 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 0 58
    fullFactorRow00 fullFactorRow58 full_factor_row00_query full_factor_row58_query).trans
    (by decide +kernel)

theorem full_entry_00_58 :
    IntegerResidualGenerated.K0.EntryIdentity 0 58 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 0 58
    770653921371295500 (-5611028577264) 106742127069968
    (full_gram_row00_query 58) (full_residual_row00_query 58)
    complete_dot_00_58 (by decide +kernel)

theorem complete_dot_00_59 :
    (∑ k, IntegerResidualGenerated.K0.cnum 0 k * IntegerResidualGenerated.K0.cnum 59 k) = 106742127069968 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 0 59
    fullFactorRow00 fullFactorRow59 full_factor_row00_query full_factor_row59_query).trans
    (by decide +kernel)

theorem full_entry_00_59 :
    IntegerResidualGenerated.K0.EntryIdentity 0 59 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 0 59
    770653921371295500 (-5611028577264) 106742127069968
    (full_gram_row00_query 59) (full_residual_row00_query 59)
    complete_dot_00_59 (by decide +kernel)

theorem complete_dot_00_60 :
    (∑ k, IntegerResidualGenerated.K0.cnum 0 k * IntegerResidualGenerated.K0.cnum 60 k) = 106742127069968 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 0 60
    fullFactorRow00 fullFactorRow60 full_factor_row00_query full_factor_row60_query).trans
    (by decide +kernel)

theorem full_entry_00_60 :
    IntegerResidualGenerated.K0.EntryIdentity 0 60 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 0 60
    770653921371295500 (-5611028577264) 106742127069968
    (full_gram_row00_query 60) (full_residual_row00_query 60)
    complete_dot_00_60 (by decide +kernel)

theorem complete_dot_00_61 :
    (∑ k, IntegerResidualGenerated.K0.cnum 0 k * IntegerResidualGenerated.K0.cnum 61 k) = 106742127069968 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 0 61
    fullFactorRow00 fullFactorRow61 full_factor_row00_query full_factor_row61_query).trans
    (by decide +kernel)

theorem full_entry_00_61 :
    IntegerResidualGenerated.K0.EntryIdentity 0 61 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 0 61
    770653921371295500 (-5611028577264) 106742127069968
    (full_gram_row00_query 61) (full_residual_row00_query 61)
    complete_dot_00_61 (by decide +kernel)

theorem complete_dot_00_62 :
    (∑ k, IntegerResidualGenerated.K0.cnum 0 k * IntegerResidualGenerated.K0.cnum 62 k) = 106742127069968 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 0 62
    fullFactorRow00 fullFactorRow62 full_factor_row00_query full_factor_row62_query).trans
    (by decide +kernel)

theorem full_entry_00_62 :
    IntegerResidualGenerated.K0.EntryIdentity 0 62 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 0 62
    770653921371295500 (-5611028577264) 106742127069968
    (full_gram_row00_query 62) (full_residual_row00_query 62)
    complete_dot_00_62 (by decide +kernel)

theorem complete_dot_00_63 :
    (∑ k, IntegerResidualGenerated.K0.cnum 0 k * IntegerResidualGenerated.K0.cnum 63 k) = 106742127069968 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 0 63
    fullFactorRow00 fullFactorRow63 full_factor_row00_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_00_63 :
    IntegerResidualGenerated.K0.EntryIdentity 0 63 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 0 63
    770653921371295500 (-5611028577264) 106742127069968
    (full_gram_row00_query 63) (full_residual_row00_query 63)
    complete_dot_00_63 (by decide +kernel)

theorem complete_dot_00_64 :
    (∑ k, IntegerResidualGenerated.K0.cnum 0 k * IntegerResidualGenerated.K0.cnum 64 k) = 106742127069968 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 0 64
    fullFactorRow00 fullFactorRow64 full_factor_row00_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_00_64 :
    IntegerResidualGenerated.K0.EntryIdentity 0 64 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 0 64
    770653921371295500 (-5611028577264) 106742127069968
    (full_gram_row00_query 64) (full_residual_row00_query 64)
    complete_dot_00_64 (by decide +kernel)

theorem complete_dot_00_65 :
    (∑ k, IntegerResidualGenerated.K0.cnum 0 k * IntegerResidualGenerated.K0.cnum 65 k) = 106742127069968 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 0 65
    fullFactorRow00 fullFactorRow65 full_factor_row00_query full_factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_00_65 :
    IntegerResidualGenerated.K0.EntryIdentity 0 65 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 0 65
    770653921371295500 (-5611028577264) 106742127069968
    (full_gram_row00_query 65) (full_residual_row00_query 65)
    complete_dot_00_65 (by decide +kernel)

theorem complete_dot_00_66 :
    (∑ k, IntegerResidualGenerated.K0.cnum 0 k * IntegerResidualGenerated.K0.cnum 66 k) = 106742127069968 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 0 66
    fullFactorRow00 fullFactorRow66 full_factor_row00_query full_factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_00_66 :
    IntegerResidualGenerated.K0.EntryIdentity 0 66 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 0 66
    770653921371295500 (-5611028577264) 106742127069968
    (full_gram_row00_query 66) (full_residual_row00_query 66)
    complete_dot_00_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
