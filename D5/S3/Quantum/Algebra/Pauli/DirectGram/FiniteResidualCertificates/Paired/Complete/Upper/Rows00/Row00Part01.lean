/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows00/Row00Part01
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows00/Row00Part01.PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.complete_dot_00_24
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row24
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row25
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row26
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row27
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row28
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row29
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row30
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row31
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row32
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row33
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row34
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row35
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Gram.Row00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Residual.Row00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Pilot

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_dot_00_24 :
    (∑ k, IntegerResidualGenerated.H0.cnum 0 k * IntegerResidualGenerated.H0.cnum 24 k) = 55038988796750 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 0 24
    fullFactorRow00 fullFactorRow24 full_factor_row00_query full_factor_row24_query).trans
    (by decide +kernel)

theorem full_entry_00_24 :
    IntegerResidualGenerated.H0.EntryIdentity 0 24 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 0 24
    105520791548988660 (-12811129236750) 55038988796750
    (full_gram_row00_query 24) (full_residual_row00_query 24)
    complete_dot_00_24 (by decide +kernel)

theorem complete_dot_00_25 :
    (∑ k, IntegerResidualGenerated.H0.cnum 0 k * IntegerResidualGenerated.H0.cnum 25 k) = 55038988796750 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 0 25
    fullFactorRow00 fullFactorRow25 full_factor_row00_query full_factor_row25_query).trans
    (by decide +kernel)

theorem full_entry_00_25 :
    IntegerResidualGenerated.H0.EntryIdentity 0 25 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 0 25
    105520791548988660 (-12811129236750) 55038988796750
    (full_gram_row00_query 25) (full_residual_row00_query 25)
    complete_dot_00_25 (by decide +kernel)

theorem complete_dot_00_26 :
    (∑ k, IntegerResidualGenerated.H0.cnum 0 k * IntegerResidualGenerated.H0.cnum 26 k) = 55038988796750 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 0 26
    fullFactorRow00 fullFactorRow26 full_factor_row00_query full_factor_row26_query).trans
    (by decide +kernel)

theorem full_entry_00_26 :
    IntegerResidualGenerated.H0.EntryIdentity 0 26 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 0 26
    105520791548988660 (-12811129236750) 55038988796750
    (full_gram_row00_query 26) (full_residual_row00_query 26)
    complete_dot_00_26 (by decide +kernel)

theorem complete_dot_00_27 :
    (∑ k, IntegerResidualGenerated.H0.cnum 0 k * IntegerResidualGenerated.H0.cnum 27 k) = 55038988796750 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 0 27
    fullFactorRow00 fullFactorRow27 full_factor_row00_query full_factor_row27_query).trans
    (by decide +kernel)

theorem full_entry_00_27 :
    IntegerResidualGenerated.H0.EntryIdentity 0 27 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 0 27
    105520791548988660 (-12811129236750) 55038988796750
    (full_gram_row00_query 27) (full_residual_row00_query 27)
    complete_dot_00_27 (by decide +kernel)

theorem complete_dot_00_28 :
    (∑ k, IntegerResidualGenerated.H0.cnum 0 k * IntegerResidualGenerated.H0.cnum 28 k) = 55038988796750 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 0 28
    fullFactorRow00 fullFactorRow28 full_factor_row00_query full_factor_row28_query).trans
    (by decide +kernel)

theorem full_entry_00_28 :
    IntegerResidualGenerated.H0.EntryIdentity 0 28 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 0 28
    105520791548988660 (-12811129236750) 55038988796750
    (full_gram_row00_query 28) (full_residual_row00_query 28)
    complete_dot_00_28 (by decide +kernel)

theorem complete_dot_00_29 :
    (∑ k, IntegerResidualGenerated.H0.cnum 0 k * IntegerResidualGenerated.H0.cnum 29 k) = 55038988796750 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 0 29
    fullFactorRow00 fullFactorRow29 full_factor_row00_query full_factor_row29_query).trans
    (by decide +kernel)

theorem full_entry_00_29 :
    IntegerResidualGenerated.H0.EntryIdentity 0 29 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 0 29
    105520791548988660 (-12811129236750) 55038988796750
    (full_gram_row00_query 29) (full_residual_row00_query 29)
    complete_dot_00_29 (by decide +kernel)

theorem complete_dot_00_30 :
    (∑ k, IntegerResidualGenerated.H0.cnum 0 k * IntegerResidualGenerated.H0.cnum 30 k) = (-185965006656775) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 0 30
    fullFactorRow00 fullFactorRow30 full_factor_row00_query full_factor_row30_query).trans
    (by decide +kernel)

theorem full_entry_00_30 :
    IntegerResidualGenerated.H0.EntryIdentity 0 30 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 0 30
    (-356532288383410920) 8343964766775 (-185965006656775)
    (full_gram_row00_query 30) (full_residual_row00_query 30)
    complete_dot_00_30 (by decide +kernel)

theorem complete_dot_00_31 :
    (∑ k, IntegerResidualGenerated.H0.cnum 0 k * IntegerResidualGenerated.H0.cnum 31 k) = 55038988796750 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 0 31
    fullFactorRow00 fullFactorRow31 full_factor_row00_query full_factor_row31_query).trans
    (by decide +kernel)

theorem full_entry_00_31 :
    IntegerResidualGenerated.H0.EntryIdentity 0 31 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 0 31
    105520791548988660 (-12811129236750) 55038988796750
    (full_gram_row00_query 31) (full_residual_row00_query 31)
    complete_dot_00_31 (by decide +kernel)

theorem complete_dot_00_32 :
    (∑ k, IntegerResidualGenerated.H0.cnum 0 k * IntegerResidualGenerated.H0.cnum 32 k) = 55038988796750 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 0 32
    fullFactorRow00 fullFactorRow32 full_factor_row00_query full_factor_row32_query).trans
    (by decide +kernel)

theorem full_entry_00_32 :
    IntegerResidualGenerated.H0.EntryIdentity 0 32 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 0 32
    105520791548988660 (-12811129236750) 55038988796750
    (full_gram_row00_query 32) (full_residual_row00_query 32)
    complete_dot_00_32 (by decide +kernel)

theorem complete_dot_00_33 :
    (∑ k, IntegerResidualGenerated.H0.cnum 0 k * IntegerResidualGenerated.H0.cnum 33 k) = 55038988796750 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 0 33
    fullFactorRow00 fullFactorRow33 full_factor_row00_query full_factor_row33_query).trans
    (by decide +kernel)

theorem full_entry_00_33 :
    IntegerResidualGenerated.H0.EntryIdentity 0 33 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 0 33
    105520791548988660 (-12811129236750) 55038988796750
    (full_gram_row00_query 33) (full_residual_row00_query 33)
    complete_dot_00_33 (by decide +kernel)

theorem complete_dot_00_34 :
    (∑ k, IntegerResidualGenerated.H0.cnum 0 k * IntegerResidualGenerated.H0.cnum 34 k) = 55038988796750 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 0 34
    fullFactorRow00 fullFactorRow34 full_factor_row00_query full_factor_row34_query).trans
    (by decide +kernel)

theorem full_entry_00_34 :
    IntegerResidualGenerated.H0.EntryIdentity 0 34 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 0 34
    105520791548988660 (-12811129236750) 55038988796750
    (full_gram_row00_query 34) (full_residual_row00_query 34)
    complete_dot_00_34 (by decide +kernel)

theorem complete_dot_00_35 :
    (∑ k, IntegerResidualGenerated.H0.cnum 0 k * IntegerResidualGenerated.H0.cnum 35 k) = 55038988796750 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 0 35
    fullFactorRow00 fullFactorRow35 full_factor_row00_query full_factor_row35_query).trans
    (by decide +kernel)

theorem full_entry_00_35 :
    IntegerResidualGenerated.H0.EntryIdentity 0 35 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 0 35
    105520791548988660 (-12811129236750) 55038988796750
    (full_gram_row00_query 35) (full_residual_row00_query 35)
    complete_dot_00_35 (by decide +kernel)

theorem complete_dot_00_36 :
    (∑ k, IntegerResidualGenerated.H0.cnum 0 k * IntegerResidualGenerated.H0.cnum 36 k) = 55038988796750 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 0 36
    fullFactorRow00 fullFactorRow36 full_factor_row00_query full_factor_row36_query).trans
    (by decide +kernel)

theorem full_entry_00_36 :
    IntegerResidualGenerated.H0.EntryIdentity 0 36 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 0 36
    105520791548988660 (-12811129236750) 55038988796750
    (full_gram_row00_query 36) (full_residual_row00_query 36)
    complete_dot_00_36 (by decide +kernel)

theorem complete_dot_00_37 :
    (∑ k, IntegerResidualGenerated.H0.cnum 0 k * IntegerResidualGenerated.H0.cnum 37 k) = (-185965006656775) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 0 37
    fullFactorRow00 fullFactorRow37 full_factor_row00_query full_factor_row37_query).trans
    (by decide +kernel)

theorem full_entry_00_37 :
    IntegerResidualGenerated.H0.EntryIdentity 0 37 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 0 37
    (-356532288383410920) 8343964766775 (-185965006656775)
    (full_gram_row00_query 37) (full_residual_row00_query 37)
    complete_dot_00_37 (by decide +kernel)

theorem complete_dot_00_38 :
    (∑ k, IntegerResidualGenerated.H0.cnum 0 k * IntegerResidualGenerated.H0.cnum 38 k) = 55038988796750 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 0 38
    fullFactorRow00 fullFactorRow38 full_factor_row00_query full_factor_row38_query).trans
    (by decide +kernel)

theorem full_entry_00_38 :
    IntegerResidualGenerated.H0.EntryIdentity 0 38 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 0 38
    105520791548988660 (-12811129236750) 55038988796750
    (full_gram_row00_query 38) (full_residual_row00_query 38)
    complete_dot_00_38 (by decide +kernel)

theorem complete_dot_00_39 :
    (∑ k, IntegerResidualGenerated.H0.cnum 0 k * IntegerResidualGenerated.H0.cnum 39 k) = 55038988796750 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 0 39
    fullFactorRow00 fullFactorRow39 full_factor_row00_query full_factor_row39_query).trans
    (by decide +kernel)

theorem full_entry_00_39 :
    IntegerResidualGenerated.H0.EntryIdentity 0 39 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 0 39
    105520791548988660 (-12811129236750) 55038988796750
    (full_gram_row00_query 39) (full_residual_row00_query 39)
    complete_dot_00_39 (by decide +kernel)

theorem complete_dot_00_40 :
    (∑ k, IntegerResidualGenerated.H0.cnum 0 k * IntegerResidualGenerated.H0.cnum 40 k) = 55038988796750 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 0 40
    fullFactorRow00 fullFactorRow40 full_factor_row00_query full_factor_row40_query).trans
    (by decide +kernel)

theorem full_entry_00_40 :
    IntegerResidualGenerated.H0.EntryIdentity 0 40 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 0 40
    105520791548988660 (-12811129236750) 55038988796750
    (full_gram_row00_query 40) (full_residual_row00_query 40)
    complete_dot_00_40 (by decide +kernel)

theorem complete_dot_00_41 :
    (∑ k, IntegerResidualGenerated.H0.cnum 0 k * IntegerResidualGenerated.H0.cnum 41 k) = 55038988796750 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 0 41
    fullFactorRow00 fullFactorRow41 full_factor_row00_query full_factor_row41_query).trans
    (by decide +kernel)

theorem full_entry_00_41 :
    IntegerResidualGenerated.H0.EntryIdentity 0 41 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 0 41
    105520791548988660 (-12811129236750) 55038988796750
    (full_gram_row00_query 41) (full_residual_row00_query 41)
    complete_dot_00_41 (by decide +kernel)

theorem complete_dot_00_42 :
    (∑ k, IntegerResidualGenerated.H0.cnum 0 k * IntegerResidualGenerated.H0.cnum 42 k) = 55038988796750 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 0 42
    fullFactorRow00 fullFactorRow42 full_factor_row00_query full_factor_row42_query).trans
    (by decide +kernel)

theorem full_entry_00_42 :
    IntegerResidualGenerated.H0.EntryIdentity 0 42 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 0 42
    105520791548988660 (-12811129236750) 55038988796750
    (full_gram_row00_query 42) (full_residual_row00_query 42)
    complete_dot_00_42 (by decide +kernel)

theorem complete_dot_00_43 :
    (∑ k, IntegerResidualGenerated.H0.cnum 0 k * IntegerResidualGenerated.H0.cnum 43 k) = 55038988796750 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 0 43
    fullFactorRow00 fullFactorRow43 full_factor_row00_query full_factor_row43_query).trans
    (by decide +kernel)

theorem full_entry_00_43 :
    IntegerResidualGenerated.H0.EntryIdentity 0 43 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 0 43
    105520791548988660 (-12811129236750) 55038988796750
    (full_gram_row00_query 43) (full_residual_row00_query 43)
    complete_dot_00_43 (by decide +kernel)

theorem complete_dot_00_44 :
    (∑ k, IntegerResidualGenerated.H0.cnum 0 k * IntegerResidualGenerated.H0.cnum 44 k) = 55038988796750 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 0 44
    fullFactorRow00 fullFactorRow44 full_factor_row00_query full_factor_row44_query).trans
    (by decide +kernel)

theorem full_entry_00_44 :
    IntegerResidualGenerated.H0.EntryIdentity 0 44 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 0 44
    105520791548988660 (-12811129236750) 55038988796750
    (full_gram_row00_query 44) (full_residual_row00_query 44)
    complete_dot_00_44 (by decide +kernel)

theorem complete_dot_00_45 :
    (∑ k, IntegerResidualGenerated.H0.cnum 0 k * IntegerResidualGenerated.H0.cnum 45 k) = 55038988796750 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 0 45
    fullFactorRow00 fullFactorRow45 full_factor_row00_query full_factor_row45_query).trans
    (by decide +kernel)

theorem full_entry_00_45 :
    IntegerResidualGenerated.H0.EntryIdentity 0 45 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 0 45
    105520791548988660 (-12811129236750) 55038988796750
    (full_gram_row00_query 45) (full_residual_row00_query 45)
    complete_dot_00_45 (by decide +kernel)

theorem complete_dot_00_46 :
    (∑ k, IntegerResidualGenerated.H0.cnum 0 k * IntegerResidualGenerated.H0.cnum 46 k) = 55038988796750 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 0 46
    fullFactorRow00 fullFactorRow46 full_factor_row00_query full_factor_row46_query).trans
    (by decide +kernel)

theorem full_entry_00_46 :
    IntegerResidualGenerated.H0.EntryIdentity 0 46 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 0 46
    105520791548988660 (-12811129236750) 55038988796750
    (full_gram_row00_query 46) (full_residual_row00_query 46)
    complete_dot_00_46 (by decide +kernel)

theorem complete_dot_00_47 :
    (∑ k, IntegerResidualGenerated.H0.cnum 0 k * IntegerResidualGenerated.H0.cnum 47 k) = (-185965006656775) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 0 47
    fullFactorRow00 fullFactorRow47 full_factor_row00_query full_factor_row47_query).trans
    (by decide +kernel)

theorem full_entry_00_47 :
    IntegerResidualGenerated.H0.EntryIdentity 0 47 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 0 47
    (-356532288383410920) 8343964766775 (-185965006656775)
    (full_gram_row00_query 47) (full_residual_row00_query 47)
    complete_dot_00_47 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_00_24 :
    (∑ k, IntegerResidualGenerated.K0.cnum 0 k * IntegerResidualGenerated.K0.cnum 24 k) = 106742127069968 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 0 24
    fullFactorRow00 fullFactorRow24 full_factor_row00_query full_factor_row24_query).trans
    (by decide +kernel)

theorem full_entry_00_24 :
    IntegerResidualGenerated.K0.EntryIdentity 0 24 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 0 24
    770653921371295500 (-5611028577264) 106742127069968
    (full_gram_row00_query 24) (full_residual_row00_query 24)
    complete_dot_00_24 (by decide +kernel)

theorem complete_dot_00_25 :
    (∑ k, IntegerResidualGenerated.K0.cnum 0 k * IntegerResidualGenerated.K0.cnum 25 k) = 106742127069968 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 0 25
    fullFactorRow00 fullFactorRow25 full_factor_row00_query full_factor_row25_query).trans
    (by decide +kernel)

theorem full_entry_00_25 :
    IntegerResidualGenerated.K0.EntryIdentity 0 25 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 0 25
    770653921371295500 (-5611028577264) 106742127069968
    (full_gram_row00_query 25) (full_residual_row00_query 25)
    complete_dot_00_25 (by decide +kernel)

theorem complete_dot_00_26 :
    (∑ k, IntegerResidualGenerated.K0.cnum 0 k * IntegerResidualGenerated.K0.cnum 26 k) = 106742127069968 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 0 26
    fullFactorRow00 fullFactorRow26 full_factor_row00_query full_factor_row26_query).trans
    (by decide +kernel)

theorem full_entry_00_26 :
    IntegerResidualGenerated.K0.EntryIdentity 0 26 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 0 26
    770653921371295500 (-5611028577264) 106742127069968
    (full_gram_row00_query 26) (full_residual_row00_query 26)
    complete_dot_00_26 (by decide +kernel)

theorem complete_dot_00_27 :
    (∑ k, IntegerResidualGenerated.K0.cnum 0 k * IntegerResidualGenerated.K0.cnum 27 k) = 106742127069968 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 0 27
    fullFactorRow00 fullFactorRow27 full_factor_row00_query full_factor_row27_query).trans
    (by decide +kernel)

theorem full_entry_00_27 :
    IntegerResidualGenerated.K0.EntryIdentity 0 27 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 0 27
    770653921371295500 (-5611028577264) 106742127069968
    (full_gram_row00_query 27) (full_residual_row00_query 27)
    complete_dot_00_27 (by decide +kernel)

theorem complete_dot_00_28 :
    (∑ k, IntegerResidualGenerated.K0.cnum 0 k * IntegerResidualGenerated.K0.cnum 28 k) = 106742127069968 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 0 28
    fullFactorRow00 fullFactorRow28 full_factor_row00_query full_factor_row28_query).trans
    (by decide +kernel)

theorem full_entry_00_28 :
    IntegerResidualGenerated.K0.EntryIdentity 0 28 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 0 28
    770653921371295500 (-5611028577264) 106742127069968
    (full_gram_row00_query 28) (full_residual_row00_query 28)
    complete_dot_00_28 (by decide +kernel)

theorem complete_dot_00_29 :
    (∑ k, IntegerResidualGenerated.K0.cnum 0 k * IntegerResidualGenerated.K0.cnum 29 k) = 106742127069968 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 0 29
    fullFactorRow00 fullFactorRow29 full_factor_row00_query full_factor_row29_query).trans
    (by decide +kernel)

theorem full_entry_00_29 :
    IntegerResidualGenerated.K0.EntryIdentity 0 29 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 0 29
    770653921371295500 (-5611028577264) 106742127069968
    (full_gram_row00_query 29) (full_residual_row00_query 29)
    complete_dot_00_29 (by decide +kernel)

theorem complete_dot_00_30 :
    (∑ k, IntegerResidualGenerated.K0.cnum 0 k * IntegerResidualGenerated.K0.cnum 30 k) = (-253445991063252) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 0 30
    fullFactorRow00 fullFactorRow30 full_factor_row00_query full_factor_row30_query).trans
    (by decide +kernel)

theorem full_entry_00_30 :
    IntegerResidualGenerated.K0.EntryIdentity 0 30 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 0 30
    (-1829822547589322220) (-24352614138204) (-253445991063252)
    (full_gram_row00_query 30) (full_residual_row00_query 30)
    complete_dot_00_30 (by decide +kernel)

theorem complete_dot_00_31 :
    (∑ k, IntegerResidualGenerated.K0.cnum 0 k * IntegerResidualGenerated.K0.cnum 31 k) = 106742127069968 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 0 31
    fullFactorRow00 fullFactorRow31 full_factor_row00_query full_factor_row31_query).trans
    (by decide +kernel)

theorem full_entry_00_31 :
    IntegerResidualGenerated.K0.EntryIdentity 0 31 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 0 31
    770653921371295500 (-5611028577264) 106742127069968
    (full_gram_row00_query 31) (full_residual_row00_query 31)
    complete_dot_00_31 (by decide +kernel)

theorem complete_dot_00_32 :
    (∑ k, IntegerResidualGenerated.K0.cnum 0 k * IntegerResidualGenerated.K0.cnum 32 k) = 106742127069968 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 0 32
    fullFactorRow00 fullFactorRow32 full_factor_row00_query full_factor_row32_query).trans
    (by decide +kernel)

theorem full_entry_00_32 :
    IntegerResidualGenerated.K0.EntryIdentity 0 32 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 0 32
    770653921371295500 (-5611028577264) 106742127069968
    (full_gram_row00_query 32) (full_residual_row00_query 32)
    complete_dot_00_32 (by decide +kernel)

theorem complete_dot_00_33 :
    (∑ k, IntegerResidualGenerated.K0.cnum 0 k * IntegerResidualGenerated.K0.cnum 33 k) = 106742127069968 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 0 33
    fullFactorRow00 fullFactorRow33 full_factor_row00_query full_factor_row33_query).trans
    (by decide +kernel)

theorem full_entry_00_33 :
    IntegerResidualGenerated.K0.EntryIdentity 0 33 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 0 33
    770653921371295500 (-5611028577264) 106742127069968
    (full_gram_row00_query 33) (full_residual_row00_query 33)
    complete_dot_00_33 (by decide +kernel)

theorem complete_dot_00_34 :
    (∑ k, IntegerResidualGenerated.K0.cnum 0 k * IntegerResidualGenerated.K0.cnum 34 k) = 106742127069968 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 0 34
    fullFactorRow00 fullFactorRow34 full_factor_row00_query full_factor_row34_query).trans
    (by decide +kernel)

theorem full_entry_00_34 :
    IntegerResidualGenerated.K0.EntryIdentity 0 34 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 0 34
    770653921371295500 (-5611028577264) 106742127069968
    (full_gram_row00_query 34) (full_residual_row00_query 34)
    complete_dot_00_34 (by decide +kernel)

theorem complete_dot_00_35 :
    (∑ k, IntegerResidualGenerated.K0.cnum 0 k * IntegerResidualGenerated.K0.cnum 35 k) = 106742127069968 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 0 35
    fullFactorRow00 fullFactorRow35 full_factor_row00_query full_factor_row35_query).trans
    (by decide +kernel)

theorem full_entry_00_35 :
    IntegerResidualGenerated.K0.EntryIdentity 0 35 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 0 35
    770653921371295500 (-5611028577264) 106742127069968
    (full_gram_row00_query 35) (full_residual_row00_query 35)
    complete_dot_00_35 (by decide +kernel)

theorem complete_dot_00_36 :
    (∑ k, IntegerResidualGenerated.K0.cnum 0 k * IntegerResidualGenerated.K0.cnum 36 k) = 106742127069968 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 0 36
    fullFactorRow00 fullFactorRow36 full_factor_row00_query full_factor_row36_query).trans
    (by decide +kernel)

theorem full_entry_00_36 :
    IntegerResidualGenerated.K0.EntryIdentity 0 36 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 0 36
    770653921371295500 (-5611028577264) 106742127069968
    (full_gram_row00_query 36) (full_residual_row00_query 36)
    complete_dot_00_36 (by decide +kernel)

theorem complete_dot_00_37 :
    (∑ k, IntegerResidualGenerated.K0.cnum 0 k * IntegerResidualGenerated.K0.cnum 37 k) = (-253445991063252) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 0 37
    fullFactorRow00 fullFactorRow37 full_factor_row00_query full_factor_row37_query).trans
    (by decide +kernel)

theorem full_entry_00_37 :
    IntegerResidualGenerated.K0.EntryIdentity 0 37 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 0 37
    (-1829822547589322220) (-24352614138204) (-253445991063252)
    (full_gram_row00_query 37) (full_residual_row00_query 37)
    complete_dot_00_37 (by decide +kernel)

theorem complete_dot_00_38 :
    (∑ k, IntegerResidualGenerated.K0.cnum 0 k * IntegerResidualGenerated.K0.cnum 38 k) = 106742127069968 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 0 38
    fullFactorRow00 fullFactorRow38 full_factor_row00_query full_factor_row38_query).trans
    (by decide +kernel)

theorem full_entry_00_38 :
    IntegerResidualGenerated.K0.EntryIdentity 0 38 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 0 38
    770653921371295500 (-5611028577264) 106742127069968
    (full_gram_row00_query 38) (full_residual_row00_query 38)
    complete_dot_00_38 (by decide +kernel)

theorem complete_dot_00_39 :
    (∑ k, IntegerResidualGenerated.K0.cnum 0 k * IntegerResidualGenerated.K0.cnum 39 k) = 106742127069968 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 0 39
    fullFactorRow00 fullFactorRow39 full_factor_row00_query full_factor_row39_query).trans
    (by decide +kernel)

theorem full_entry_00_39 :
    IntegerResidualGenerated.K0.EntryIdentity 0 39 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 0 39
    770653921371295500 (-5611028577264) 106742127069968
    (full_gram_row00_query 39) (full_residual_row00_query 39)
    complete_dot_00_39 (by decide +kernel)

theorem complete_dot_00_40 :
    (∑ k, IntegerResidualGenerated.K0.cnum 0 k * IntegerResidualGenerated.K0.cnum 40 k) = 106742127069968 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 0 40
    fullFactorRow00 fullFactorRow40 full_factor_row00_query full_factor_row40_query).trans
    (by decide +kernel)

theorem full_entry_00_40 :
    IntegerResidualGenerated.K0.EntryIdentity 0 40 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 0 40
    770653921371295500 (-5611028577264) 106742127069968
    (full_gram_row00_query 40) (full_residual_row00_query 40)
    complete_dot_00_40 (by decide +kernel)

theorem complete_dot_00_41 :
    (∑ k, IntegerResidualGenerated.K0.cnum 0 k * IntegerResidualGenerated.K0.cnum 41 k) = 106742127069968 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 0 41
    fullFactorRow00 fullFactorRow41 full_factor_row00_query full_factor_row41_query).trans
    (by decide +kernel)

theorem full_entry_00_41 :
    IntegerResidualGenerated.K0.EntryIdentity 0 41 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 0 41
    770653921371295500 (-5611028577264) 106742127069968
    (full_gram_row00_query 41) (full_residual_row00_query 41)
    complete_dot_00_41 (by decide +kernel)

theorem complete_dot_00_42 :
    (∑ k, IntegerResidualGenerated.K0.cnum 0 k * IntegerResidualGenerated.K0.cnum 42 k) = 106742127069968 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 0 42
    fullFactorRow00 fullFactorRow42 full_factor_row00_query full_factor_row42_query).trans
    (by decide +kernel)

theorem full_entry_00_42 :
    IntegerResidualGenerated.K0.EntryIdentity 0 42 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 0 42
    770653921371295500 (-5611028577264) 106742127069968
    (full_gram_row00_query 42) (full_residual_row00_query 42)
    complete_dot_00_42 (by decide +kernel)

theorem complete_dot_00_43 :
    (∑ k, IntegerResidualGenerated.K0.cnum 0 k * IntegerResidualGenerated.K0.cnum 43 k) = 106742127069968 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 0 43
    fullFactorRow00 fullFactorRow43 full_factor_row00_query full_factor_row43_query).trans
    (by decide +kernel)

theorem full_entry_00_43 :
    IntegerResidualGenerated.K0.EntryIdentity 0 43 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 0 43
    770653921371295500 (-5611028577264) 106742127069968
    (full_gram_row00_query 43) (full_residual_row00_query 43)
    complete_dot_00_43 (by decide +kernel)

theorem complete_dot_00_44 :
    (∑ k, IntegerResidualGenerated.K0.cnum 0 k * IntegerResidualGenerated.K0.cnum 44 k) = 106742127069968 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 0 44
    fullFactorRow00 fullFactorRow44 full_factor_row00_query full_factor_row44_query).trans
    (by decide +kernel)

theorem full_entry_00_44 :
    IntegerResidualGenerated.K0.EntryIdentity 0 44 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 0 44
    770653921371295500 (-5611028577264) 106742127069968
    (full_gram_row00_query 44) (full_residual_row00_query 44)
    complete_dot_00_44 (by decide +kernel)

theorem complete_dot_00_45 :
    (∑ k, IntegerResidualGenerated.K0.cnum 0 k * IntegerResidualGenerated.K0.cnum 45 k) = 106742127069968 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 0 45
    fullFactorRow00 fullFactorRow45 full_factor_row00_query full_factor_row45_query).trans
    (by decide +kernel)

theorem full_entry_00_45 :
    IntegerResidualGenerated.K0.EntryIdentity 0 45 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 0 45
    770653921371295500 (-5611028577264) 106742127069968
    (full_gram_row00_query 45) (full_residual_row00_query 45)
    complete_dot_00_45 (by decide +kernel)

theorem complete_dot_00_46 :
    (∑ k, IntegerResidualGenerated.K0.cnum 0 k * IntegerResidualGenerated.K0.cnum 46 k) = 106742127069968 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 0 46
    fullFactorRow00 fullFactorRow46 full_factor_row00_query full_factor_row46_query).trans
    (by decide +kernel)

theorem full_entry_00_46 :
    IntegerResidualGenerated.K0.EntryIdentity 0 46 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 0 46
    770653921371295500 (-5611028577264) 106742127069968
    (full_gram_row00_query 46) (full_residual_row00_query 46)
    complete_dot_00_46 (by decide +kernel)

theorem complete_dot_00_47 :
    (∑ k, IntegerResidualGenerated.K0.cnum 0 k * IntegerResidualGenerated.K0.cnum 47 k) = (-253445991063252) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 0 47
    fullFactorRow00 fullFactorRow47 full_factor_row00_query full_factor_row47_query).trans
    (by decide +kernel)

theorem full_entry_00_47 :
    IntegerResidualGenerated.K0.EntryIdentity 0 47 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 0 47
    (-1829822547589322220) (-24352614138204) (-253445991063252)
    (full_gram_row00_query 47) (full_residual_row00_query 47)
    complete_dot_00_47 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
