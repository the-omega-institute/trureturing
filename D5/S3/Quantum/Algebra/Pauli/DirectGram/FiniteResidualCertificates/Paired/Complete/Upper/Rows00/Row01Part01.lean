/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows00/Row01Part01
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows00/Row01Part01.PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.complete_dot_01_25
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row48
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Gram.Row01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Residual.Row01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Pilot

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_dot_01_25 :
    (∑ k, IntegerResidualGenerated.H0.cnum 1 k * IntegerResidualGenerated.H0.cnum 25 k) = 18031326159742 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 1 25
    fullFactorRow01 fullFactorRow25 full_factor_row01_query full_factor_row25_query).trans
    (by decide +kernel)

theorem full_entry_01_25 :
    IntegerResidualGenerated.H0.EntryIdentity 1 25 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 1 25
    34569671460686817 (-5084096705142) 18031326159742
    (full_gram_row01_query 25) (full_residual_row01_query 25)
    complete_dot_01_25 (by decide +kernel)

theorem complete_dot_01_26 :
    (∑ k, IntegerResidualGenerated.H0.cnum 1 k * IntegerResidualGenerated.H0.cnum 26 k) = 18031326159742 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 1 26
    fullFactorRow01 fullFactorRow26 full_factor_row01_query full_factor_row26_query).trans
    (by decide +kernel)

theorem full_entry_01_26 :
    IntegerResidualGenerated.H0.EntryIdentity 1 26 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 1 26
    34569671460686817 (-5084096705142) 18031326159742
    (full_gram_row01_query 26) (full_residual_row01_query 26)
    complete_dot_01_26 (by decide +kernel)

theorem complete_dot_01_27 :
    (∑ k, IntegerResidualGenerated.H0.cnum 1 k * IntegerResidualGenerated.H0.cnum 27 k) = (-94683513823514) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 1 27
    fullFactorRow01 fullFactorRow27 full_factor_row01_query full_factor_row27_query).trans
    (by decide +kernel)

theorem full_entry_01_27 :
    IntegerResidualGenerated.H0.EntryIdentity 1 27 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 1 27
    (-181527332438635040) (-5052680175686) (-94683513823514)
    (full_gram_row01_query 27) (full_residual_row01_query 27)
    complete_dot_01_27 (by decide +kernel)

theorem complete_dot_01_28 :
    (∑ k, IntegerResidualGenerated.H0.cnum 1 k * IntegerResidualGenerated.H0.cnum 28 k) = (-94683513823514) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 1 28
    fullFactorRow01 fullFactorRow28 full_factor_row01_query full_factor_row28_query).trans
    (by decide +kernel)

theorem full_entry_01_28 :
    IntegerResidualGenerated.H0.EntryIdentity 1 28 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 1 28
    (-181527332438635040) (-5052680175686) (-94683513823514)
    (full_gram_row01_query 28) (full_residual_row01_query 28)
    complete_dot_01_28 (by decide +kernel)

theorem complete_dot_01_29 :
    (∑ k, IntegerResidualGenerated.H0.cnum 1 k * IntegerResidualGenerated.H0.cnum 29 k) = (-94683513823514) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 1 29
    fullFactorRow01 fullFactorRow29 full_factor_row01_query full_factor_row29_query).trans
    (by decide +kernel)

theorem full_entry_01_29 :
    IntegerResidualGenerated.H0.EntryIdentity 1 29 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 1 29
    (-181527332438635040) (-5052680175686) (-94683513823514)
    (full_gram_row01_query 29) (full_residual_row01_query 29)
    complete_dot_01_29 (by decide +kernel)

theorem complete_dot_01_30 :
    (∑ k, IntegerResidualGenerated.H0.cnum 1 k * IntegerResidualGenerated.H0.cnum 30 k) = 112481453883220 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 1 30
    fullFactorRow01 fullFactorRow30 full_factor_row01_query full_factor_row30_query).trans
    (by decide +kernel)

theorem full_entry_01_30 :
    IntegerResidualGenerated.H0.EntryIdentity 1 30 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 1 30
    215649548603409804 (-7262953463220) 112481453883220
    (full_gram_row01_query 30) (full_residual_row01_query 30)
    complete_dot_01_30 (by decide +kernel)

theorem complete_dot_01_31 :
    (∑ k, IntegerResidualGenerated.H0.cnum 1 k * IntegerResidualGenerated.H0.cnum 31 k) = (-70623368895702) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 1 31
    fullFactorRow01 fullFactorRow31 full_factor_row01_query full_factor_row31_query).trans
    (by decide +kernel)

theorem full_entry_01_31 :
    IntegerResidualGenerated.H0.EntryIdentity 1 31 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 1 31
    (-135399175439062260) 18031146510102 (-70623368895702)
    (full_gram_row01_query 31) (full_residual_row01_query 31)
    complete_dot_01_31 (by decide +kernel)

theorem complete_dot_01_32 :
    (∑ k, IntegerResidualGenerated.H0.cnum 1 k * IntegerResidualGenerated.H0.cnum 32 k) = 18031326159742 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 1 32
    fullFactorRow01 fullFactorRow32 full_factor_row01_query full_factor_row32_query).trans
    (by decide +kernel)

theorem full_entry_01_32 :
    IntegerResidualGenerated.H0.EntryIdentity 1 32 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 1 32
    34569671460686817 (-5084096705142) 18031326159742
    (full_gram_row01_query 32) (full_residual_row01_query 32)
    complete_dot_01_32 (by decide +kernel)

theorem complete_dot_01_33 :
    (∑ k, IntegerResidualGenerated.H0.cnum 1 k * IntegerResidualGenerated.H0.cnum 33 k) = 18031326159742 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 1 33
    fullFactorRow01 fullFactorRow33 full_factor_row01_query full_factor_row33_query).trans
    (by decide +kernel)

theorem full_entry_01_33 :
    IntegerResidualGenerated.H0.EntryIdentity 1 33 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 1 33
    34569671460686817 (-5084096705142) 18031326159742
    (full_gram_row01_query 33) (full_residual_row01_query 33)
    complete_dot_01_33 (by decide +kernel)

theorem complete_dot_01_34 :
    (∑ k, IntegerResidualGenerated.H0.cnum 1 k * IntegerResidualGenerated.H0.cnum 34 k) = (-94683513823514) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 1 34
    fullFactorRow01 fullFactorRow34 full_factor_row01_query full_factor_row34_query).trans
    (by decide +kernel)

theorem full_entry_01_34 :
    IntegerResidualGenerated.H0.EntryIdentity 1 34 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 1 34
    (-181527332438635040) (-5052680175686) (-94683513823514)
    (full_gram_row01_query 34) (full_residual_row01_query 34)
    complete_dot_01_34 (by decide +kernel)

theorem complete_dot_01_35 :
    (∑ k, IntegerResidualGenerated.H0.cnum 1 k * IntegerResidualGenerated.H0.cnum 35 k) = (-94683513823514) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 1 35
    fullFactorRow01 fullFactorRow35 full_factor_row01_query full_factor_row35_query).trans
    (by decide +kernel)

theorem full_entry_01_35 :
    IntegerResidualGenerated.H0.EntryIdentity 1 35 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 1 35
    (-181527332438635040) (-5052680175686) (-94683513823514)
    (full_gram_row01_query 35) (full_residual_row01_query 35)
    complete_dot_01_35 (by decide +kernel)

theorem complete_dot_01_36 :
    (∑ k, IntegerResidualGenerated.H0.cnum 1 k * IntegerResidualGenerated.H0.cnum 36 k) = (-94683513823514) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 1 36
    fullFactorRow01 fullFactorRow36 full_factor_row01_query full_factor_row36_query).trans
    (by decide +kernel)

theorem full_entry_01_36 :
    IntegerResidualGenerated.H0.EntryIdentity 1 36 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 1 36
    (-181527332438635040) (-5052680175686) (-94683513823514)
    (full_gram_row01_query 36) (full_residual_row01_query 36)
    complete_dot_01_36 (by decide +kernel)

theorem complete_dot_01_37 :
    (∑ k, IntegerResidualGenerated.H0.cnum 1 k * IntegerResidualGenerated.H0.cnum 37 k) = 112481453883220 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 1 37
    fullFactorRow01 fullFactorRow37 full_factor_row01_query full_factor_row37_query).trans
    (by decide +kernel)

theorem full_entry_01_37 :
    IntegerResidualGenerated.H0.EntryIdentity 1 37 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 1 37
    215649548603409804 (-7262953463220) 112481453883220
    (full_gram_row01_query 37) (full_residual_row01_query 37)
    complete_dot_01_37 (by decide +kernel)

theorem complete_dot_01_38 :
    (∑ k, IntegerResidualGenerated.H0.cnum 1 k * IntegerResidualGenerated.H0.cnum 38 k) = (-70623368895702) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 1 38
    fullFactorRow01 fullFactorRow38 full_factor_row01_query full_factor_row38_query).trans
    (by decide +kernel)

theorem full_entry_01_38 :
    IntegerResidualGenerated.H0.EntryIdentity 1 38 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 1 38
    (-135399175439062260) 18031146510102 (-70623368895702)
    (full_gram_row01_query 38) (full_residual_row01_query 38)
    complete_dot_01_38 (by decide +kernel)

theorem complete_dot_01_39 :
    (∑ k, IntegerResidualGenerated.H0.cnum 1 k * IntegerResidualGenerated.H0.cnum 39 k) = 18031326159742 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 1 39
    fullFactorRow01 fullFactorRow39 full_factor_row01_query full_factor_row39_query).trans
    (by decide +kernel)

theorem full_entry_01_39 :
    IntegerResidualGenerated.H0.EntryIdentity 1 39 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 1 39
    34569671460686817 (-5084096705142) 18031326159742
    (full_gram_row01_query 39) (full_residual_row01_query 39)
    complete_dot_01_39 (by decide +kernel)

theorem complete_dot_01_40 :
    (∑ k, IntegerResidualGenerated.H0.cnum 1 k * IntegerResidualGenerated.H0.cnum 40 k) = 18031326159742 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 1 40
    fullFactorRow01 fullFactorRow40 full_factor_row01_query full_factor_row40_query).trans
    (by decide +kernel)

theorem full_entry_01_40 :
    IntegerResidualGenerated.H0.EntryIdentity 1 40 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 1 40
    34569671460686817 (-5084096705142) 18031326159742
    (full_gram_row01_query 40) (full_residual_row01_query 40)
    complete_dot_01_40 (by decide +kernel)

theorem complete_dot_01_41 :
    (∑ k, IntegerResidualGenerated.H0.cnum 1 k * IntegerResidualGenerated.H0.cnum 41 k) = (-94683513823514) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 1 41
    fullFactorRow01 fullFactorRow41 full_factor_row01_query full_factor_row41_query).trans
    (by decide +kernel)

theorem full_entry_01_41 :
    IntegerResidualGenerated.H0.EntryIdentity 1 41 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 1 41
    (-181527332438635040) (-5052680175686) (-94683513823514)
    (full_gram_row01_query 41) (full_residual_row01_query 41)
    complete_dot_01_41 (by decide +kernel)

theorem complete_dot_01_42 :
    (∑ k, IntegerResidualGenerated.H0.cnum 1 k * IntegerResidualGenerated.H0.cnum 42 k) = (-94683513823514) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 1 42
    fullFactorRow01 fullFactorRow42 full_factor_row01_query full_factor_row42_query).trans
    (by decide +kernel)

theorem full_entry_01_42 :
    IntegerResidualGenerated.H0.EntryIdentity 1 42 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 1 42
    (-181527332438635040) (-5052680175686) (-94683513823514)
    (full_gram_row01_query 42) (full_residual_row01_query 42)
    complete_dot_01_42 (by decide +kernel)

theorem complete_dot_01_43 :
    (∑ k, IntegerResidualGenerated.H0.cnum 1 k * IntegerResidualGenerated.H0.cnum 43 k) = (-94683513823514) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 1 43
    fullFactorRow01 fullFactorRow43 full_factor_row01_query full_factor_row43_query).trans
    (by decide +kernel)

theorem full_entry_01_43 :
    IntegerResidualGenerated.H0.EntryIdentity 1 43 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 1 43
    (-181527332438635040) (-5052680175686) (-94683513823514)
    (full_gram_row01_query 43) (full_residual_row01_query 43)
    complete_dot_01_43 (by decide +kernel)

theorem complete_dot_01_44 :
    (∑ k, IntegerResidualGenerated.H0.cnum 1 k * IntegerResidualGenerated.H0.cnum 44 k) = (-94683513823514) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 1 44
    fullFactorRow01 fullFactorRow44 full_factor_row01_query full_factor_row44_query).trans
    (by decide +kernel)

theorem full_entry_01_44 :
    IntegerResidualGenerated.H0.EntryIdentity 1 44 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 1 44
    (-181527332438635040) (-5052680175686) (-94683513823514)
    (full_gram_row01_query 44) (full_residual_row01_query 44)
    complete_dot_01_44 (by decide +kernel)

theorem complete_dot_01_45 :
    (∑ k, IntegerResidualGenerated.H0.cnum 1 k * IntegerResidualGenerated.H0.cnum 45 k) = (-94683513823514) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 1 45
    fullFactorRow01 fullFactorRow45 full_factor_row01_query full_factor_row45_query).trans
    (by decide +kernel)

theorem full_entry_01_45 :
    IntegerResidualGenerated.H0.EntryIdentity 1 45 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 1 45
    (-181527332438635040) (-5052680175686) (-94683513823514)
    (full_gram_row01_query 45) (full_residual_row01_query 45)
    complete_dot_01_45 (by decide +kernel)

theorem complete_dot_01_46 :
    (∑ k, IntegerResidualGenerated.H0.cnum 1 k * IntegerResidualGenerated.H0.cnum 46 k) = (-94683513823514) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 1 46
    fullFactorRow01 fullFactorRow46 full_factor_row01_query full_factor_row46_query).trans
    (by decide +kernel)

theorem full_entry_01_46 :
    IntegerResidualGenerated.H0.EntryIdentity 1 46 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 1 46
    (-181527332438635040) (-5052680175686) (-94683513823514)
    (full_gram_row01_query 46) (full_residual_row01_query 46)
    complete_dot_01_46 (by decide +kernel)

theorem complete_dot_01_47 :
    (∑ k, IntegerResidualGenerated.H0.cnum 1 k * IntegerResidualGenerated.H0.cnum 47 k) = 112481453883220 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 1 47
    fullFactorRow01 fullFactorRow47 full_factor_row01_query full_factor_row47_query).trans
    (by decide +kernel)

theorem full_entry_01_47 :
    IntegerResidualGenerated.H0.EntryIdentity 1 47 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 1 47
    215649548603409804 (-7262953463220) 112481453883220
    (full_gram_row01_query 47) (full_residual_row01_query 47)
    complete_dot_01_47 (by decide +kernel)

theorem complete_dot_01_48 :
    (∑ k, IntegerResidualGenerated.H0.cnum 1 k * IntegerResidualGenerated.H0.cnum 48 k) = (-70623368895702) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 1 48
    fullFactorRow01 fullFactorRow48 full_factor_row01_query full_factor_row48_query).trans
    (by decide +kernel)

theorem full_entry_01_48 :
    IntegerResidualGenerated.H0.EntryIdentity 1 48 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 1 48
    (-135399175439062260) 18031146510102 (-70623368895702)
    (full_gram_row01_query 48) (full_residual_row01_query 48)
    complete_dot_01_48 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_01_25 :
    (∑ k, IntegerResidualGenerated.K0.cnum 1 k * IntegerResidualGenerated.K0.cnum 25 k) = (-65128779789300) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 1 25
    fullFactorRow01 fullFactorRow25 full_factor_row01_query full_factor_row25_query).trans
    (by decide +kernel)

theorem full_entry_01_25 :
    IntegerResidualGenerated.K0.EntryIdentity 1 25 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 1 25
    (-470215009082123910) (-3236390081100) (-65128779789300)
    (full_gram_row01_query 25) (full_residual_row01_query 25)
    complete_dot_01_25 (by decide +kernel)

theorem complete_dot_01_26 :
    (∑ k, IntegerResidualGenerated.K0.cnum 1 k * IntegerResidualGenerated.K0.cnum 26 k) = (-65128779789300) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 1 26
    fullFactorRow01 fullFactorRow26 full_factor_row01_query full_factor_row26_query).trans
    (by decide +kernel)

theorem full_entry_01_26 :
    IntegerResidualGenerated.K0.EntryIdentity 1 26 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 1 26
    (-470215009082123910) (-3236390081100) (-65128779789300)
    (full_gram_row01_query 26) (full_residual_row01_query 26)
    complete_dot_01_26 (by decide +kernel)

theorem complete_dot_01_27 :
    (∑ k, IntegerResidualGenerated.K0.cnum 1 k * IntegerResidualGenerated.K0.cnum 27 k) = (-88279386636472) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 1 27
    fullFactorRow01 fullFactorRow27 full_factor_row01_query full_factor_row27_query).trans
    (by decide +kernel)

theorem full_entry_01_27 :
    IntegerResidualGenerated.K0.EntryIdentity 1 27 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 1 27
    (-637357154710120020) (-22615558659144) (-88279386636472)
    (full_gram_row01_query 27) (full_residual_row01_query 27)
    complete_dot_01_27 (by decide +kernel)

theorem complete_dot_01_28 :
    (∑ k, IntegerResidualGenerated.K0.cnum 1 k * IntegerResidualGenerated.K0.cnum 28 k) = (-88279386636472) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 1 28
    fullFactorRow01 fullFactorRow28 full_factor_row01_query full_factor_row28_query).trans
    (by decide +kernel)

theorem full_entry_01_28 :
    IntegerResidualGenerated.K0.EntryIdentity 1 28 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 1 28
    (-637357154710120020) (-22615558659144) (-88279386636472)
    (full_gram_row01_query 28) (full_residual_row01_query 28)
    complete_dot_01_28 (by decide +kernel)

theorem complete_dot_01_29 :
    (∑ k, IntegerResidualGenerated.K0.cnum 1 k * IntegerResidualGenerated.K0.cnum 29 k) = (-88279386636472) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 1 29
    fullFactorRow01 fullFactorRow29 full_factor_row01_query full_factor_row29_query).trans
    (by decide +kernel)

theorem full_entry_01_29 :
    IntegerResidualGenerated.K0.EntryIdentity 1 29 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 1 29
    (-637357154710120020) (-22615558659144) (-88279386636472)
    (full_gram_row01_query 29) (full_residual_row01_query 29)
    complete_dot_01_29 (by decide +kernel)

theorem complete_dot_01_30 :
    (∑ k, IntegerResidualGenerated.K0.cnum 1 k * IntegerResidualGenerated.K0.cnum 30 k) = 197798651504841 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 1 30
    fullFactorRow01 fullFactorRow30 full_factor_row01_query full_factor_row30_query).trans
    (by decide +kernel)

theorem full_entry_01_30 :
    IntegerResidualGenerated.K0.EntryIdentity 1 30 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 1 30
    1428061476628975320 113057914898907 197798651504841
    (full_gram_row01_query 30) (full_residual_row01_query 30)
    complete_dot_01_30 (by decide +kernel)

theorem complete_dot_01_31 :
    (∑ k, IntegerResidualGenerated.K0.cnum 1 k * IntegerResidualGenerated.K0.cnum 31 k) = (-112905099451028) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 1 31
    fullFactorRow01 fullFactorRow31 full_factor_row01_query full_factor_row31_query).trans
    (by decide +kernel)

theorem full_entry_01_31 :
    IntegerResidualGenerated.K0.EntryIdentity 1 31 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 1 31
    (-815149241816210840) (-53237364063356) (-112905099451028)
    (full_gram_row01_query 31) (full_residual_row01_query 31)
    complete_dot_01_31 (by decide +kernel)

theorem complete_dot_01_32 :
    (∑ k, IntegerResidualGenerated.K0.cnum 1 k * IntegerResidualGenerated.K0.cnum 32 k) = (-65128779789300) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 1 32
    fullFactorRow01 fullFactorRow32 full_factor_row01_query full_factor_row32_query).trans
    (by decide +kernel)

theorem full_entry_01_32 :
    IntegerResidualGenerated.K0.EntryIdentity 1 32 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 1 32
    (-470215009082123910) (-3236390081100) (-65128779789300)
    (full_gram_row01_query 32) (full_residual_row01_query 32)
    complete_dot_01_32 (by decide +kernel)

theorem complete_dot_01_33 :
    (∑ k, IntegerResidualGenerated.K0.cnum 1 k * IntegerResidualGenerated.K0.cnum 33 k) = (-65128779789300) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 1 33
    fullFactorRow01 fullFactorRow33 full_factor_row01_query full_factor_row33_query).trans
    (by decide +kernel)

theorem full_entry_01_33 :
    IntegerResidualGenerated.K0.EntryIdentity 1 33 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 1 33
    (-470215009082123910) (-3236390081100) (-65128779789300)
    (full_gram_row01_query 33) (full_residual_row01_query 33)
    complete_dot_01_33 (by decide +kernel)

theorem complete_dot_01_34 :
    (∑ k, IntegerResidualGenerated.K0.cnum 1 k * IntegerResidualGenerated.K0.cnum 34 k) = (-88279386636472) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 1 34
    fullFactorRow01 fullFactorRow34 full_factor_row01_query full_factor_row34_query).trans
    (by decide +kernel)

theorem full_entry_01_34 :
    IntegerResidualGenerated.K0.EntryIdentity 1 34 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 1 34
    (-637357154710120020) (-22615558659144) (-88279386636472)
    (full_gram_row01_query 34) (full_residual_row01_query 34)
    complete_dot_01_34 (by decide +kernel)

theorem complete_dot_01_35 :
    (∑ k, IntegerResidualGenerated.K0.cnum 1 k * IntegerResidualGenerated.K0.cnum 35 k) = (-88279386636472) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 1 35
    fullFactorRow01 fullFactorRow35 full_factor_row01_query full_factor_row35_query).trans
    (by decide +kernel)

theorem full_entry_01_35 :
    IntegerResidualGenerated.K0.EntryIdentity 1 35 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 1 35
    (-637357154710120020) (-22615558659144) (-88279386636472)
    (full_gram_row01_query 35) (full_residual_row01_query 35)
    complete_dot_01_35 (by decide +kernel)

theorem complete_dot_01_36 :
    (∑ k, IntegerResidualGenerated.K0.cnum 1 k * IntegerResidualGenerated.K0.cnum 36 k) = (-88279386636472) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 1 36
    fullFactorRow01 fullFactorRow36 full_factor_row01_query full_factor_row36_query).trans
    (by decide +kernel)

theorem full_entry_01_36 :
    IntegerResidualGenerated.K0.EntryIdentity 1 36 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 1 36
    (-637357154710120020) (-22615558659144) (-88279386636472)
    (full_gram_row01_query 36) (full_residual_row01_query 36)
    complete_dot_01_36 (by decide +kernel)

theorem complete_dot_01_37 :
    (∑ k, IntegerResidualGenerated.K0.cnum 1 k * IntegerResidualGenerated.K0.cnum 37 k) = 197798651504841 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 1 37
    fullFactorRow01 fullFactorRow37 full_factor_row01_query full_factor_row37_query).trans
    (by decide +kernel)

theorem full_entry_01_37 :
    IntegerResidualGenerated.K0.EntryIdentity 1 37 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 1 37
    1428061476628975320 113057914898907 197798651504841
    (full_gram_row01_query 37) (full_residual_row01_query 37)
    complete_dot_01_37 (by decide +kernel)

theorem complete_dot_01_38 :
    (∑ k, IntegerResidualGenerated.K0.cnum 1 k * IntegerResidualGenerated.K0.cnum 38 k) = (-112905099451028) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 1 38
    fullFactorRow01 fullFactorRow38 full_factor_row01_query full_factor_row38_query).trans
    (by decide +kernel)

theorem full_entry_01_38 :
    IntegerResidualGenerated.K0.EntryIdentity 1 38 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 1 38
    (-815149241816210840) (-53237364063356) (-112905099451028)
    (full_gram_row01_query 38) (full_residual_row01_query 38)
    complete_dot_01_38 (by decide +kernel)

theorem complete_dot_01_39 :
    (∑ k, IntegerResidualGenerated.K0.cnum 1 k * IntegerResidualGenerated.K0.cnum 39 k) = (-65128779789300) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 1 39
    fullFactorRow01 fullFactorRow39 full_factor_row01_query full_factor_row39_query).trans
    (by decide +kernel)

theorem full_entry_01_39 :
    IntegerResidualGenerated.K0.EntryIdentity 1 39 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 1 39
    (-470215009082123910) (-3236390081100) (-65128779789300)
    (full_gram_row01_query 39) (full_residual_row01_query 39)
    complete_dot_01_39 (by decide +kernel)

theorem complete_dot_01_40 :
    (∑ k, IntegerResidualGenerated.K0.cnum 1 k * IntegerResidualGenerated.K0.cnum 40 k) = (-65128779789300) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 1 40
    fullFactorRow01 fullFactorRow40 full_factor_row01_query full_factor_row40_query).trans
    (by decide +kernel)

theorem full_entry_01_40 :
    IntegerResidualGenerated.K0.EntryIdentity 1 40 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 1 40
    (-470215009082123910) (-3236390081100) (-65128779789300)
    (full_gram_row01_query 40) (full_residual_row01_query 40)
    complete_dot_01_40 (by decide +kernel)

theorem complete_dot_01_41 :
    (∑ k, IntegerResidualGenerated.K0.cnum 1 k * IntegerResidualGenerated.K0.cnum 41 k) = (-88279386636472) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 1 41
    fullFactorRow01 fullFactorRow41 full_factor_row01_query full_factor_row41_query).trans
    (by decide +kernel)

theorem full_entry_01_41 :
    IntegerResidualGenerated.K0.EntryIdentity 1 41 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 1 41
    (-637357154710120020) (-22615558659144) (-88279386636472)
    (full_gram_row01_query 41) (full_residual_row01_query 41)
    complete_dot_01_41 (by decide +kernel)

theorem complete_dot_01_42 :
    (∑ k, IntegerResidualGenerated.K0.cnum 1 k * IntegerResidualGenerated.K0.cnum 42 k) = (-88279386636472) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 1 42
    fullFactorRow01 fullFactorRow42 full_factor_row01_query full_factor_row42_query).trans
    (by decide +kernel)

theorem full_entry_01_42 :
    IntegerResidualGenerated.K0.EntryIdentity 1 42 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 1 42
    (-637357154710120020) (-22615558659144) (-88279386636472)
    (full_gram_row01_query 42) (full_residual_row01_query 42)
    complete_dot_01_42 (by decide +kernel)

theorem complete_dot_01_43 :
    (∑ k, IntegerResidualGenerated.K0.cnum 1 k * IntegerResidualGenerated.K0.cnum 43 k) = (-88279386636472) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 1 43
    fullFactorRow01 fullFactorRow43 full_factor_row01_query full_factor_row43_query).trans
    (by decide +kernel)

theorem full_entry_01_43 :
    IntegerResidualGenerated.K0.EntryIdentity 1 43 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 1 43
    (-637357154710120020) (-22615558659144) (-88279386636472)
    (full_gram_row01_query 43) (full_residual_row01_query 43)
    complete_dot_01_43 (by decide +kernel)

theorem complete_dot_01_44 :
    (∑ k, IntegerResidualGenerated.K0.cnum 1 k * IntegerResidualGenerated.K0.cnum 44 k) = (-88279386636472) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 1 44
    fullFactorRow01 fullFactorRow44 full_factor_row01_query full_factor_row44_query).trans
    (by decide +kernel)

theorem full_entry_01_44 :
    IntegerResidualGenerated.K0.EntryIdentity 1 44 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 1 44
    (-637357154710120020) (-22615558659144) (-88279386636472)
    (full_gram_row01_query 44) (full_residual_row01_query 44)
    complete_dot_01_44 (by decide +kernel)

theorem complete_dot_01_45 :
    (∑ k, IntegerResidualGenerated.K0.cnum 1 k * IntegerResidualGenerated.K0.cnum 45 k) = (-88279386636472) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 1 45
    fullFactorRow01 fullFactorRow45 full_factor_row01_query full_factor_row45_query).trans
    (by decide +kernel)

theorem full_entry_01_45 :
    IntegerResidualGenerated.K0.EntryIdentity 1 45 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 1 45
    (-637357154710120020) (-22615558659144) (-88279386636472)
    (full_gram_row01_query 45) (full_residual_row01_query 45)
    complete_dot_01_45 (by decide +kernel)

theorem complete_dot_01_46 :
    (∑ k, IntegerResidualGenerated.K0.cnum 1 k * IntegerResidualGenerated.K0.cnum 46 k) = (-88279386636472) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 1 46
    fullFactorRow01 fullFactorRow46 full_factor_row01_query full_factor_row46_query).trans
    (by decide +kernel)

theorem full_entry_01_46 :
    IntegerResidualGenerated.K0.EntryIdentity 1 46 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 1 46
    (-637357154710120020) (-22615558659144) (-88279386636472)
    (full_gram_row01_query 46) (full_residual_row01_query 46)
    complete_dot_01_46 (by decide +kernel)

theorem complete_dot_01_47 :
    (∑ k, IntegerResidualGenerated.K0.cnum 1 k * IntegerResidualGenerated.K0.cnum 47 k) = 197798651504841 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 1 47
    fullFactorRow01 fullFactorRow47 full_factor_row01_query full_factor_row47_query).trans
    (by decide +kernel)

theorem full_entry_01_47 :
    IntegerResidualGenerated.K0.EntryIdentity 1 47 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 1 47
    1428061476628975320 113057914898907 197798651504841
    (full_gram_row01_query 47) (full_residual_row01_query 47)
    complete_dot_01_47 (by decide +kernel)

theorem complete_dot_01_48 :
    (∑ k, IntegerResidualGenerated.K0.cnum 1 k * IntegerResidualGenerated.K0.cnum 48 k) = (-112905099451028) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 1 48
    fullFactorRow01 fullFactorRow48 full_factor_row01_query full_factor_row48_query).trans
    (by decide +kernel)

theorem full_entry_01_48 :
    IntegerResidualGenerated.K0.EntryIdentity 1 48 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 1 48
    (-815149241816210840) (-53237364063356) (-112905099451028)
    (full_gram_row01_query 48) (full_residual_row01_query 48)
    complete_dot_01_48 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
