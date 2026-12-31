/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows00/Row03Part01
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows00/Row03Part01.PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.complete_dot_03_27
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row03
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row49
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row50
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Gram.Row03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Residual.Row03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Pilot

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_dot_03_27 :
    (∑ k, IntegerResidualGenerated.H0.cnum 3 k * IntegerResidualGenerated.H0.cnum 27 k) = (-94683521097870) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 3 27
    fullFactorRow03 fullFactorRow27 full_factor_row03_query full_factor_row27_query).trans
    (by decide +kernel)

theorem full_entry_03_27 :
    IntegerResidualGenerated.H0.EntryIdentity 3 27 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 3 27
    (-181527332438635040) 8893722421870 (-94683521097870)
    (full_gram_row03_query 27) (full_residual_row03_query 27)
    complete_dot_03_27 (by decide +kernel)

theorem complete_dot_03_28 :
    (∑ k, IntegerResidualGenerated.H0.cnum 3 k * IntegerResidualGenerated.H0.cnum 28 k) = (-94683521097870) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 3 28
    fullFactorRow03 fullFactorRow28 full_factor_row03_query full_factor_row28_query).trans
    (by decide +kernel)

theorem full_entry_03_28 :
    IntegerResidualGenerated.H0.EntryIdentity 3 28 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 3 28
    (-181527332438635040) 8893722421870 (-94683521097870)
    (full_gram_row03_query 28) (full_residual_row03_query 28)
    complete_dot_03_28 (by decide +kernel)

theorem complete_dot_03_29 :
    (∑ k, IntegerResidualGenerated.H0.cnum 3 k * IntegerResidualGenerated.H0.cnum 29 k) = (-94683521097870) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 3 29
    fullFactorRow03 fullFactorRow29 full_factor_row03_query full_factor_row29_query).trans
    (by decide +kernel)

theorem full_entry_03_29 :
    IntegerResidualGenerated.H0.EntryIdentity 3 29 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 3 29
    (-181527332438635040) 8893722421870 (-94683521097870)
    (full_gram_row03_query 29) (full_residual_row03_query 29)
    complete_dot_03_29 (by decide +kernel)

theorem complete_dot_03_30 :
    (∑ k, IntegerResidualGenerated.H0.cnum 3 k * IntegerResidualGenerated.H0.cnum 30 k) = 112481454970102 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 3 30
    fullFactorRow03 fullFactorRow30 full_factor_row03_query full_factor_row30_query).trans
    (by decide +kernel)

theorem full_entry_03_30 :
    IntegerResidualGenerated.H0.EntryIdentity 3 30 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 3 30
    215649548603409804 (-9346724720502) 112481454970102
    (full_gram_row03_query 30) (full_residual_row03_query 30)
    complete_dot_03_30 (by decide +kernel)

theorem complete_dot_03_31 :
    (∑ k, IntegerResidualGenerated.H0.cnum 3 k * IntegerResidualGenerated.H0.cnum 31 k) = 18031315313706 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 3 31
    fullFactorRow03 fullFactorRow31 full_factor_row03_query full_factor_row31_query).trans
    (by decide +kernel)

theorem full_entry_03_31 :
    IntegerResidualGenerated.H0.EntryIdentity 3 31 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 3 31
    34569671460686817 15709934360094 18031315313706
    (full_gram_row03_query 31) (full_residual_row03_query 31)
    complete_dot_03_31 (by decide +kernel)

theorem complete_dot_03_32 :
    (∑ k, IntegerResidualGenerated.H0.cnum 3 k * IntegerResidualGenerated.H0.cnum 32 k) = 18031315509974 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 3 32
    fullFactorRow03 fullFactorRow32 full_factor_row03_query full_factor_row32_query).trans
    (by decide +kernel)

theorem full_entry_03_32 :
    IntegerResidualGenerated.H0.EntryIdentity 3 32 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 3 32
    34569671460686817 15333649154226 18031315509974
    (full_gram_row03_query 32) (full_residual_row03_query 32)
    complete_dot_03_32 (by decide +kernel)

theorem complete_dot_03_33 :
    (∑ k, IntegerResidualGenerated.H0.cnum 3 k * IntegerResidualGenerated.H0.cnum 33 k) = (-70623365179080) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 3 33
    fullFactorRow03 fullFactorRow33 full_factor_row03_query full_factor_row33_query).trans
    (by decide +kernel)

theorem full_entry_03_33 :
    IntegerResidualGenerated.H0.EntryIdentity 3 33 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 3 33
    (-135399175439062260) 10905635095080 (-70623365179080)
    (full_gram_row03_query 33) (full_residual_row03_query 33)
    complete_dot_03_33 (by decide +kernel)

theorem complete_dot_03_34 :
    (∑ k, IntegerResidualGenerated.H0.cnum 3 k * IntegerResidualGenerated.H0.cnum 34 k) = (-94683521097870) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 3 34
    fullFactorRow03 fullFactorRow34 full_factor_row03_query full_factor_row34_query).trans
    (by decide +kernel)

theorem full_entry_03_34 :
    IntegerResidualGenerated.H0.EntryIdentity 3 34 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 3 34
    (-181527332438635040) 8893722421870 (-94683521097870)
    (full_gram_row03_query 34) (full_residual_row03_query 34)
    complete_dot_03_34 (by decide +kernel)

theorem complete_dot_03_35 :
    (∑ k, IntegerResidualGenerated.H0.cnum 3 k * IntegerResidualGenerated.H0.cnum 35 k) = (-94683521097870) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 3 35
    fullFactorRow03 fullFactorRow35 full_factor_row03_query full_factor_row35_query).trans
    (by decide +kernel)

theorem full_entry_03_35 :
    IntegerResidualGenerated.H0.EntryIdentity 3 35 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 3 35
    (-181527332438635040) 8893722421870 (-94683521097870)
    (full_gram_row03_query 35) (full_residual_row03_query 35)
    complete_dot_03_35 (by decide +kernel)

theorem complete_dot_03_36 :
    (∑ k, IntegerResidualGenerated.H0.cnum 3 k * IntegerResidualGenerated.H0.cnum 36 k) = (-94683521097870) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 3 36
    fullFactorRow03 fullFactorRow36 full_factor_row03_query full_factor_row36_query).trans
    (by decide +kernel)

theorem full_entry_03_36 :
    IntegerResidualGenerated.H0.EntryIdentity 3 36 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 3 36
    (-181527332438635040) 8893722421870 (-94683521097870)
    (full_gram_row03_query 36) (full_residual_row03_query 36)
    complete_dot_03_36 (by decide +kernel)

theorem complete_dot_03_37 :
    (∑ k, IntegerResidualGenerated.H0.cnum 3 k * IntegerResidualGenerated.H0.cnum 37 k) = 112481454970102 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 3 37
    fullFactorRow03 fullFactorRow37 full_factor_row03_query full_factor_row37_query).trans
    (by decide +kernel)

theorem full_entry_03_37 :
    IntegerResidualGenerated.H0.EntryIdentity 3 37 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 3 37
    215649548603409804 (-9346724720502) 112481454970102
    (full_gram_row03_query 37) (full_residual_row03_query 37)
    complete_dot_03_37 (by decide +kernel)

theorem complete_dot_03_38 :
    (∑ k, IntegerResidualGenerated.H0.cnum 3 k * IntegerResidualGenerated.H0.cnum 38 k) = 18031315313706 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 3 38
    fullFactorRow03 fullFactorRow38 full_factor_row03_query full_factor_row38_query).trans
    (by decide +kernel)

theorem full_entry_03_38 :
    IntegerResidualGenerated.H0.EntryIdentity 3 38 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 3 38
    34569671460686817 15709934360094 18031315313706
    (full_gram_row03_query 38) (full_residual_row03_query 38)
    complete_dot_03_38 (by decide +kernel)

theorem complete_dot_03_39 :
    (∑ k, IntegerResidualGenerated.H0.cnum 3 k * IntegerResidualGenerated.H0.cnum 39 k) = 18031315509974 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 3 39
    fullFactorRow03 fullFactorRow39 full_factor_row03_query full_factor_row39_query).trans
    (by decide +kernel)

theorem full_entry_03_39 :
    IntegerResidualGenerated.H0.EntryIdentity 3 39 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 3 39
    34569671460686817 15333649154226 18031315509974
    (full_gram_row03_query 39) (full_residual_row03_query 39)
    complete_dot_03_39 (by decide +kernel)

theorem complete_dot_03_40 :
    (∑ k, IntegerResidualGenerated.H0.cnum 3 k * IntegerResidualGenerated.H0.cnum 40 k) = (-70623365179080) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 3 40
    fullFactorRow03 fullFactorRow40 full_factor_row03_query full_factor_row40_query).trans
    (by decide +kernel)

theorem full_entry_03_40 :
    IntegerResidualGenerated.H0.EntryIdentity 3 40 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 3 40
    (-135399175439062260) 10905635095080 (-70623365179080)
    (full_gram_row03_query 40) (full_residual_row03_query 40)
    complete_dot_03_40 (by decide +kernel)

theorem complete_dot_03_41 :
    (∑ k, IntegerResidualGenerated.H0.cnum 3 k * IntegerResidualGenerated.H0.cnum 41 k) = (-94683521097870) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 3 41
    fullFactorRow03 fullFactorRow41 full_factor_row03_query full_factor_row41_query).trans
    (by decide +kernel)

theorem full_entry_03_41 :
    IntegerResidualGenerated.H0.EntryIdentity 3 41 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 3 41
    (-181527332438635040) 8893722421870 (-94683521097870)
    (full_gram_row03_query 41) (full_residual_row03_query 41)
    complete_dot_03_41 (by decide +kernel)

theorem complete_dot_03_42 :
    (∑ k, IntegerResidualGenerated.H0.cnum 3 k * IntegerResidualGenerated.H0.cnum 42 k) = (-94683521097870) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 3 42
    fullFactorRow03 fullFactorRow42 full_factor_row03_query full_factor_row42_query).trans
    (by decide +kernel)

theorem full_entry_03_42 :
    IntegerResidualGenerated.H0.EntryIdentity 3 42 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 3 42
    (-181527332438635040) 8893722421870 (-94683521097870)
    (full_gram_row03_query 42) (full_residual_row03_query 42)
    complete_dot_03_42 (by decide +kernel)

theorem complete_dot_03_43 :
    (∑ k, IntegerResidualGenerated.H0.cnum 3 k * IntegerResidualGenerated.H0.cnum 43 k) = (-94683521097870) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 3 43
    fullFactorRow03 fullFactorRow43 full_factor_row03_query full_factor_row43_query).trans
    (by decide +kernel)

theorem full_entry_03_43 :
    IntegerResidualGenerated.H0.EntryIdentity 3 43 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 3 43
    (-181527332438635040) 8893722421870 (-94683521097870)
    (full_gram_row03_query 43) (full_residual_row03_query 43)
    complete_dot_03_43 (by decide +kernel)

theorem complete_dot_03_44 :
    (∑ k, IntegerResidualGenerated.H0.cnum 3 k * IntegerResidualGenerated.H0.cnum 44 k) = (-94683521097870) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 3 44
    fullFactorRow03 fullFactorRow44 full_factor_row03_query full_factor_row44_query).trans
    (by decide +kernel)

theorem full_entry_03_44 :
    IntegerResidualGenerated.H0.EntryIdentity 3 44 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 3 44
    (-181527332438635040) 8893722421870 (-94683521097870)
    (full_gram_row03_query 44) (full_residual_row03_query 44)
    complete_dot_03_44 (by decide +kernel)

theorem complete_dot_03_45 :
    (∑ k, IntegerResidualGenerated.H0.cnum 3 k * IntegerResidualGenerated.H0.cnum 45 k) = (-94683521097870) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 3 45
    fullFactorRow03 fullFactorRow45 full_factor_row03_query full_factor_row45_query).trans
    (by decide +kernel)

theorem full_entry_03_45 :
    IntegerResidualGenerated.H0.EntryIdentity 3 45 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 3 45
    (-181527332438635040) 8893722421870 (-94683521097870)
    (full_gram_row03_query 45) (full_residual_row03_query 45)
    complete_dot_03_45 (by decide +kernel)

theorem complete_dot_03_46 :
    (∑ k, IntegerResidualGenerated.H0.cnum 3 k * IntegerResidualGenerated.H0.cnum 46 k) = (-94683521097870) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 3 46
    fullFactorRow03 fullFactorRow46 full_factor_row03_query full_factor_row46_query).trans
    (by decide +kernel)

theorem full_entry_03_46 :
    IntegerResidualGenerated.H0.EntryIdentity 3 46 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 3 46
    (-181527332438635040) 8893722421870 (-94683521097870)
    (full_gram_row03_query 46) (full_residual_row03_query 46)
    complete_dot_03_46 (by decide +kernel)

theorem complete_dot_03_47 :
    (∑ k, IntegerResidualGenerated.H0.cnum 3 k * IntegerResidualGenerated.H0.cnum 47 k) = 112481454970102 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 3 47
    fullFactorRow03 fullFactorRow47 full_factor_row03_query full_factor_row47_query).trans
    (by decide +kernel)

theorem full_entry_03_47 :
    IntegerResidualGenerated.H0.EntryIdentity 3 47 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 3 47
    215649548603409804 (-9346724720502) 112481454970102
    (full_gram_row03_query 47) (full_residual_row03_query 47)
    complete_dot_03_47 (by decide +kernel)

theorem complete_dot_03_48 :
    (∑ k, IntegerResidualGenerated.H0.cnum 3 k * IntegerResidualGenerated.H0.cnum 48 k) = 18031315313706 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 3 48
    fullFactorRow03 fullFactorRow48 full_factor_row03_query full_factor_row48_query).trans
    (by decide +kernel)

theorem full_entry_03_48 :
    IntegerResidualGenerated.H0.EntryIdentity 3 48 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 3 48
    34569671460686817 15709934360094 18031315313706
    (full_gram_row03_query 48) (full_residual_row03_query 48)
    complete_dot_03_48 (by decide +kernel)

theorem complete_dot_03_49 :
    (∑ k, IntegerResidualGenerated.H0.cnum 3 k * IntegerResidualGenerated.H0.cnum 49 k) = 18031315509974 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 3 49
    fullFactorRow03 fullFactorRow49 full_factor_row03_query full_factor_row49_query).trans
    (by decide +kernel)

theorem full_entry_03_49 :
    IntegerResidualGenerated.H0.EntryIdentity 3 49 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 3 49
    34569671460686817 15333649154226 18031315509974
    (full_gram_row03_query 49) (full_residual_row03_query 49)
    complete_dot_03_49 (by decide +kernel)

theorem complete_dot_03_50 :
    (∑ k, IntegerResidualGenerated.H0.cnum 3 k * IntegerResidualGenerated.H0.cnum 50 k) = (-70623365179080) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 3 50
    fullFactorRow03 fullFactorRow50 full_factor_row03_query full_factor_row50_query).trans
    (by decide +kernel)

theorem full_entry_03_50 :
    IntegerResidualGenerated.H0.EntryIdentity 3 50 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 3 50
    (-135399175439062260) 10905635095080 (-70623365179080)
    (full_gram_row03_query 50) (full_residual_row03_query 50)
    complete_dot_03_50 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_03_27 :
    (∑ k, IntegerResidualGenerated.K0.cnum 3 k * IntegerResidualGenerated.K0.cnum 27 k) = (-88279389040244) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 3 27
    fullFactorRow03 fullFactorRow27 full_factor_row03_query full_factor_row27_query).trans
    (by decide +kernel)

theorem full_entry_03_27 :
    IntegerResidualGenerated.K0.EntryIdentity 3 27 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 3 27
    (-637357154710120020) (-5260870475388) (-88279389040244)
    (full_gram_row03_query 27) (full_residual_row03_query 27)
    complete_dot_03_27 (by decide +kernel)

theorem complete_dot_03_28 :
    (∑ k, IntegerResidualGenerated.K0.cnum 3 k * IntegerResidualGenerated.K0.cnum 28 k) = (-88279389040244) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 3 28
    fullFactorRow03 fullFactorRow28 full_factor_row03_query full_factor_row28_query).trans
    (by decide +kernel)

theorem full_entry_03_28 :
    IntegerResidualGenerated.K0.EntryIdentity 3 28 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 3 28
    (-637357154710120020) (-5260870475388) (-88279389040244)
    (full_gram_row03_query 28) (full_residual_row03_query 28)
    complete_dot_03_28 (by decide +kernel)

theorem complete_dot_03_29 :
    (∑ k, IntegerResidualGenerated.K0.cnum 3 k * IntegerResidualGenerated.K0.cnum 29 k) = (-88279389040244) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 3 29
    fullFactorRow03 fullFactorRow29 full_factor_row03_query full_factor_row29_query).trans
    (by decide +kernel)

theorem full_entry_03_29 :
    IntegerResidualGenerated.K0.EntryIdentity 3 29 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 3 29
    (-637357154710120020) (-5260870475388) (-88279389040244)
    (full_gram_row03_query 29) (full_residual_row03_query 29)
    complete_dot_03_29 (by decide +kernel)

theorem complete_dot_03_30 :
    (∑ k, IntegerResidualGenerated.K0.cnum 3 k * IntegerResidualGenerated.K0.cnum 30 k) = 197798651550139 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 3 30
    fullFactorRow03 fullFactorRow30 full_factor_row03_query full_factor_row30_query).trans
    (by decide +kernel)

theorem full_entry_03_30 :
    IntegerResidualGenerated.K0.EntryIdentity 3 30 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 3 30
    1428061476628975320 112730873621553 197798651550139
    (full_gram_row03_query 30) (full_residual_row03_query 30)
    complete_dot_03_30 (by decide +kernel)

theorem complete_dot_03_31 :
    (∑ k, IntegerResidualGenerated.K0.cnum 3 k * IntegerResidualGenerated.K0.cnum 31 k) = (-65128776874184) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 3 31
    fullFactorRow03 fullFactorRow31 full_factor_row03_query full_factor_row31_query).trans
    (by decide +kernel)

theorem full_entry_03_31 :
    IntegerResidualGenerated.K0.EntryIdentity 3 31 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 3 31
    (-470215009082123910) (-24282865869768) (-65128776874184)
    (full_gram_row03_query 31) (full_residual_row03_query 31)
    complete_dot_03_31 (by decide +kernel)

theorem complete_dot_03_32 :
    (∑ k, IntegerResidualGenerated.K0.cnum 3 k * IntegerResidualGenerated.K0.cnum 32 k) = (-65128776558266) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 3 32
    fullFactorRow03 fullFactorRow32 full_factor_row03_query full_factor_row32_query).trans
    (by decide +kernel)

theorem full_entry_03_32 :
    IntegerResidualGenerated.K0.EntryIdentity 3 32 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 3 32
    (-470215009082123910) (-26563722116382) (-65128776558266)
    (full_gram_row03_query 32) (full_residual_row03_query 32)
    complete_dot_03_32 (by decide +kernel)

theorem complete_dot_03_33 :
    (∑ k, IntegerResidualGenerated.K0.cnum 3 k * IntegerResidualGenerated.K0.cnum 33 k) = (-112905097398928) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 3 33
    fullFactorRow03 fullFactorRow33 full_factor_row03_query full_factor_row33_query).trans
    (by decide +kernel)

theorem full_entry_03_33 :
    IntegerResidualGenerated.K0.EntryIdentity 3 33 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 3 33
    (-815149241816210840) (-68053060236656) (-112905097398928)
    (full_gram_row03_query 33) (full_residual_row03_query 33)
    complete_dot_03_33 (by decide +kernel)

theorem complete_dot_03_34 :
    (∑ k, IntegerResidualGenerated.K0.cnum 3 k * IntegerResidualGenerated.K0.cnum 34 k) = (-88279389040244) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 3 34
    fullFactorRow03 fullFactorRow34 full_factor_row03_query full_factor_row34_query).trans
    (by decide +kernel)

theorem full_entry_03_34 :
    IntegerResidualGenerated.K0.EntryIdentity 3 34 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 3 34
    (-637357154710120020) (-5260870475388) (-88279389040244)
    (full_gram_row03_query 34) (full_residual_row03_query 34)
    complete_dot_03_34 (by decide +kernel)

theorem complete_dot_03_35 :
    (∑ k, IntegerResidualGenerated.K0.cnum 3 k * IntegerResidualGenerated.K0.cnum 35 k) = (-88279389040244) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 3 35
    fullFactorRow03 fullFactorRow35 full_factor_row03_query full_factor_row35_query).trans
    (by decide +kernel)

theorem full_entry_03_35 :
    IntegerResidualGenerated.K0.EntryIdentity 3 35 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 3 35
    (-637357154710120020) (-5260870475388) (-88279389040244)
    (full_gram_row03_query 35) (full_residual_row03_query 35)
    complete_dot_03_35 (by decide +kernel)

theorem complete_dot_03_36 :
    (∑ k, IntegerResidualGenerated.K0.cnum 3 k * IntegerResidualGenerated.K0.cnum 36 k) = (-88279389040244) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 3 36
    fullFactorRow03 fullFactorRow36 full_factor_row03_query full_factor_row36_query).trans
    (by decide +kernel)

theorem full_entry_03_36 :
    IntegerResidualGenerated.K0.EntryIdentity 3 36 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 3 36
    (-637357154710120020) (-5260870475388) (-88279389040244)
    (full_gram_row03_query 36) (full_residual_row03_query 36)
    complete_dot_03_36 (by decide +kernel)

theorem complete_dot_03_37 :
    (∑ k, IntegerResidualGenerated.K0.cnum 3 k * IntegerResidualGenerated.K0.cnum 37 k) = 197798651550139 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 3 37
    fullFactorRow03 fullFactorRow37 full_factor_row03_query full_factor_row37_query).trans
    (by decide +kernel)

theorem full_entry_03_37 :
    IntegerResidualGenerated.K0.EntryIdentity 3 37 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 3 37
    1428061476628975320 112730873621553 197798651550139
    (full_gram_row03_query 37) (full_residual_row03_query 37)
    complete_dot_03_37 (by decide +kernel)

theorem complete_dot_03_38 :
    (∑ k, IntegerResidualGenerated.K0.cnum 3 k * IntegerResidualGenerated.K0.cnum 38 k) = (-65128776874184) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 3 38
    fullFactorRow03 fullFactorRow38 full_factor_row03_query full_factor_row38_query).trans
    (by decide +kernel)

theorem full_entry_03_38 :
    IntegerResidualGenerated.K0.EntryIdentity 3 38 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 3 38
    (-470215009082123910) (-24282865869768) (-65128776874184)
    (full_gram_row03_query 38) (full_residual_row03_query 38)
    complete_dot_03_38 (by decide +kernel)

theorem complete_dot_03_39 :
    (∑ k, IntegerResidualGenerated.K0.cnum 3 k * IntegerResidualGenerated.K0.cnum 39 k) = (-65128776558266) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 3 39
    fullFactorRow03 fullFactorRow39 full_factor_row03_query full_factor_row39_query).trans
    (by decide +kernel)

theorem full_entry_03_39 :
    IntegerResidualGenerated.K0.EntryIdentity 3 39 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 3 39
    (-470215009082123910) (-26563722116382) (-65128776558266)
    (full_gram_row03_query 39) (full_residual_row03_query 39)
    complete_dot_03_39 (by decide +kernel)

theorem complete_dot_03_40 :
    (∑ k, IntegerResidualGenerated.K0.cnum 3 k * IntegerResidualGenerated.K0.cnum 40 k) = (-112905097398928) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 3 40
    fullFactorRow03 fullFactorRow40 full_factor_row03_query full_factor_row40_query).trans
    (by decide +kernel)

theorem full_entry_03_40 :
    IntegerResidualGenerated.K0.EntryIdentity 3 40 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 3 40
    (-815149241816210840) (-68053060236656) (-112905097398928)
    (full_gram_row03_query 40) (full_residual_row03_query 40)
    complete_dot_03_40 (by decide +kernel)

theorem complete_dot_03_41 :
    (∑ k, IntegerResidualGenerated.K0.cnum 3 k * IntegerResidualGenerated.K0.cnum 41 k) = (-88279389040244) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 3 41
    fullFactorRow03 fullFactorRow41 full_factor_row03_query full_factor_row41_query).trans
    (by decide +kernel)

theorem full_entry_03_41 :
    IntegerResidualGenerated.K0.EntryIdentity 3 41 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 3 41
    (-637357154710120020) (-5260870475388) (-88279389040244)
    (full_gram_row03_query 41) (full_residual_row03_query 41)
    complete_dot_03_41 (by decide +kernel)

theorem complete_dot_03_42 :
    (∑ k, IntegerResidualGenerated.K0.cnum 3 k * IntegerResidualGenerated.K0.cnum 42 k) = (-88279389040244) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 3 42
    fullFactorRow03 fullFactorRow42 full_factor_row03_query full_factor_row42_query).trans
    (by decide +kernel)

theorem full_entry_03_42 :
    IntegerResidualGenerated.K0.EntryIdentity 3 42 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 3 42
    (-637357154710120020) (-5260870475388) (-88279389040244)
    (full_gram_row03_query 42) (full_residual_row03_query 42)
    complete_dot_03_42 (by decide +kernel)

theorem complete_dot_03_43 :
    (∑ k, IntegerResidualGenerated.K0.cnum 3 k * IntegerResidualGenerated.K0.cnum 43 k) = (-88279389040244) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 3 43
    fullFactorRow03 fullFactorRow43 full_factor_row03_query full_factor_row43_query).trans
    (by decide +kernel)

theorem full_entry_03_43 :
    IntegerResidualGenerated.K0.EntryIdentity 3 43 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 3 43
    (-637357154710120020) (-5260870475388) (-88279389040244)
    (full_gram_row03_query 43) (full_residual_row03_query 43)
    complete_dot_03_43 (by decide +kernel)

theorem complete_dot_03_44 :
    (∑ k, IntegerResidualGenerated.K0.cnum 3 k * IntegerResidualGenerated.K0.cnum 44 k) = (-88279389040244) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 3 44
    fullFactorRow03 fullFactorRow44 full_factor_row03_query full_factor_row44_query).trans
    (by decide +kernel)

theorem full_entry_03_44 :
    IntegerResidualGenerated.K0.EntryIdentity 3 44 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 3 44
    (-637357154710120020) (-5260870475388) (-88279389040244)
    (full_gram_row03_query 44) (full_residual_row03_query 44)
    complete_dot_03_44 (by decide +kernel)

theorem complete_dot_03_45 :
    (∑ k, IntegerResidualGenerated.K0.cnum 3 k * IntegerResidualGenerated.K0.cnum 45 k) = (-88279389040244) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 3 45
    fullFactorRow03 fullFactorRow45 full_factor_row03_query full_factor_row45_query).trans
    (by decide +kernel)

theorem full_entry_03_45 :
    IntegerResidualGenerated.K0.EntryIdentity 3 45 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 3 45
    (-637357154710120020) (-5260870475388) (-88279389040244)
    (full_gram_row03_query 45) (full_residual_row03_query 45)
    complete_dot_03_45 (by decide +kernel)

theorem complete_dot_03_46 :
    (∑ k, IntegerResidualGenerated.K0.cnum 3 k * IntegerResidualGenerated.K0.cnum 46 k) = (-88279389040244) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 3 46
    fullFactorRow03 fullFactorRow46 full_factor_row03_query full_factor_row46_query).trans
    (by decide +kernel)

theorem full_entry_03_46 :
    IntegerResidualGenerated.K0.EntryIdentity 3 46 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 3 46
    (-637357154710120020) (-5260870475388) (-88279389040244)
    (full_gram_row03_query 46) (full_residual_row03_query 46)
    complete_dot_03_46 (by decide +kernel)

theorem complete_dot_03_47 :
    (∑ k, IntegerResidualGenerated.K0.cnum 3 k * IntegerResidualGenerated.K0.cnum 47 k) = 197798651550139 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 3 47
    fullFactorRow03 fullFactorRow47 full_factor_row03_query full_factor_row47_query).trans
    (by decide +kernel)

theorem full_entry_03_47 :
    IntegerResidualGenerated.K0.EntryIdentity 3 47 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 3 47
    1428061476628975320 112730873621553 197798651550139
    (full_gram_row03_query 47) (full_residual_row03_query 47)
    complete_dot_03_47 (by decide +kernel)

theorem complete_dot_03_48 :
    (∑ k, IntegerResidualGenerated.K0.cnum 3 k * IntegerResidualGenerated.K0.cnum 48 k) = (-65128776874184) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 3 48
    fullFactorRow03 fullFactorRow48 full_factor_row03_query full_factor_row48_query).trans
    (by decide +kernel)

theorem full_entry_03_48 :
    IntegerResidualGenerated.K0.EntryIdentity 3 48 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 3 48
    (-470215009082123910) (-24282865869768) (-65128776874184)
    (full_gram_row03_query 48) (full_residual_row03_query 48)
    complete_dot_03_48 (by decide +kernel)

theorem complete_dot_03_49 :
    (∑ k, IntegerResidualGenerated.K0.cnum 3 k * IntegerResidualGenerated.K0.cnum 49 k) = (-65128776558266) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 3 49
    fullFactorRow03 fullFactorRow49 full_factor_row03_query full_factor_row49_query).trans
    (by decide +kernel)

theorem full_entry_03_49 :
    IntegerResidualGenerated.K0.EntryIdentity 3 49 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 3 49
    (-470215009082123910) (-26563722116382) (-65128776558266)
    (full_gram_row03_query 49) (full_residual_row03_query 49)
    complete_dot_03_49 (by decide +kernel)

theorem complete_dot_03_50 :
    (∑ k, IntegerResidualGenerated.K0.cnum 3 k * IntegerResidualGenerated.K0.cnum 50 k) = (-112905097398928) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 3 50
    fullFactorRow03 fullFactorRow50 full_factor_row03_query full_factor_row50_query).trans
    (by decide +kernel)

theorem full_entry_03_50 :
    IntegerResidualGenerated.K0.EntryIdentity 3 50 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 3 50
    (-815149241816210840) (-68053060236656) (-112905097398928)
    (full_gram_row03_query 50) (full_residual_row03_query 50)
    complete_dot_03_50 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
