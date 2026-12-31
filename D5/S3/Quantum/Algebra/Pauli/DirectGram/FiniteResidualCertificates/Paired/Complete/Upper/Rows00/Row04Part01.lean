/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows00/Row04Part01
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows00/Row04Part01.PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.complete_dot_04_28
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row04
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row51
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Gram.Row04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Residual.Row04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Pilot

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_dot_04_28 :
    (∑ k, IntegerResidualGenerated.H0.cnum 4 k * IntegerResidualGenerated.H0.cnum 28 k) = 18031311307165 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 4 28
    fullFactorRow04 fullFactorRow28 full_factor_row04_query full_factor_row28_query).trans
    (by decide +kernel)

theorem full_entry_04_28 :
    IntegerResidualGenerated.H0.EntryIdentity 4 28 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 4 28
    34569671460686817 23391278771835 18031311307165
    (full_gram_row04_query 28) (full_residual_row04_query 28)
    complete_dot_04_28 (by decide +kernel)

theorem complete_dot_04_29 :
    (∑ k, IntegerResidualGenerated.H0.cnum 4 k * IntegerResidualGenerated.H0.cnum 29 k) = 18031311307165 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 4 29
    fullFactorRow04 fullFactorRow29 full_factor_row04_query full_factor_row29_query).trans
    (by decide +kernel)

theorem full_entry_04_29 :
    IntegerResidualGenerated.H0.EntryIdentity 4 29 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 4 29
    34569671460686817 23391278771835 18031311307165
    (full_gram_row04_query 29) (full_residual_row04_query 29)
    complete_dot_04_29 (by decide +kernel)

theorem complete_dot_04_30 :
    (∑ k, IntegerResidualGenerated.H0.cnum 4 k * IntegerResidualGenerated.H0.cnum 30 k) = 112481454020272 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 4 30
    fullFactorRow04 fullFactorRow30 full_factor_row04_query full_factor_row30_query).trans
    (by decide +kernel)

theorem full_entry_04_30 :
    IntegerResidualGenerated.H0.EntryIdentity 4 30 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 4 30
    215649548603409804 (-7525709694672) 112481454020272
    (full_gram_row04_query 30) (full_residual_row04_query 30)
    complete_dot_04_30 (by decide +kernel)

theorem complete_dot_04_31 :
    (∑ k, IntegerResidualGenerated.H0.cnum 4 k * IntegerResidualGenerated.H0.cnum 31 k) = (-94683513916217) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 4 31
    fullFactorRow04 fullFactorRow31 full_factor_row04_query full_factor_row31_query).trans
    (by decide +kernel)

theorem full_entry_04_31 :
    IntegerResidualGenerated.H0.EntryIdentity 4 31 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 4 31
    (-181527332438635040) (-4874949891383) (-94683513916217)
    (full_gram_row04_query 31) (full_residual_row04_query 31)
    complete_dot_04_31 (by decide +kernel)

theorem complete_dot_04_32 :
    (∑ k, IntegerResidualGenerated.H0.cnum 4 k * IntegerResidualGenerated.H0.cnum 32 k) = (-94683510601174) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 4 32
    fullFactorRow04 fullFactorRow32 full_factor_row04_query full_factor_row32_query).trans
    (by decide +kernel)

theorem full_entry_04_32 :
    IntegerResidualGenerated.H0.EntryIdentity 4 32 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 4 32
    (-181527332438635040) (-11230553646026) (-94683510601174)
    (full_gram_row04_query 32) (full_residual_row04_query 32)
    complete_dot_04_32 (by decide +kernel)

theorem complete_dot_04_33 :
    (∑ k, IntegerResidualGenerated.H0.cnum 4 k * IntegerResidualGenerated.H0.cnum 33 k) = (-94683513804921) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 4 33
    fullFactorRow04 fullFactorRow33 full_factor_row04_query full_factor_row33_query).trans
    (by decide +kernel)

theorem full_entry_04_33 :
    IntegerResidualGenerated.H0.EntryIdentity 4 33 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 4 33
    (-181527332438635040) (-5088326693879) (-94683513804921)
    (full_gram_row04_query 33) (full_residual_row04_query 33)
    complete_dot_04_33 (by decide +kernel)

theorem complete_dot_04_34 :
    (∑ k, IntegerResidualGenerated.H0.cnum 4 k * IntegerResidualGenerated.H0.cnum 34 k) = (-70623368227951) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 4 34
    fullFactorRow04 fullFactorRow34 full_factor_row04_query full_factor_row34_query).trans
    (by decide +kernel)

theorem full_entry_04_34 :
    IntegerResidualGenerated.H0.EntryIdentity 4 34 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 4 34
    (-135399175439062260) 16750933625151 (-70623368227951)
    (full_gram_row04_query 34) (full_residual_row04_query 34)
    complete_dot_04_34 (by decide +kernel)

theorem complete_dot_04_35 :
    (∑ k, IntegerResidualGenerated.H0.cnum 4 k * IntegerResidualGenerated.H0.cnum 35 k) = 18031311307165 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 4 35
    fullFactorRow04 fullFactorRow35 full_factor_row04_query full_factor_row35_query).trans
    (by decide +kernel)

theorem full_entry_04_35 :
    IntegerResidualGenerated.H0.EntryIdentity 4 35 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 4 35
    34569671460686817 23391278771835 18031311307165
    (full_gram_row04_query 35) (full_residual_row04_query 35)
    complete_dot_04_35 (by decide +kernel)

theorem complete_dot_04_36 :
    (∑ k, IntegerResidualGenerated.H0.cnum 4 k * IntegerResidualGenerated.H0.cnum 36 k) = 18031311307165 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 4 36
    fullFactorRow04 fullFactorRow36 full_factor_row04_query full_factor_row36_query).trans
    (by decide +kernel)

theorem full_entry_04_36 :
    IntegerResidualGenerated.H0.EntryIdentity 4 36 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 4 36
    34569671460686817 23391278771835 18031311307165
    (full_gram_row04_query 36) (full_residual_row04_query 36)
    complete_dot_04_36 (by decide +kernel)

theorem complete_dot_04_37 :
    (∑ k, IntegerResidualGenerated.H0.cnum 4 k * IntegerResidualGenerated.H0.cnum 37 k) = 112481454020272 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 4 37
    fullFactorRow04 fullFactorRow37 full_factor_row04_query full_factor_row37_query).trans
    (by decide +kernel)

theorem full_entry_04_37 :
    IntegerResidualGenerated.H0.EntryIdentity 4 37 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 4 37
    215649548603409804 (-7525709694672) 112481454020272
    (full_gram_row04_query 37) (full_residual_row04_query 37)
    complete_dot_04_37 (by decide +kernel)

theorem complete_dot_04_38 :
    (∑ k, IntegerResidualGenerated.H0.cnum 4 k * IntegerResidualGenerated.H0.cnum 38 k) = (-94683513916217) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 4 38
    fullFactorRow04 fullFactorRow38 full_factor_row04_query full_factor_row38_query).trans
    (by decide +kernel)

theorem full_entry_04_38 :
    IntegerResidualGenerated.H0.EntryIdentity 4 38 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 4 38
    (-181527332438635040) (-4874949891383) (-94683513916217)
    (full_gram_row04_query 38) (full_residual_row04_query 38)
    complete_dot_04_38 (by decide +kernel)

theorem complete_dot_04_39 :
    (∑ k, IntegerResidualGenerated.H0.cnum 4 k * IntegerResidualGenerated.H0.cnum 39 k) = (-94683510601174) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 4 39
    fullFactorRow04 fullFactorRow39 full_factor_row04_query full_factor_row39_query).trans
    (by decide +kernel)

theorem full_entry_04_39 :
    IntegerResidualGenerated.H0.EntryIdentity 4 39 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 4 39
    (-181527332438635040) (-11230553646026) (-94683510601174)
    (full_gram_row04_query 39) (full_residual_row04_query 39)
    complete_dot_04_39 (by decide +kernel)

theorem complete_dot_04_40 :
    (∑ k, IntegerResidualGenerated.H0.cnum 4 k * IntegerResidualGenerated.H0.cnum 40 k) = (-94683513804921) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 4 40
    fullFactorRow04 fullFactorRow40 full_factor_row04_query full_factor_row40_query).trans
    (by decide +kernel)

theorem full_entry_04_40 :
    IntegerResidualGenerated.H0.EntryIdentity 4 40 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 4 40
    (-181527332438635040) (-5088326693879) (-94683513804921)
    (full_gram_row04_query 40) (full_residual_row04_query 40)
    complete_dot_04_40 (by decide +kernel)

theorem complete_dot_04_41 :
    (∑ k, IntegerResidualGenerated.H0.cnum 4 k * IntegerResidualGenerated.H0.cnum 41 k) = (-70623368227951) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 4 41
    fullFactorRow04 fullFactorRow41 full_factor_row04_query full_factor_row41_query).trans
    (by decide +kernel)

theorem full_entry_04_41 :
    IntegerResidualGenerated.H0.EntryIdentity 4 41 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 4 41
    (-135399175439062260) 16750933625151 (-70623368227951)
    (full_gram_row04_query 41) (full_residual_row04_query 41)
    complete_dot_04_41 (by decide +kernel)

theorem complete_dot_04_42 :
    (∑ k, IntegerResidualGenerated.H0.cnum 4 k * IntegerResidualGenerated.H0.cnum 42 k) = 18031311307165 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 4 42
    fullFactorRow04 fullFactorRow42 full_factor_row04_query full_factor_row42_query).trans
    (by decide +kernel)

theorem full_entry_04_42 :
    IntegerResidualGenerated.H0.EntryIdentity 4 42 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 4 42
    34569671460686817 23391278771835 18031311307165
    (full_gram_row04_query 42) (full_residual_row04_query 42)
    complete_dot_04_42 (by decide +kernel)

theorem complete_dot_04_43 :
    (∑ k, IntegerResidualGenerated.H0.cnum 4 k * IntegerResidualGenerated.H0.cnum 43 k) = 18031311307165 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 4 43
    fullFactorRow04 fullFactorRow43 full_factor_row04_query full_factor_row43_query).trans
    (by decide +kernel)

theorem full_entry_04_43 :
    IntegerResidualGenerated.H0.EntryIdentity 4 43 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 4 43
    34569671460686817 23391278771835 18031311307165
    (full_gram_row04_query 43) (full_residual_row04_query 43)
    complete_dot_04_43 (by decide +kernel)

theorem complete_dot_04_44 :
    (∑ k, IntegerResidualGenerated.H0.cnum 4 k * IntegerResidualGenerated.H0.cnum 44 k) = (-94683520428599) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 4 44
    fullFactorRow04 fullFactorRow44 full_factor_row04_query full_factor_row44_query).trans
    (by decide +kernel)

theorem full_entry_04_44 :
    IntegerResidualGenerated.H0.EntryIdentity 4 44 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 4 44
    (-181527332438635040) 7610595391399 (-94683520428599)
    (full_gram_row04_query 44) (full_residual_row04_query 44)
    complete_dot_04_44 (by decide +kernel)

theorem complete_dot_04_45 :
    (∑ k, IntegerResidualGenerated.H0.cnum 4 k * IntegerResidualGenerated.H0.cnum 45 k) = (-94683520428599) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 4 45
    fullFactorRow04 fullFactorRow45 full_factor_row04_query full_factor_row45_query).trans
    (by decide +kernel)

theorem full_entry_04_45 :
    IntegerResidualGenerated.H0.EntryIdentity 4 45 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 4 45
    (-181527332438635040) 7610595391399 (-94683520428599)
    (full_gram_row04_query 45) (full_residual_row04_query 45)
    complete_dot_04_45 (by decide +kernel)

theorem complete_dot_04_46 :
    (∑ k, IntegerResidualGenerated.H0.cnum 4 k * IntegerResidualGenerated.H0.cnum 46 k) = (-94683520428599) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 4 46
    fullFactorRow04 fullFactorRow46 full_factor_row04_query full_factor_row46_query).trans
    (by decide +kernel)

theorem full_entry_04_46 :
    IntegerResidualGenerated.H0.EntryIdentity 4 46 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 4 46
    (-181527332438635040) 7610595391399 (-94683520428599)
    (full_gram_row04_query 46) (full_residual_row04_query 46)
    complete_dot_04_46 (by decide +kernel)

theorem complete_dot_04_47 :
    (∑ k, IntegerResidualGenerated.H0.cnum 4 k * IntegerResidualGenerated.H0.cnum 47 k) = 112481454020272 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 4 47
    fullFactorRow04 fullFactorRow47 full_factor_row04_query full_factor_row47_query).trans
    (by decide +kernel)

theorem full_entry_04_47 :
    IntegerResidualGenerated.H0.EntryIdentity 4 47 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 4 47
    215649548603409804 (-7525709694672) 112481454020272
    (full_gram_row04_query 47) (full_residual_row04_query 47)
    complete_dot_04_47 (by decide +kernel)

theorem complete_dot_04_48 :
    (∑ k, IntegerResidualGenerated.H0.cnum 4 k * IntegerResidualGenerated.H0.cnum 48 k) = (-94683513916217) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 4 48
    fullFactorRow04 fullFactorRow48 full_factor_row04_query full_factor_row48_query).trans
    (by decide +kernel)

theorem full_entry_04_48 :
    IntegerResidualGenerated.H0.EntryIdentity 4 48 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 4 48
    (-181527332438635040) (-4874949891383) (-94683513916217)
    (full_gram_row04_query 48) (full_residual_row04_query 48)
    complete_dot_04_48 (by decide +kernel)

theorem complete_dot_04_49 :
    (∑ k, IntegerResidualGenerated.H0.cnum 4 k * IntegerResidualGenerated.H0.cnum 49 k) = (-94683510601174) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 4 49
    fullFactorRow04 fullFactorRow49 full_factor_row04_query full_factor_row49_query).trans
    (by decide +kernel)

theorem full_entry_04_49 :
    IntegerResidualGenerated.H0.EntryIdentity 4 49 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 4 49
    (-181527332438635040) (-11230553646026) (-94683510601174)
    (full_gram_row04_query 49) (full_residual_row04_query 49)
    complete_dot_04_49 (by decide +kernel)

theorem complete_dot_04_50 :
    (∑ k, IntegerResidualGenerated.H0.cnum 4 k * IntegerResidualGenerated.H0.cnum 50 k) = (-94683513804921) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 4 50
    fullFactorRow04 fullFactorRow50 full_factor_row04_query full_factor_row50_query).trans
    (by decide +kernel)

theorem full_entry_04_50 :
    IntegerResidualGenerated.H0.EntryIdentity 4 50 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 4 50
    (-181527332438635040) (-5088326693879) (-94683513804921)
    (full_gram_row04_query 50) (full_residual_row04_query 50)
    complete_dot_04_50 (by decide +kernel)

theorem complete_dot_04_51 :
    (∑ k, IntegerResidualGenerated.H0.cnum 4 k * IntegerResidualGenerated.H0.cnum 51 k) = (-70623368227951) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 4 51
    fullFactorRow04 fullFactorRow51 full_factor_row04_query full_factor_row51_query).trans
    (by decide +kernel)

theorem full_entry_04_51 :
    IntegerResidualGenerated.H0.EntryIdentity 4 51 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 4 51
    (-135399175439062260) 16750933625151 (-70623368227951)
    (full_gram_row04_query 51) (full_residual_row04_query 51)
    complete_dot_04_51 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_04_28 :
    (∑ k, IntegerResidualGenerated.K0.cnum 4 k * IntegerResidualGenerated.K0.cnum 28 k) = (-65128781373892) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 4 28
    fullFactorRow04 fullFactorRow28 full_factor_row04_query full_factor_row28_query).trans
    (by decide +kernel)

theorem full_entry_04_28 :
    IntegerResidualGenerated.K0.EntryIdentity 4 28 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 4 28
    (-470215009082123910) 8204004456516 (-65128781373892)
    (full_gram_row04_query 28) (full_residual_row04_query 28)
    complete_dot_04_28 (by decide +kernel)

theorem complete_dot_04_29 :
    (∑ k, IntegerResidualGenerated.K0.cnum 4 k * IntegerResidualGenerated.K0.cnum 29 k) = (-65128781373892) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 4 29
    fullFactorRow04 fullFactorRow29 full_factor_row04_query full_factor_row29_query).trans
    (by decide +kernel)

theorem full_entry_04_29 :
    IntegerResidualGenerated.K0.EntryIdentity 4 29 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 4 29
    (-470215009082123910) 8204004456516 (-65128781373892)
    (full_gram_row04_query 29) (full_residual_row04_query 29)
    complete_dot_04_29 (by decide +kernel)

theorem complete_dot_04_30 :
    (∑ k, IntegerResidualGenerated.K0.cnum 4 k * IntegerResidualGenerated.K0.cnum 30 k) = 197798652594852 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 4 30
    fullFactorRow04 fullFactorRow30 full_factor_row04_query full_factor_row30_query).trans
    (by decide +kernel)

theorem full_entry_04_30 :
    IntegerResidualGenerated.K0.EntryIdentity 4 30 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 4 30
    1428061476628975320 105188282911404 197798652594852
    (full_gram_row04_query 30) (full_residual_row04_query 30)
    complete_dot_04_30 (by decide +kernel)

theorem complete_dot_04_31 :
    (∑ k, IntegerResidualGenerated.K0.cnum 4 k * IntegerResidualGenerated.K0.cnum 31 k) = (-88279380632876) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 4 31
    fullFactorRow04 fullFactorRow31 full_factor_row04_query full_factor_row31_query).trans
    (by decide +kernel)

theorem full_entry_04_31 :
    IntegerResidualGenerated.K0.EntryIdentity 4 31 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 4 31
    (-637357154710120020) (-65960158962852) (-88279380632876)
    (full_gram_row04_query 31) (full_residual_row04_query 31)
    complete_dot_04_31 (by decide +kernel)

theorem complete_dot_04_32 :
    (∑ k, IntegerResidualGenerated.K0.cnum 4 k * IntegerResidualGenerated.K0.cnum 32 k) = (-88279383500877) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 4 32
    fullFactorRow04 fullFactorRow32 full_factor_row04_query full_factor_row32_query).trans
    (by decide +kernel)

theorem full_entry_04_32 :
    IntegerResidualGenerated.K0.EntryIdentity 4 32 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 4 32
    (-637357154710120020) (-45253842779079) (-88279383500877)
    (full_gram_row04_query 32) (full_residual_row04_query 32)
    complete_dot_04_32 (by decide +kernel)

theorem complete_dot_04_33 :
    (∑ k, IntegerResidualGenerated.K0.cnum 4 k * IntegerResidualGenerated.K0.cnum 33 k) = (-88279380799640) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 4 33
    fullFactorRow04 fullFactorRow33 full_factor_row04_query full_factor_row33_query).trans
    (by decide +kernel)

theorem full_entry_04_33 :
    IntegerResidualGenerated.K0.EntryIdentity 4 33 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 4 33
    (-637357154710120020) (-64756160738280) (-88279380799640)
    (full_gram_row04_query 33) (full_residual_row04_query 33)
    complete_dot_04_33 (by decide +kernel)

theorem complete_dot_04_34 :
    (∑ k, IntegerResidualGenerated.K0.cnum 4 k * IntegerResidualGenerated.K0.cnum 34 k) = (-112905107299037) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 4 34
    fullFactorRow04 fullFactorRow34 full_factor_row04_query full_factor_row34_query).trans
    (by decide +kernel)

theorem full_entry_04_34 :
    IntegerResidualGenerated.K0.EntryIdentity 4 34 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 4 34
    (-815149241816210840) 3423479418601 (-112905107299037)
    (full_gram_row04_query 34) (full_residual_row04_query 34)
    complete_dot_04_34 (by decide +kernel)

theorem complete_dot_04_35 :
    (∑ k, IntegerResidualGenerated.K0.cnum 4 k * IntegerResidualGenerated.K0.cnum 35 k) = (-65128781373892) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 4 35
    fullFactorRow04 fullFactorRow35 full_factor_row04_query full_factor_row35_query).trans
    (by decide +kernel)

theorem full_entry_04_35 :
    IntegerResidualGenerated.K0.EntryIdentity 4 35 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 4 35
    (-470215009082123910) 8204004456516 (-65128781373892)
    (full_gram_row04_query 35) (full_residual_row04_query 35)
    complete_dot_04_35 (by decide +kernel)

theorem complete_dot_04_36 :
    (∑ k, IntegerResidualGenerated.K0.cnum 4 k * IntegerResidualGenerated.K0.cnum 36 k) = (-65128781373892) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 4 36
    fullFactorRow04 fullFactorRow36 full_factor_row04_query full_factor_row36_query).trans
    (by decide +kernel)

theorem full_entry_04_36 :
    IntegerResidualGenerated.K0.EntryIdentity 4 36 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 4 36
    (-470215009082123910) 8204004456516 (-65128781373892)
    (full_gram_row04_query 36) (full_residual_row04_query 36)
    complete_dot_04_36 (by decide +kernel)

theorem complete_dot_04_37 :
    (∑ k, IntegerResidualGenerated.K0.cnum 4 k * IntegerResidualGenerated.K0.cnum 37 k) = 197798652594852 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 4 37
    fullFactorRow04 fullFactorRow37 full_factor_row04_query full_factor_row37_query).trans
    (by decide +kernel)

theorem full_entry_04_37 :
    IntegerResidualGenerated.K0.EntryIdentity 4 37 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 4 37
    1428061476628975320 105188282911404 197798652594852
    (full_gram_row04_query 37) (full_residual_row04_query 37)
    complete_dot_04_37 (by decide +kernel)

theorem complete_dot_04_38 :
    (∑ k, IntegerResidualGenerated.K0.cnum 4 k * IntegerResidualGenerated.K0.cnum 38 k) = (-88279380632876) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 4 38
    fullFactorRow04 fullFactorRow38 full_factor_row04_query full_factor_row38_query).trans
    (by decide +kernel)

theorem full_entry_04_38 :
    IntegerResidualGenerated.K0.EntryIdentity 4 38 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 4 38
    (-637357154710120020) (-65960158962852) (-88279380632876)
    (full_gram_row04_query 38) (full_residual_row04_query 38)
    complete_dot_04_38 (by decide +kernel)

theorem complete_dot_04_39 :
    (∑ k, IntegerResidualGenerated.K0.cnum 4 k * IntegerResidualGenerated.K0.cnum 39 k) = (-88279383500877) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 4 39
    fullFactorRow04 fullFactorRow39 full_factor_row04_query full_factor_row39_query).trans
    (by decide +kernel)

theorem full_entry_04_39 :
    IntegerResidualGenerated.K0.EntryIdentity 4 39 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 4 39
    (-637357154710120020) (-45253842779079) (-88279383500877)
    (full_gram_row04_query 39) (full_residual_row04_query 39)
    complete_dot_04_39 (by decide +kernel)

theorem complete_dot_04_40 :
    (∑ k, IntegerResidualGenerated.K0.cnum 4 k * IntegerResidualGenerated.K0.cnum 40 k) = (-88279380799640) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 4 40
    fullFactorRow04 fullFactorRow40 full_factor_row04_query full_factor_row40_query).trans
    (by decide +kernel)

theorem full_entry_04_40 :
    IntegerResidualGenerated.K0.EntryIdentity 4 40 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 4 40
    (-637357154710120020) (-64756160738280) (-88279380799640)
    (full_gram_row04_query 40) (full_residual_row04_query 40)
    complete_dot_04_40 (by decide +kernel)

theorem complete_dot_04_41 :
    (∑ k, IntegerResidualGenerated.K0.cnum 4 k * IntegerResidualGenerated.K0.cnum 41 k) = (-112905107299037) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 4 41
    fullFactorRow04 fullFactorRow41 full_factor_row04_query full_factor_row41_query).trans
    (by decide +kernel)

theorem full_entry_04_41 :
    IntegerResidualGenerated.K0.EntryIdentity 4 41 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 4 41
    (-815149241816210840) 3423479418601 (-112905107299037)
    (full_gram_row04_query 41) (full_residual_row04_query 41)
    complete_dot_04_41 (by decide +kernel)

theorem complete_dot_04_42 :
    (∑ k, IntegerResidualGenerated.K0.cnum 4 k * IntegerResidualGenerated.K0.cnum 42 k) = (-65128781373892) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 4 42
    fullFactorRow04 fullFactorRow42 full_factor_row04_query full_factor_row42_query).trans
    (by decide +kernel)

theorem full_entry_04_42 :
    IntegerResidualGenerated.K0.EntryIdentity 4 42 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 4 42
    (-470215009082123910) 8204004456516 (-65128781373892)
    (full_gram_row04_query 42) (full_residual_row04_query 42)
    complete_dot_04_42 (by decide +kernel)

theorem complete_dot_04_43 :
    (∑ k, IntegerResidualGenerated.K0.cnum 4 k * IntegerResidualGenerated.K0.cnum 43 k) = (-65128781373892) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 4 43
    fullFactorRow04 fullFactorRow43 full_factor_row04_query full_factor_row43_query).trans
    (by decide +kernel)

theorem full_entry_04_43 :
    IntegerResidualGenerated.K0.EntryIdentity 4 43 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 4 43
    (-470215009082123910) 8204004456516 (-65128781373892)
    (full_gram_row04_query 43) (full_residual_row04_query 43)
    complete_dot_04_43 (by decide +kernel)

theorem complete_dot_04_44 :
    (∑ k, IntegerResidualGenerated.K0.cnum 4 k * IntegerResidualGenerated.K0.cnum 44 k) = (-88279381657852) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 4 44
    fullFactorRow04 fullFactorRow44 full_factor_row04_query full_factor_row44_query).trans
    (by decide +kernel)

theorem full_entry_04_44 :
    IntegerResidualGenerated.K0.EntryIdentity 4 44 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 4 44
    (-637357154710120020) (-58560064912404) (-88279381657852)
    (full_gram_row04_query 44) (full_residual_row04_query 44)
    complete_dot_04_44 (by decide +kernel)

theorem complete_dot_04_45 :
    (∑ k, IntegerResidualGenerated.K0.cnum 4 k * IntegerResidualGenerated.K0.cnum 45 k) = (-88279381657852) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 4 45
    fullFactorRow04 fullFactorRow45 full_factor_row04_query full_factor_row45_query).trans
    (by decide +kernel)

theorem full_entry_04_45 :
    IntegerResidualGenerated.K0.EntryIdentity 4 45 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 4 45
    (-637357154710120020) (-58560064912404) (-88279381657852)
    (full_gram_row04_query 45) (full_residual_row04_query 45)
    complete_dot_04_45 (by decide +kernel)

theorem complete_dot_04_46 :
    (∑ k, IntegerResidualGenerated.K0.cnum 4 k * IntegerResidualGenerated.K0.cnum 46 k) = (-88279381657852) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 4 46
    fullFactorRow04 fullFactorRow46 full_factor_row04_query full_factor_row46_query).trans
    (by decide +kernel)

theorem full_entry_04_46 :
    IntegerResidualGenerated.K0.EntryIdentity 4 46 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 4 46
    (-637357154710120020) (-58560064912404) (-88279381657852)
    (full_gram_row04_query 46) (full_residual_row04_query 46)
    complete_dot_04_46 (by decide +kernel)

theorem complete_dot_04_47 :
    (∑ k, IntegerResidualGenerated.K0.cnum 4 k * IntegerResidualGenerated.K0.cnum 47 k) = 197798652594852 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 4 47
    fullFactorRow04 fullFactorRow47 full_factor_row04_query full_factor_row47_query).trans
    (by decide +kernel)

theorem full_entry_04_47 :
    IntegerResidualGenerated.K0.EntryIdentity 4 47 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 4 47
    1428061476628975320 105188282911404 197798652594852
    (full_gram_row04_query 47) (full_residual_row04_query 47)
    complete_dot_04_47 (by decide +kernel)

theorem complete_dot_04_48 :
    (∑ k, IntegerResidualGenerated.K0.cnum 4 k * IntegerResidualGenerated.K0.cnum 48 k) = (-88279380632876) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 4 48
    fullFactorRow04 fullFactorRow48 full_factor_row04_query full_factor_row48_query).trans
    (by decide +kernel)

theorem full_entry_04_48 :
    IntegerResidualGenerated.K0.EntryIdentity 4 48 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 4 48
    (-637357154710120020) (-65960158962852) (-88279380632876)
    (full_gram_row04_query 48) (full_residual_row04_query 48)
    complete_dot_04_48 (by decide +kernel)

theorem complete_dot_04_49 :
    (∑ k, IntegerResidualGenerated.K0.cnum 4 k * IntegerResidualGenerated.K0.cnum 49 k) = (-88279383500877) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 4 49
    fullFactorRow04 fullFactorRow49 full_factor_row04_query full_factor_row49_query).trans
    (by decide +kernel)

theorem full_entry_04_49 :
    IntegerResidualGenerated.K0.EntryIdentity 4 49 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 4 49
    (-637357154710120020) (-45253842779079) (-88279383500877)
    (full_gram_row04_query 49) (full_residual_row04_query 49)
    complete_dot_04_49 (by decide +kernel)

theorem complete_dot_04_50 :
    (∑ k, IntegerResidualGenerated.K0.cnum 4 k * IntegerResidualGenerated.K0.cnum 50 k) = (-88279380799640) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 4 50
    fullFactorRow04 fullFactorRow50 full_factor_row04_query full_factor_row50_query).trans
    (by decide +kernel)

theorem full_entry_04_50 :
    IntegerResidualGenerated.K0.EntryIdentity 4 50 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 4 50
    (-637357154710120020) (-64756160738280) (-88279380799640)
    (full_gram_row04_query 50) (full_residual_row04_query 50)
    complete_dot_04_50 (by decide +kernel)

theorem complete_dot_04_51 :
    (∑ k, IntegerResidualGenerated.K0.cnum 4 k * IntegerResidualGenerated.K0.cnum 51 k) = (-112905107299037) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 4 51
    fullFactorRow04 fullFactorRow51 full_factor_row04_query full_factor_row51_query).trans
    (by decide +kernel)

theorem full_entry_04_51 :
    IntegerResidualGenerated.K0.EntryIdentity 4 51 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 4 51
    (-815149241816210840) 3423479418601 (-112905107299037)
    (full_gram_row04_query 51) (full_residual_row04_query 51)
    complete_dot_04_51 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
