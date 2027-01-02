/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Upper/Rows00/Row12Part01
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_entry_12_36 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Upper/Rows00/Row12Part01.full_entry_12_36
   digest: Exact full_entry_12_36 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row12
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row36
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row37
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row38
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row39
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row40
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row41
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row42
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row43
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row44
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row45
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row46
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row47
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row48
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row49
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row50
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row51
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row52
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row53
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row54
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row55
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row56
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row57
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row58
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row59
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Gram.Row12
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Residual.Row12
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Pilot

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_dot_12_36 :
    (∑ k, IntegerResidualGenerated.H0.cnum 12 k * IntegerResidualGenerated.H0.cnum 36 k) = (-70623358866905) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 12 36
    fullFactorRow12 fullFactorRow36 full_factor_row12_query full_factor_row36_query).trans
    (by decide +kernel)

theorem full_entry_12_36 :
    IntegerResidualGenerated.H0.EntryIdentity 12 36 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 12 36
    (-135399175439062260) (-1196073127095) (-70623358866905)
    (full_gram_row12_query 36) (full_residual_row12_query 36)
    complete_dot_12_36 (by decide +kernel)

theorem complete_dot_12_37 :
    (∑ k, IntegerResidualGenerated.H0.cnum 12 k * IntegerResidualGenerated.H0.cnum 37 k) = 112481450710125 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 12 37
    fullFactorRow12 fullFactorRow37 full_factor_row12_query full_factor_row37_query).trans
    (by decide +kernel)

theorem full_entry_12_37 :
    IntegerResidualGenerated.H0.EntryIdentity 12 37 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 12 37
    215649548603409804 (-1179492556125) 112481450710125
    (full_gram_row12_query 37) (full_residual_row12_query 37)
    complete_dot_12_37 (by decide +kernel)

theorem complete_dot_12_38 :
    (∑ k, IntegerResidualGenerated.H0.cnum 12 k * IntegerResidualGenerated.H0.cnum 38 k) = (-94683517902618) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 12 38
    fullFactorRow12 fullFactorRow38 full_factor_row12_query full_factor_row38_query).trans
    (by decide +kernel)

theorem full_entry_12_38 :
    IntegerResidualGenerated.H0.EntryIdentity 12 38 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 12 38
    (-181527332438635040) 2767782092218 (-94683517902618)
    (full_gram_row12_query 38) (full_residual_row12_query 38)
    complete_dot_12_38 (by decide +kernel)

theorem complete_dot_12_39 :
    (∑ k, IntegerResidualGenerated.H0.cnum 12 k * IntegerResidualGenerated.H0.cnum 39 k) = (-94683508401751) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 12 39
    fullFactorRow12 fullFactorRow39 full_factor_row12_query full_factor_row39_query).trans
    (by decide +kernel)

theorem full_entry_12_39 :
    IntegerResidualGenerated.H0.EntryIdentity 12 39 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 12 39
    (-181527332438635040) (-15447289621049) (-94683508401751)
    (full_gram_row12_query 39) (full_residual_row12_query 39)
    complete_dot_12_39 (by decide +kernel)

theorem complete_dot_12_40 :
    (∑ k, IntegerResidualGenerated.H0.cnum 12 k * IntegerResidualGenerated.H0.cnum 40 k) = (-94683515826660) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 12 40
    fullFactorRow12 fullFactorRow40 full_factor_row12_query full_factor_row40_query).trans
    (by decide +kernel)

theorem full_entry_12_40 :
    IntegerResidualGenerated.H0.EntryIdentity 12 40 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 12 40
    (-181527332438635040) (-1212246661340) (-94683515826660)
    (full_gram_row12_query 40) (full_residual_row12_query 40)
    complete_dot_12_40 (by decide +kernel)

theorem complete_dot_12_41 :
    (∑ k, IntegerResidualGenerated.H0.cnum 12 k * IntegerResidualGenerated.H0.cnum 41 k) = 18031323476982 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 12 41
    fullFactorRow12 fullFactorRow41 full_factor_row12_query full_factor_row41_query).trans
    (by decide +kernel)

theorem full_entry_12_41 :
    IntegerResidualGenerated.H0.EntryIdentity 12 41 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 12 41
    34569671460686817 59293449618 18031323476982
    (full_gram_row12_query 41) (full_residual_row12_query 41)
    complete_dot_12_41 (by decide +kernel)

theorem complete_dot_12_42 :
    (∑ k, IntegerResidualGenerated.H0.cnum 12 k * IntegerResidualGenerated.H0.cnum 42 k) = 18031324700415 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 12 42
    fullFactorRow12 fullFactorRow42 full_factor_row12_query full_factor_row42_query).trans
    (by decide +kernel)

theorem full_entry_12_42 :
    IntegerResidualGenerated.H0.EntryIdentity 12 42 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 12 42
    34569671460686817 (-2286273521415) 18031324700415
    (full_gram_row12_query 42) (full_residual_row12_query 42)
    complete_dot_12_42 (by decide +kernel)

theorem complete_dot_12_43 :
    (∑ k, IntegerResidualGenerated.H0.cnum 12 k * IntegerResidualGenerated.H0.cnum 43 k) = (-70623358866905) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 12 43
    fullFactorRow12 fullFactorRow43 full_factor_row12_query full_factor_row43_query).trans
    (by decide +kernel)

theorem full_entry_12_43 :
    IntegerResidualGenerated.H0.EntryIdentity 12 43 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 12 43
    (-135399175439062260) (-1196073127095) (-70623358866905)
    (full_gram_row12_query 43) (full_residual_row12_query 43)
    complete_dot_12_43 (by decide +kernel)

theorem complete_dot_12_44 :
    (∑ k, IntegerResidualGenerated.H0.cnum 12 k * IntegerResidualGenerated.H0.cnum 44 k) = (-94683517904748) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 12 44
    fullFactorRow12 fullFactorRow44 full_factor_row12_query full_factor_row44_query).trans
    (by decide +kernel)

theorem full_entry_12_44 :
    IntegerResidualGenerated.H0.EntryIdentity 12 44 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 12 44
    (-181527332438635040) 2771865730348 (-94683517904748)
    (full_gram_row12_query 44) (full_residual_row12_query 44)
    complete_dot_12_44 (by decide +kernel)

theorem complete_dot_12_45 :
    (∑ k, IntegerResidualGenerated.H0.cnum 12 k * IntegerResidualGenerated.H0.cnum 45 k) = (-94683517904748) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 12 45
    fullFactorRow12 fullFactorRow45 full_factor_row12_query full_factor_row45_query).trans
    (by decide +kernel)

theorem full_entry_12_45 :
    IntegerResidualGenerated.H0.EntryIdentity 12 45 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 12 45
    (-181527332438635040) 2771865730348 (-94683517904748)
    (full_gram_row12_query 45) (full_residual_row12_query 45)
    complete_dot_12_45 (by decide +kernel)

theorem complete_dot_12_46 :
    (∑ k, IntegerResidualGenerated.H0.cnum 12 k * IntegerResidualGenerated.H0.cnum 46 k) = (-94683517904748) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 12 46
    fullFactorRow12 fullFactorRow46 full_factor_row12_query full_factor_row46_query).trans
    (by decide +kernel)

theorem full_entry_12_46 :
    IntegerResidualGenerated.H0.EntryIdentity 12 46 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 12 46
    (-181527332438635040) 2771865730348 (-94683517904748)
    (full_gram_row12_query 46) (full_residual_row12_query 46)
    complete_dot_12_46 (by decide +kernel)

theorem complete_dot_12_47 :
    (∑ k, IntegerResidualGenerated.H0.cnum 12 k * IntegerResidualGenerated.H0.cnum 47 k) = 112481450710125 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 12 47
    fullFactorRow12 fullFactorRow47 full_factor_row12_query full_factor_row47_query).trans
    (by decide +kernel)

theorem full_entry_12_47 :
    IntegerResidualGenerated.H0.EntryIdentity 12 47 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 12 47
    215649548603409804 (-1179492556125) 112481450710125
    (full_gram_row12_query 47) (full_residual_row12_query 47)
    complete_dot_12_47 (by decide +kernel)

theorem complete_dot_12_48 :
    (∑ k, IntegerResidualGenerated.H0.cnum 12 k * IntegerResidualGenerated.H0.cnum 48 k) = (-94683517902618) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 12 48
    fullFactorRow12 fullFactorRow48 full_factor_row12_query full_factor_row48_query).trans
    (by decide +kernel)

theorem full_entry_12_48 :
    IntegerResidualGenerated.H0.EntryIdentity 12 48 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 12 48
    (-181527332438635040) 2767782092218 (-94683517902618)
    (full_gram_row12_query 48) (full_residual_row12_query 48)
    complete_dot_12_48 (by decide +kernel)

theorem complete_dot_12_49 :
    (∑ k, IntegerResidualGenerated.H0.cnum 12 k * IntegerResidualGenerated.H0.cnum 49 k) = (-94683508401751) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 12 49
    fullFactorRow12 fullFactorRow49 full_factor_row12_query full_factor_row49_query).trans
    (by decide +kernel)

theorem full_entry_12_49 :
    IntegerResidualGenerated.H0.EntryIdentity 12 49 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 12 49
    (-181527332438635040) (-15447289621049) (-94683508401751)
    (full_gram_row12_query 49) (full_residual_row12_query 49)
    complete_dot_12_49 (by decide +kernel)

theorem complete_dot_12_50 :
    (∑ k, IntegerResidualGenerated.H0.cnum 12 k * IntegerResidualGenerated.H0.cnum 50 k) = (-94683515826660) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 12 50
    fullFactorRow12 fullFactorRow50 full_factor_row12_query full_factor_row50_query).trans
    (by decide +kernel)

theorem full_entry_12_50 :
    IntegerResidualGenerated.H0.EntryIdentity 12 50 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 12 50
    (-181527332438635040) (-1212246661340) (-94683515826660)
    (full_gram_row12_query 50) (full_residual_row12_query 50)
    complete_dot_12_50 (by decide +kernel)

theorem complete_dot_12_51 :
    (∑ k, IntegerResidualGenerated.H0.cnum 12 k * IntegerResidualGenerated.H0.cnum 51 k) = 18031323476982 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 12 51
    fullFactorRow12 fullFactorRow51 full_factor_row12_query full_factor_row51_query).trans
    (by decide +kernel)

theorem full_entry_12_51 :
    IntegerResidualGenerated.H0.EntryIdentity 12 51 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 12 51
    34569671460686817 59293449618 18031323476982
    (full_gram_row12_query 51) (full_residual_row12_query 51)
    complete_dot_12_51 (by decide +kernel)

theorem complete_dot_12_52 :
    (∑ k, IntegerResidualGenerated.H0.cnum 12 k * IntegerResidualGenerated.H0.cnum 52 k) = 18031324700415 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 12 52
    fullFactorRow12 fullFactorRow52 full_factor_row12_query full_factor_row52_query).trans
    (by decide +kernel)

theorem full_entry_12_52 :
    IntegerResidualGenerated.H0.EntryIdentity 12 52 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 12 52
    34569671460686817 (-2286273521415) 18031324700415
    (full_gram_row12_query 52) (full_residual_row12_query 52)
    complete_dot_12_52 (by decide +kernel)

theorem complete_dot_12_53 :
    (∑ k, IntegerResidualGenerated.H0.cnum 12 k * IntegerResidualGenerated.H0.cnum 53 k) = (-70623358866905) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 12 53
    fullFactorRow12 fullFactorRow53 full_factor_row12_query full_factor_row53_query).trans
    (by decide +kernel)

theorem full_entry_12_53 :
    IntegerResidualGenerated.H0.EntryIdentity 12 53 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 12 53
    (-135399175439062260) (-1196073127095) (-70623358866905)
    (full_gram_row12_query 53) (full_residual_row12_query 53)
    complete_dot_12_53 (by decide +kernel)

theorem complete_dot_12_54 :
    (∑ k, IntegerResidualGenerated.H0.cnum 12 k * IntegerResidualGenerated.H0.cnum 54 k) = (-94683517904748) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 12 54
    fullFactorRow12 fullFactorRow54 full_factor_row12_query full_factor_row54_query).trans
    (by decide +kernel)

theorem full_entry_12_54 :
    IntegerResidualGenerated.H0.EntryIdentity 12 54 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 12 54
    (-181527332438635040) 2771865730348 (-94683517904748)
    (full_gram_row12_query 54) (full_residual_row12_query 54)
    complete_dot_12_54 (by decide +kernel)

theorem complete_dot_12_55 :
    (∑ k, IntegerResidualGenerated.H0.cnum 12 k * IntegerResidualGenerated.H0.cnum 55 k) = (-94683517904748) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 12 55
    fullFactorRow12 fullFactorRow55 full_factor_row12_query full_factor_row55_query).trans
    (by decide +kernel)

theorem full_entry_12_55 :
    IntegerResidualGenerated.H0.EntryIdentity 12 55 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 12 55
    (-181527332438635040) 2771865730348 (-94683517904748)
    (full_gram_row12_query 55) (full_residual_row12_query 55)
    complete_dot_12_55 (by decide +kernel)

theorem complete_dot_12_56 :
    (∑ k, IntegerResidualGenerated.H0.cnum 12 k * IntegerResidualGenerated.H0.cnum 56 k) = (-94683517904748) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 12 56
    fullFactorRow12 fullFactorRow56 full_factor_row12_query full_factor_row56_query).trans
    (by decide +kernel)

theorem full_entry_12_56 :
    IntegerResidualGenerated.H0.EntryIdentity 12 56 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 12 56
    (-181527332438635040) 2771865730348 (-94683517904748)
    (full_gram_row12_query 56) (full_residual_row12_query 56)
    complete_dot_12_56 (by decide +kernel)

theorem complete_dot_12_57 :
    (∑ k, IntegerResidualGenerated.H0.cnum 12 k * IntegerResidualGenerated.H0.cnum 57 k) = 112481450710125 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 12 57
    fullFactorRow12 fullFactorRow57 full_factor_row12_query full_factor_row57_query).trans
    (by decide +kernel)

theorem full_entry_12_57 :
    IntegerResidualGenerated.H0.EntryIdentity 12 57 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 12 57
    215649548603409804 (-1179492556125) 112481450710125
    (full_gram_row12_query 57) (full_residual_row12_query 57)
    complete_dot_12_57 (by decide +kernel)

theorem complete_dot_12_58 :
    (∑ k, IntegerResidualGenerated.H0.cnum 12 k * IntegerResidualGenerated.H0.cnum 58 k) = (-94683517902618) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 12 58
    fullFactorRow12 fullFactorRow58 full_factor_row12_query full_factor_row58_query).trans
    (by decide +kernel)

theorem full_entry_12_58 :
    IntegerResidualGenerated.H0.EntryIdentity 12 58 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 12 58
    (-181527332438635040) 2767782092218 (-94683517902618)
    (full_gram_row12_query 58) (full_residual_row12_query 58)
    complete_dot_12_58 (by decide +kernel)

theorem complete_dot_12_59 :
    (∑ k, IntegerResidualGenerated.H0.cnum 12 k * IntegerResidualGenerated.H0.cnum 59 k) = (-94683508401751) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 12 59
    fullFactorRow12 fullFactorRow59 full_factor_row12_query full_factor_row59_query).trans
    (by decide +kernel)

theorem full_entry_12_59 :
    IntegerResidualGenerated.H0.EntryIdentity 12 59 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 12 59
    (-181527332438635040) (-15447289621049) (-94683508401751)
    (full_gram_row12_query 59) (full_residual_row12_query 59)
    complete_dot_12_59 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
