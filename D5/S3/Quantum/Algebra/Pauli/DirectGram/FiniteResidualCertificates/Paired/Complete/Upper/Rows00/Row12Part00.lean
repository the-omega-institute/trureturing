/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows00/Row12Part00
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows00/Row12Part00.PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.complete_dot_12_12
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row12
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row13
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row14
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row15
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row16
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row17
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row18
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row19
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row20
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row21
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row22
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row23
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Gram.Row12
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Residual.Row12
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Pilot

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_dot_12_12 :
    (∑ k, IntegerResidualGenerated.H0.cnum 12 k * IntegerResidualGenerated.H0.cnum 12 k) = 384830432082667 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 12 12
    fullFactorRow12 fullFactorRow12 full_factor_row12_query full_factor_row12_query).trans
    (by decide +kernel)

theorem full_entry_12_12 :
    IntegerResidualGenerated.H0.EntryIdentity 12 12 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 12 12
    739714495112656635 1917205893335379933 384830432082667
    (full_gram_row12_query 12) (full_residual_row12_query 12)
    complete_dot_12_12 (by decide +kernel)

theorem complete_dot_12_13 :
    (∑ k, IntegerResidualGenerated.H0.cnum 12 k * IntegerResidualGenerated.H0.cnum 13 k) = (-70623351308804) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 12 13
    fullFactorRow12 fullFactorRow13 full_factor_row12_query full_factor_row13_query).trans
    (by decide +kernel)

theorem full_entry_12_13 :
    IntegerResidualGenerated.H0.EntryIdentity 12 13 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 12 13
    (-135399175439062260) (-15686471922396) (-70623351308804)
    (full_gram_row12_query 13) (full_residual_row12_query 13)
    complete_dot_12_13 (by decide +kernel)

theorem complete_dot_12_14 :
    (∑ k, IntegerResidualGenerated.H0.cnum 12 k * IntegerResidualGenerated.H0.cnum 14 k) = (-70623357011630) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 12 14
    fullFactorRow12 fullFactorRow14 full_factor_row12_query full_factor_row14_query).trans
    (by decide +kernel)

theorem full_entry_12_14 :
    IntegerResidualGenerated.H0.EntryIdentity 12 14 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 12 14
    (-135399175439062260) (-4753008212370) (-70623357011630)
    (full_gram_row12_query 14) (full_residual_row12_query 14)
    complete_dot_12_14 (by decide +kernel)

theorem complete_dot_12_15 :
    (∑ k, IntegerResidualGenerated.H0.cnum 12 k * IntegerResidualGenerated.H0.cnum 15 k) = (-70623351332953) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 12 15
    fullFactorRow12 fullFactorRow15 full_factor_row12_query full_factor_row15_query).trans
    (by decide +kernel)

theorem full_entry_12_15 :
    IntegerResidualGenerated.H0.EntryIdentity 12 15 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 12 15
    (-135399175439062260) (-15640173435447) (-70623351332953)
    (full_gram_row12_query 15) (full_residual_row12_query 15)
    complete_dot_12_15 (by decide +kernel)

theorem complete_dot_12_16 :
    (∑ k, IntegerResidualGenerated.H0.cnum 12 k * IntegerResidualGenerated.H0.cnum 16 k) = 112481450710125 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 12 16
    fullFactorRow12 fullFactorRow16 full_factor_row12_query full_factor_row16_query).trans
    (by decide +kernel)

theorem full_entry_12_16 :
    IntegerResidualGenerated.H0.EntryIdentity 12 16 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 12 16
    215649548603409804 (-1179492556125) 112481450710125
    (full_gram_row12_query 16) (full_residual_row12_query 16)
    complete_dot_12_16 (by decide +kernel)

theorem complete_dot_12_17 :
    (∑ k, IntegerResidualGenerated.H0.cnum 12 k * IntegerResidualGenerated.H0.cnum 17 k) = (-94683517902618) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 12 17
    fullFactorRow12 fullFactorRow17 full_factor_row12_query full_factor_row17_query).trans
    (by decide +kernel)

theorem full_entry_12_17 :
    IntegerResidualGenerated.H0.EntryIdentity 12 17 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 12 17
    (-181527332438635040) 2767782092218 (-94683517902618)
    (full_gram_row12_query 17) (full_residual_row12_query 17)
    complete_dot_12_17 (by decide +kernel)

theorem complete_dot_12_18 :
    (∑ k, IntegerResidualGenerated.H0.cnum 12 k * IntegerResidualGenerated.H0.cnum 18 k) = (-94683508401751) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 12 18
    fullFactorRow12 fullFactorRow18 full_factor_row12_query full_factor_row18_query).trans
    (by decide +kernel)

theorem full_entry_12_18 :
    IntegerResidualGenerated.H0.EntryIdentity 12 18 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 12 18
    (-181527332438635040) (-15447289621049) (-94683508401751)
    (full_gram_row12_query 18) (full_residual_row12_query 18)
    complete_dot_12_18 (by decide +kernel)

theorem complete_dot_12_19 :
    (∑ k, IntegerResidualGenerated.H0.cnum 12 k * IntegerResidualGenerated.H0.cnum 19 k) = (-94683515826660) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 12 19
    fullFactorRow12 fullFactorRow19 full_factor_row12_query full_factor_row19_query).trans
    (by decide +kernel)

theorem full_entry_12_19 :
    IntegerResidualGenerated.H0.EntryIdentity 12 19 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 12 19
    (-181527332438635040) (-1212246661340) (-94683515826660)
    (full_gram_row12_query 19) (full_residual_row12_query 19)
    complete_dot_12_19 (by decide +kernel)

theorem complete_dot_12_20 :
    (∑ k, IntegerResidualGenerated.H0.cnum 12 k * IntegerResidualGenerated.H0.cnum 20 k) = 18031323476982 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 12 20
    fullFactorRow12 fullFactorRow20 full_factor_row12_query full_factor_row20_query).trans
    (by decide +kernel)

theorem full_entry_12_20 :
    IntegerResidualGenerated.H0.EntryIdentity 12 20 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 12 20
    34569671460686817 59293449618 18031323476982
    (full_gram_row12_query 20) (full_residual_row12_query 20)
    complete_dot_12_20 (by decide +kernel)

theorem complete_dot_12_21 :
    (∑ k, IntegerResidualGenerated.H0.cnum 12 k * IntegerResidualGenerated.H0.cnum 21 k) = 18031324700415 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 12 21
    fullFactorRow12 fullFactorRow21 full_factor_row12_query full_factor_row21_query).trans
    (by decide +kernel)

theorem full_entry_12_21 :
    IntegerResidualGenerated.H0.EntryIdentity 12 21 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 12 21
    34569671460686817 (-2286273521415) 18031324700415
    (full_gram_row12_query 21) (full_residual_row12_query 21)
    complete_dot_12_21 (by decide +kernel)

theorem complete_dot_12_22 :
    (∑ k, IntegerResidualGenerated.H0.cnum 12 k * IntegerResidualGenerated.H0.cnum 22 k) = (-70623358866905) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 12 22
    fullFactorRow12 fullFactorRow22 full_factor_row12_query full_factor_row22_query).trans
    (by decide +kernel)

theorem full_entry_12_22 :
    IntegerResidualGenerated.H0.EntryIdentity 12 22 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 12 22
    (-135399175439062260) (-1196073127095) (-70623358866905)
    (full_gram_row12_query 22) (full_residual_row12_query 22)
    complete_dot_12_22 (by decide +kernel)

theorem complete_dot_12_23 :
    (∑ k, IntegerResidualGenerated.H0.cnum 12 k * IntegerResidualGenerated.H0.cnum 23 k) = 112481450710125 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 12 23
    fullFactorRow12 fullFactorRow23 full_factor_row12_query full_factor_row23_query).trans
    (by decide +kernel)

theorem full_entry_12_23 :
    IntegerResidualGenerated.H0.EntryIdentity 12 23 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 12 23
    215649548603409804 (-1179492556125) 112481450710125
    (full_gram_row12_query 23) (full_residual_row12_query 23)
    complete_dot_12_23 (by decide +kernel)

theorem complete_dot_12_24 :
    (∑ k, IntegerResidualGenerated.H0.cnum 12 k * IntegerResidualGenerated.H0.cnum 24 k) = (-94683517902618) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 12 24
    fullFactorRow12 fullFactorRow24 full_factor_row12_query full_factor_row24_query).trans
    (by decide +kernel)

theorem full_entry_12_24 :
    IntegerResidualGenerated.H0.EntryIdentity 12 24 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 12 24
    (-181527332438635040) 2767782092218 (-94683517902618)
    (full_gram_row12_query 24) (full_residual_row12_query 24)
    complete_dot_12_24 (by decide +kernel)

theorem complete_dot_12_25 :
    (∑ k, IntegerResidualGenerated.H0.cnum 12 k * IntegerResidualGenerated.H0.cnum 25 k) = (-94683508401751) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 12 25
    fullFactorRow12 fullFactorRow25 full_factor_row12_query full_factor_row25_query).trans
    (by decide +kernel)

theorem full_entry_12_25 :
    IntegerResidualGenerated.H0.EntryIdentity 12 25 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 12 25
    (-181527332438635040) (-15447289621049) (-94683508401751)
    (full_gram_row12_query 25) (full_residual_row12_query 25)
    complete_dot_12_25 (by decide +kernel)

theorem complete_dot_12_26 :
    (∑ k, IntegerResidualGenerated.H0.cnum 12 k * IntegerResidualGenerated.H0.cnum 26 k) = (-94683515826660) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 12 26
    fullFactorRow12 fullFactorRow26 full_factor_row12_query full_factor_row26_query).trans
    (by decide +kernel)

theorem full_entry_12_26 :
    IntegerResidualGenerated.H0.EntryIdentity 12 26 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 12 26
    (-181527332438635040) (-1212246661340) (-94683515826660)
    (full_gram_row12_query 26) (full_residual_row12_query 26)
    complete_dot_12_26 (by decide +kernel)

theorem complete_dot_12_27 :
    (∑ k, IntegerResidualGenerated.H0.cnum 12 k * IntegerResidualGenerated.H0.cnum 27 k) = 18031323476982 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 12 27
    fullFactorRow12 fullFactorRow27 full_factor_row12_query full_factor_row27_query).trans
    (by decide +kernel)

theorem full_entry_12_27 :
    IntegerResidualGenerated.H0.EntryIdentity 12 27 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 12 27
    34569671460686817 59293449618 18031323476982
    (full_gram_row12_query 27) (full_residual_row12_query 27)
    complete_dot_12_27 (by decide +kernel)

theorem complete_dot_12_28 :
    (∑ k, IntegerResidualGenerated.H0.cnum 12 k * IntegerResidualGenerated.H0.cnum 28 k) = 18031324700415 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 12 28
    fullFactorRow12 fullFactorRow28 full_factor_row12_query full_factor_row28_query).trans
    (by decide +kernel)

theorem full_entry_12_28 :
    IntegerResidualGenerated.H0.EntryIdentity 12 28 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 12 28
    34569671460686817 (-2286273521415) 18031324700415
    (full_gram_row12_query 28) (full_residual_row12_query 28)
    complete_dot_12_28 (by decide +kernel)

theorem complete_dot_12_29 :
    (∑ k, IntegerResidualGenerated.H0.cnum 12 k * IntegerResidualGenerated.H0.cnum 29 k) = (-70623358866905) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 12 29
    fullFactorRow12 fullFactorRow29 full_factor_row12_query full_factor_row29_query).trans
    (by decide +kernel)

theorem full_entry_12_29 :
    IntegerResidualGenerated.H0.EntryIdentity 12 29 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 12 29
    (-135399175439062260) (-1196073127095) (-70623358866905)
    (full_gram_row12_query 29) (full_residual_row12_query 29)
    complete_dot_12_29 (by decide +kernel)

theorem complete_dot_12_30 :
    (∑ k, IntegerResidualGenerated.H0.cnum 12 k * IntegerResidualGenerated.H0.cnum 30 k) = 112481450710125 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 12 30
    fullFactorRow12 fullFactorRow30 full_factor_row12_query full_factor_row30_query).trans
    (by decide +kernel)

theorem full_entry_12_30 :
    IntegerResidualGenerated.H0.EntryIdentity 12 30 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 12 30
    215649548603409804 (-1179492556125) 112481450710125
    (full_gram_row12_query 30) (full_residual_row12_query 30)
    complete_dot_12_30 (by decide +kernel)

theorem complete_dot_12_31 :
    (∑ k, IntegerResidualGenerated.H0.cnum 12 k * IntegerResidualGenerated.H0.cnum 31 k) = (-94683517902618) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 12 31
    fullFactorRow12 fullFactorRow31 full_factor_row12_query full_factor_row31_query).trans
    (by decide +kernel)

theorem full_entry_12_31 :
    IntegerResidualGenerated.H0.EntryIdentity 12 31 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 12 31
    (-181527332438635040) 2767782092218 (-94683517902618)
    (full_gram_row12_query 31) (full_residual_row12_query 31)
    complete_dot_12_31 (by decide +kernel)

theorem complete_dot_12_32 :
    (∑ k, IntegerResidualGenerated.H0.cnum 12 k * IntegerResidualGenerated.H0.cnum 32 k) = (-94683508401751) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 12 32
    fullFactorRow12 fullFactorRow32 full_factor_row12_query full_factor_row32_query).trans
    (by decide +kernel)

theorem full_entry_12_32 :
    IntegerResidualGenerated.H0.EntryIdentity 12 32 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 12 32
    (-181527332438635040) (-15447289621049) (-94683508401751)
    (full_gram_row12_query 32) (full_residual_row12_query 32)
    complete_dot_12_32 (by decide +kernel)

theorem complete_dot_12_33 :
    (∑ k, IntegerResidualGenerated.H0.cnum 12 k * IntegerResidualGenerated.H0.cnum 33 k) = (-94683515826660) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 12 33
    fullFactorRow12 fullFactorRow33 full_factor_row12_query full_factor_row33_query).trans
    (by decide +kernel)

theorem full_entry_12_33 :
    IntegerResidualGenerated.H0.EntryIdentity 12 33 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 12 33
    (-181527332438635040) (-1212246661340) (-94683515826660)
    (full_gram_row12_query 33) (full_residual_row12_query 33)
    complete_dot_12_33 (by decide +kernel)

theorem complete_dot_12_34 :
    (∑ k, IntegerResidualGenerated.H0.cnum 12 k * IntegerResidualGenerated.H0.cnum 34 k) = 18031323476982 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 12 34
    fullFactorRow12 fullFactorRow34 full_factor_row12_query full_factor_row34_query).trans
    (by decide +kernel)

theorem full_entry_12_34 :
    IntegerResidualGenerated.H0.EntryIdentity 12 34 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 12 34
    34569671460686817 59293449618 18031323476982
    (full_gram_row12_query 34) (full_residual_row12_query 34)
    complete_dot_12_34 (by decide +kernel)

theorem complete_dot_12_35 :
    (∑ k, IntegerResidualGenerated.H0.cnum 12 k * IntegerResidualGenerated.H0.cnum 35 k) = 18031324700415 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 12 35
    fullFactorRow12 fullFactorRow35 full_factor_row12_query full_factor_row35_query).trans
    (by decide +kernel)

theorem full_entry_12_35 :
    IntegerResidualGenerated.H0.EntryIdentity 12 35 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 12 35
    34569671460686817 (-2286273521415) 18031324700415
    (full_gram_row12_query 35) (full_residual_row12_query 35)
    complete_dot_12_35 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_12_12 :
    (∑ k, IntegerResidualGenerated.K0.cnum 12 k * IntegerResidualGenerated.K0.cnum 12 k) = 313169563037004 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 12 12
    fullFactorRow12 fullFactorRow12 full_factor_row12_query full_factor_row12_query).trans
    (by decide +kernel)

theorem full_entry_12_12 :
    IntegerResidualGenerated.K0.EntryIdentity 12 12 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 12 12
    2268232945443962145 7219789807602664908 313169563037004
    (full_gram_row12_query 12) (full_residual_row12_query 12)
    complete_dot_12_12 (by decide +kernel)

theorem complete_dot_12_13 :
    (∑ k, IntegerResidualGenerated.K0.cnum 12 k * IntegerResidualGenerated.K0.cnum 13 k) = (-112905099534658) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 12 13
    fullFactorRow12 fullFactorRow13 full_factor_row12_query full_factor_row13_query).trans
    (by decide +kernel)

theorem full_entry_12_13 :
    IntegerResidualGenerated.K0.EntryIdentity 12 13 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 12 13
    (-815149241816210840) (-52633574447366) (-112905099534658)
    (full_gram_row12_query 13) (full_residual_row12_query 13)
    complete_dot_12_13 (by decide +kernel)

theorem complete_dot_12_14 :
    (∑ k, IntegerResidualGenerated.K0.cnum 12 k * IntegerResidualGenerated.K0.cnum 14 k) = (-112905100684076) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 12 14
    fullFactorRow12 fullFactorRow14 full_factor_row12_query full_factor_row14_query).trans
    (by decide +kernel)

theorem full_entry_12_14 :
    IntegerResidualGenerated.K0.EntryIdentity 12 14 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 12 14
    (-815149241816210840) (-44335037405252) (-112905100684076)
    (full_gram_row12_query 14) (full_residual_row12_query 14)
    complete_dot_12_14 (by decide +kernel)

theorem complete_dot_12_15 :
    (∑ k, IntegerResidualGenerated.K0.cnum 12 k * IntegerResidualGenerated.K0.cnum 15 k) = (-112905102123216) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 12 15
    fullFactorRow12 fullFactorRow15 full_factor_row12_query full_factor_row15_query).trans
    (by decide +kernel)

theorem full_entry_12_15 :
    IntegerResidualGenerated.K0.EntryIdentity 12 15 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 12 15
    (-815149241816210840) (-33944773290032) (-112905102123216)
    (full_gram_row12_query 15) (full_residual_row12_query 15)
    complete_dot_12_15 (by decide +kernel)

theorem complete_dot_12_16 :
    (∑ k, IntegerResidualGenerated.K0.cnum 12 k * IntegerResidualGenerated.K0.cnum 16 k) = 197798653854084 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 12 16
    fullFactorRow12 fullFactorRow16 full_factor_row12_query full_factor_row16_query).trans
    (by decide +kernel)

theorem full_entry_12_16 :
    IntegerResidualGenerated.K0.EntryIdentity 12 16 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 12 16
    1428061476628975320 96096913717068 197798653854084
    (full_gram_row12_query 16) (full_residual_row12_query 16)
    complete_dot_12_16 (by decide +kernel)

theorem complete_dot_12_17 :
    (∑ k, IntegerResidualGenerated.K0.cnum 12 k * IntegerResidualGenerated.K0.cnum 17 k) = (-88279389557227) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 12 17
    fullFactorRow12 fullFactorRow17 full_factor_row12_query full_factor_row17_query).trans
    (by decide +kernel)

theorem full_entry_12_17 :
    IntegerResidualGenerated.K0.EntryIdentity 12 17 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 12 17
    (-637357154710120020) (-1528370570529) (-88279389557227)
    (full_gram_row12_query 17) (full_residual_row12_query 17)
    complete_dot_12_17 (by decide +kernel)

theorem complete_dot_12_18 :
    (∑ k, IntegerResidualGenerated.K0.cnum 12 k * IntegerResidualGenerated.K0.cnum 18 k) = (-88279394157879) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 12 18
    fullFactorRow12 fullFactorRow18 full_factor_row12_query full_factor_row18_query).trans
    (by decide +kernel)

theorem full_entry_12_18 :
    IntegerResidualGenerated.K0.EntryIdentity 12 18 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 12 18
    (-637357154710120020) 31687292521467 (-88279394157879)
    (full_gram_row12_query 18) (full_residual_row12_query 18)
    complete_dot_12_18 (by decide +kernel)

theorem complete_dot_12_19 :
    (∑ k, IntegerResidualGenerated.K0.cnum 12 k * IntegerResidualGenerated.K0.cnum 19 k) = (-88279388978137) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 12 19
    fullFactorRow12 fullFactorRow19 full_factor_row12_query full_factor_row19_query).trans
    (by decide +kernel)

theorem full_entry_12_19 :
    IntegerResidualGenerated.K0.EntryIdentity 12 19 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 12 19
    (-637357154710120020) (-5709268917099) (-88279388978137)
    (full_gram_row12_query 19) (full_residual_row12_query 19)
    complete_dot_12_19 (by decide +kernel)

theorem complete_dot_12_20 :
    (∑ k, IntegerResidualGenerated.K0.cnum 12 k * IntegerResidualGenerated.K0.cnum 20 k) = (-65128776651909) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 12 20
    fullFactorRow12 fullFactorRow20 full_factor_row12_query full_factor_row20_query).trans
    (by decide +kernel)

theorem full_entry_12_20 :
    IntegerResidualGenerated.K0.EntryIdentity 12 20 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 12 20
    (-470215009082123910) (-25887640913343) (-65128776651909)
    (full_gram_row12_query 20) (full_residual_row12_query 20)
    complete_dot_12_20 (by decide +kernel)

theorem complete_dot_12_21 :
    (∑ k, IntegerResidualGenerated.K0.cnum 12 k * IntegerResidualGenerated.K0.cnum 21 k) = (-65128776396473) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 12 21
    fullFactorRow12 fullFactorRow21 full_factor_row12_query full_factor_row21_query).trans
    (by decide +kernel)

theorem full_entry_12_21 :
    IntegerResidualGenerated.K0.EntryIdentity 12 21 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 12 21
    (-470215009082123910) (-27731830849371) (-65128776396473)
    (full_gram_row12_query 21) (full_residual_row12_query 21)
    complete_dot_12_21 (by decide +kernel)

theorem complete_dot_12_22 :
    (∑ k, IntegerResidualGenerated.K0.cnum 12 k * IntegerResidualGenerated.K0.cnum 22 k) = (-112905103264654) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 12 22
    fullFactorRow12 fullFactorRow22 full_factor_row12_query full_factor_row22_query).trans
    (by decide +kernel)

theorem full_entry_12_22 :
    IntegerResidualGenerated.K0.EntryIdentity 12 22 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 12 22
    (-815149241816210840) (-25703850036458) (-112905103264654)
    (full_gram_row12_query 22) (full_residual_row12_query 22)
    complete_dot_12_22 (by decide +kernel)

theorem complete_dot_12_23 :
    (∑ k, IntegerResidualGenerated.K0.cnum 12 k * IntegerResidualGenerated.K0.cnum 23 k) = 197798653854084 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 12 23
    fullFactorRow12 fullFactorRow23 full_factor_row12_query full_factor_row23_query).trans
    (by decide +kernel)

theorem full_entry_12_23 :
    IntegerResidualGenerated.K0.EntryIdentity 12 23 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 12 23
    1428061476628975320 96096913717068 197798653854084
    (full_gram_row12_query 23) (full_residual_row12_query 23)
    complete_dot_12_23 (by decide +kernel)

theorem complete_dot_12_24 :
    (∑ k, IntegerResidualGenerated.K0.cnum 12 k * IntegerResidualGenerated.K0.cnum 24 k) = (-88279389557227) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 12 24
    fullFactorRow12 fullFactorRow24 full_factor_row12_query full_factor_row24_query).trans
    (by decide +kernel)

theorem full_entry_12_24 :
    IntegerResidualGenerated.K0.EntryIdentity 12 24 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 12 24
    (-637357154710120020) (-1528370570529) (-88279389557227)
    (full_gram_row12_query 24) (full_residual_row12_query 24)
    complete_dot_12_24 (by decide +kernel)

theorem complete_dot_12_25 :
    (∑ k, IntegerResidualGenerated.K0.cnum 12 k * IntegerResidualGenerated.K0.cnum 25 k) = (-88279394157879) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 12 25
    fullFactorRow12 fullFactorRow25 full_factor_row12_query full_factor_row25_query).trans
    (by decide +kernel)

theorem full_entry_12_25 :
    IntegerResidualGenerated.K0.EntryIdentity 12 25 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 12 25
    (-637357154710120020) 31687292521467 (-88279394157879)
    (full_gram_row12_query 25) (full_residual_row12_query 25)
    complete_dot_12_25 (by decide +kernel)

theorem complete_dot_12_26 :
    (∑ k, IntegerResidualGenerated.K0.cnum 12 k * IntegerResidualGenerated.K0.cnum 26 k) = (-88279388978137) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 12 26
    fullFactorRow12 fullFactorRow26 full_factor_row12_query full_factor_row26_query).trans
    (by decide +kernel)

theorem full_entry_12_26 :
    IntegerResidualGenerated.K0.EntryIdentity 12 26 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 12 26
    (-637357154710120020) (-5709268917099) (-88279388978137)
    (full_gram_row12_query 26) (full_residual_row12_query 26)
    complete_dot_12_26 (by decide +kernel)

theorem complete_dot_12_27 :
    (∑ k, IntegerResidualGenerated.K0.cnum 12 k * IntegerResidualGenerated.K0.cnum 27 k) = (-65128776651909) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 12 27
    fullFactorRow12 fullFactorRow27 full_factor_row12_query full_factor_row27_query).trans
    (by decide +kernel)

theorem full_entry_12_27 :
    IntegerResidualGenerated.K0.EntryIdentity 12 27 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 12 27
    (-470215009082123910) (-25887640913343) (-65128776651909)
    (full_gram_row12_query 27) (full_residual_row12_query 27)
    complete_dot_12_27 (by decide +kernel)

theorem complete_dot_12_28 :
    (∑ k, IntegerResidualGenerated.K0.cnum 12 k * IntegerResidualGenerated.K0.cnum 28 k) = (-65128776396473) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 12 28
    fullFactorRow12 fullFactorRow28 full_factor_row12_query full_factor_row28_query).trans
    (by decide +kernel)

theorem full_entry_12_28 :
    IntegerResidualGenerated.K0.EntryIdentity 12 28 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 12 28
    (-470215009082123910) (-27731830849371) (-65128776396473)
    (full_gram_row12_query 28) (full_residual_row12_query 28)
    complete_dot_12_28 (by decide +kernel)

theorem complete_dot_12_29 :
    (∑ k, IntegerResidualGenerated.K0.cnum 12 k * IntegerResidualGenerated.K0.cnum 29 k) = (-112905103264654) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 12 29
    fullFactorRow12 fullFactorRow29 full_factor_row12_query full_factor_row29_query).trans
    (by decide +kernel)

theorem full_entry_12_29 :
    IntegerResidualGenerated.K0.EntryIdentity 12 29 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 12 29
    (-815149241816210840) (-25703850036458) (-112905103264654)
    (full_gram_row12_query 29) (full_residual_row12_query 29)
    complete_dot_12_29 (by decide +kernel)

theorem complete_dot_12_30 :
    (∑ k, IntegerResidualGenerated.K0.cnum 12 k * IntegerResidualGenerated.K0.cnum 30 k) = 197798653854084 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 12 30
    fullFactorRow12 fullFactorRow30 full_factor_row12_query full_factor_row30_query).trans
    (by decide +kernel)

theorem full_entry_12_30 :
    IntegerResidualGenerated.K0.EntryIdentity 12 30 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 12 30
    1428061476628975320 96096913717068 197798653854084
    (full_gram_row12_query 30) (full_residual_row12_query 30)
    complete_dot_12_30 (by decide +kernel)

theorem complete_dot_12_31 :
    (∑ k, IntegerResidualGenerated.K0.cnum 12 k * IntegerResidualGenerated.K0.cnum 31 k) = (-88279389557227) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 12 31
    fullFactorRow12 fullFactorRow31 full_factor_row12_query full_factor_row31_query).trans
    (by decide +kernel)

theorem full_entry_12_31 :
    IntegerResidualGenerated.K0.EntryIdentity 12 31 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 12 31
    (-637357154710120020) (-1528370570529) (-88279389557227)
    (full_gram_row12_query 31) (full_residual_row12_query 31)
    complete_dot_12_31 (by decide +kernel)

theorem complete_dot_12_32 :
    (∑ k, IntegerResidualGenerated.K0.cnum 12 k * IntegerResidualGenerated.K0.cnum 32 k) = (-88279394157879) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 12 32
    fullFactorRow12 fullFactorRow32 full_factor_row12_query full_factor_row32_query).trans
    (by decide +kernel)

theorem full_entry_12_32 :
    IntegerResidualGenerated.K0.EntryIdentity 12 32 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 12 32
    (-637357154710120020) 31687292521467 (-88279394157879)
    (full_gram_row12_query 32) (full_residual_row12_query 32)
    complete_dot_12_32 (by decide +kernel)

theorem complete_dot_12_33 :
    (∑ k, IntegerResidualGenerated.K0.cnum 12 k * IntegerResidualGenerated.K0.cnum 33 k) = (-88279388978137) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 12 33
    fullFactorRow12 fullFactorRow33 full_factor_row12_query full_factor_row33_query).trans
    (by decide +kernel)

theorem full_entry_12_33 :
    IntegerResidualGenerated.K0.EntryIdentity 12 33 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 12 33
    (-637357154710120020) (-5709268917099) (-88279388978137)
    (full_gram_row12_query 33) (full_residual_row12_query 33)
    complete_dot_12_33 (by decide +kernel)

theorem complete_dot_12_34 :
    (∑ k, IntegerResidualGenerated.K0.cnum 12 k * IntegerResidualGenerated.K0.cnum 34 k) = (-65128776651909) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 12 34
    fullFactorRow12 fullFactorRow34 full_factor_row12_query full_factor_row34_query).trans
    (by decide +kernel)

theorem full_entry_12_34 :
    IntegerResidualGenerated.K0.EntryIdentity 12 34 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 12 34
    (-470215009082123910) (-25887640913343) (-65128776651909)
    (full_gram_row12_query 34) (full_residual_row12_query 34)
    complete_dot_12_34 (by decide +kernel)

theorem complete_dot_12_35 :
    (∑ k, IntegerResidualGenerated.K0.cnum 12 k * IntegerResidualGenerated.K0.cnum 35 k) = (-65128776396473) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 12 35
    fullFactorRow12 fullFactorRow35 full_factor_row12_query full_factor_row35_query).trans
    (by decide +kernel)

theorem full_entry_12_35 :
    IntegerResidualGenerated.K0.EntryIdentity 12 35 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 12 35
    (-470215009082123910) (-27731830849371) (-65128776396473)
    (full_gram_row12_query 35) (full_residual_row12_query 35)
    complete_dot_12_35 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
