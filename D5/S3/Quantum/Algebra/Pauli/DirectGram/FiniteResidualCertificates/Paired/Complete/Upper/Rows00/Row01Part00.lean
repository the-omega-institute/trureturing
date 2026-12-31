/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows00/Row01Part00
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows00/Row01Part00.PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.complete_dot_01_01
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row10
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row11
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Gram.Row01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Residual.Row01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Pilot

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_dot_01_01 :
    (∑ k, IntegerResidualGenerated.H0.cnum 1 k * IntegerResidualGenerated.H0.cnum 1 k) = 384830438388650 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 1 1
    fullFactorRow01 fullFactorRow01 full_factor_row01_query full_factor_row01_query).trans
    (by decide +kernel)

theorem full_entry_01_01 :
    IntegerResidualGenerated.H0.EntryIdentity 1 1 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 1 1
    739714495112656635 1917193803498466350 384830438388650
    (full_gram_row01_query 1) (full_residual_row01_query 1)
    complete_dot_01_01 (by decide +kernel)

theorem complete_dot_01_02 :
    (∑ k, IntegerResidualGenerated.H0.cnum 1 k * IntegerResidualGenerated.H0.cnum 2 k) = 108242459546314 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 1 2
    fullFactorRow01 fullFactorRow02 full_factor_row01_query full_factor_row02_query).trans
    (by decide +kernel)

theorem full_entry_01_02 :
    IntegerResidualGenerated.H0.EntryIdentity 1 2 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 1 2
    207522555943481460 4258828712886 108242459546314
    (full_gram_row01_query 2) (full_residual_row01_query 2)
    complete_dot_01_02 (by decide +kernel)

theorem complete_dot_01_03 :
    (∑ k, IntegerResidualGenerated.H0.cnum 1 k * IntegerResidualGenerated.H0.cnum 3 k) = 108242459546314 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 1 3
    fullFactorRow01 fullFactorRow03 full_factor_row01_query full_factor_row03_query).trans
    (by decide +kernel)

theorem full_entry_01_03 :
    IntegerResidualGenerated.H0.EntryIdentity 1 3 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 1 3
    207522555943481460 4258828712886 108242459546314
    (full_gram_row01_query 3) (full_residual_row01_query 3)
    complete_dot_01_03 (by decide +kernel)

theorem complete_dot_01_04 :
    (∑ k, IntegerResidualGenerated.H0.cnum 1 k * IntegerResidualGenerated.H0.cnum 4 k) = 112481453883220 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 1 4
    fullFactorRow01 fullFactorRow04 full_factor_row01_query full_factor_row04_query).trans
    (by decide +kernel)

theorem full_entry_01_04 :
    IntegerResidualGenerated.H0.EntryIdentity 1 4 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 1 4
    215649548603409804 (-7262953463220) 112481453883220
    (full_gram_row01_query 4) (full_residual_row01_query 4)
    complete_dot_01_04 (by decide +kernel)

theorem complete_dot_01_05 :
    (∑ k, IntegerResidualGenerated.H0.cnum 1 k * IntegerResidualGenerated.H0.cnum 5 k) = (-70623368895702) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 1 5
    fullFactorRow01 fullFactorRow05 full_factor_row01_query full_factor_row05_query).trans
    (by decide +kernel)

theorem full_entry_01_05 :
    IntegerResidualGenerated.H0.EntryIdentity 1 5 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 1 5
    (-135399175439062260) 18031146510102 (-70623368895702)
    (full_gram_row01_query 5) (full_residual_row01_query 5)
    complete_dot_01_05 (by decide +kernel)

theorem complete_dot_01_06 :
    (∑ k, IntegerResidualGenerated.H0.cnum 1 k * IntegerResidualGenerated.H0.cnum 6 k) = 18031326159742 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 1 6
    fullFactorRow01 fullFactorRow06 full_factor_row01_query full_factor_row06_query).trans
    (by decide +kernel)

theorem full_entry_01_06 :
    IntegerResidualGenerated.H0.EntryIdentity 1 6 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 1 6
    34569671460686817 (-5084096705142) 18031326159742
    (full_gram_row01_query 6) (full_residual_row01_query 6)
    complete_dot_01_06 (by decide +kernel)

theorem complete_dot_01_07 :
    (∑ k, IntegerResidualGenerated.H0.cnum 1 k * IntegerResidualGenerated.H0.cnum 7 k) = 18031326159742 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 1 7
    fullFactorRow01 fullFactorRow07 full_factor_row01_query full_factor_row07_query).trans
    (by decide +kernel)

theorem full_entry_01_07 :
    IntegerResidualGenerated.H0.EntryIdentity 1 7 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 1 7
    34569671460686817 (-5084096705142) 18031326159742
    (full_gram_row01_query 7) (full_residual_row01_query 7)
    complete_dot_01_07 (by decide +kernel)

theorem complete_dot_01_08 :
    (∑ k, IntegerResidualGenerated.H0.cnum 1 k * IntegerResidualGenerated.H0.cnum 8 k) = 112481453883220 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 1 8
    fullFactorRow01 fullFactorRow08 full_factor_row01_query full_factor_row08_query).trans
    (by decide +kernel)

theorem full_entry_01_08 :
    IntegerResidualGenerated.H0.EntryIdentity 1 8 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 1 8
    215649548603409804 (-7262953463220) 112481453883220
    (full_gram_row01_query 8) (full_residual_row01_query 8)
    complete_dot_01_08 (by decide +kernel)

theorem complete_dot_01_09 :
    (∑ k, IntegerResidualGenerated.H0.cnum 1 k * IntegerResidualGenerated.H0.cnum 9 k) = (-70623368895702) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 1 9
    fullFactorRow01 fullFactorRow09 full_factor_row01_query full_factor_row09_query).trans
    (by decide +kernel)

theorem full_entry_01_09 :
    IntegerResidualGenerated.H0.EntryIdentity 1 9 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 1 9
    (-135399175439062260) 18031146510102 (-70623368895702)
    (full_gram_row01_query 9) (full_residual_row01_query 9)
    complete_dot_01_09 (by decide +kernel)

theorem complete_dot_01_10 :
    (∑ k, IntegerResidualGenerated.H0.cnum 1 k * IntegerResidualGenerated.H0.cnum 10 k) = 18031326159742 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 1 10
    fullFactorRow01 fullFactorRow10 full_factor_row01_query full_factor_row10_query).trans
    (by decide +kernel)

theorem full_entry_01_10 :
    IntegerResidualGenerated.H0.EntryIdentity 1 10 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 1 10
    34569671460686817 (-5084096705142) 18031326159742
    (full_gram_row01_query 10) (full_residual_row01_query 10)
    complete_dot_01_10 (by decide +kernel)

theorem complete_dot_01_11 :
    (∑ k, IntegerResidualGenerated.H0.cnum 1 k * IntegerResidualGenerated.H0.cnum 11 k) = 18031326159742 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 1 11
    fullFactorRow01 fullFactorRow11 full_factor_row01_query full_factor_row11_query).trans
    (by decide +kernel)

theorem full_entry_01_11 :
    IntegerResidualGenerated.H0.EntryIdentity 1 11 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 1 11
    34569671460686817 (-5084096705142) 18031326159742
    (full_gram_row01_query 11) (full_residual_row01_query 11)
    complete_dot_01_11 (by decide +kernel)

theorem complete_dot_01_12 :
    (∑ k, IntegerResidualGenerated.H0.cnum 1 k * IntegerResidualGenerated.H0.cnum 12 k) = 112481453883220 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 1 12
    fullFactorRow01 fullFactorRow12 full_factor_row01_query full_factor_row12_query).trans
    (by decide +kernel)

theorem full_entry_01_12 :
    IntegerResidualGenerated.H0.EntryIdentity 1 12 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 1 12
    215649548603409804 (-7262953463220) 112481453883220
    (full_gram_row01_query 12) (full_residual_row01_query 12)
    complete_dot_01_12 (by decide +kernel)

theorem complete_dot_01_13 :
    (∑ k, IntegerResidualGenerated.H0.cnum 1 k * IntegerResidualGenerated.H0.cnum 13 k) = (-70623368895702) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 1 13
    fullFactorRow01 fullFactorRow13 full_factor_row01_query full_factor_row13_query).trans
    (by decide +kernel)

theorem full_entry_01_13 :
    IntegerResidualGenerated.H0.EntryIdentity 1 13 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 1 13
    (-135399175439062260) 18031146510102 (-70623368895702)
    (full_gram_row01_query 13) (full_residual_row01_query 13)
    complete_dot_01_13 (by decide +kernel)

theorem complete_dot_01_14 :
    (∑ k, IntegerResidualGenerated.H0.cnum 1 k * IntegerResidualGenerated.H0.cnum 14 k) = 18031326159742 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 1 14
    fullFactorRow01 fullFactorRow14 full_factor_row01_query full_factor_row14_query).trans
    (by decide +kernel)

theorem full_entry_01_14 :
    IntegerResidualGenerated.H0.EntryIdentity 1 14 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 1 14
    34569671460686817 (-5084096705142) 18031326159742
    (full_gram_row01_query 14) (full_residual_row01_query 14)
    complete_dot_01_14 (by decide +kernel)

theorem complete_dot_01_15 :
    (∑ k, IntegerResidualGenerated.H0.cnum 1 k * IntegerResidualGenerated.H0.cnum 15 k) = 18031326159742 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 1 15
    fullFactorRow01 fullFactorRow15 full_factor_row01_query full_factor_row15_query).trans
    (by decide +kernel)

theorem full_entry_01_15 :
    IntegerResidualGenerated.H0.EntryIdentity 1 15 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 1 15
    34569671460686817 (-5084096705142) 18031326159742
    (full_gram_row01_query 15) (full_residual_row01_query 15)
    complete_dot_01_15 (by decide +kernel)

theorem complete_dot_01_16 :
    (∑ k, IntegerResidualGenerated.H0.cnum 1 k * IntegerResidualGenerated.H0.cnum 16 k) = 112481453883220 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 1 16
    fullFactorRow01 fullFactorRow16 full_factor_row01_query full_factor_row16_query).trans
    (by decide +kernel)

theorem full_entry_01_16 :
    IntegerResidualGenerated.H0.EntryIdentity 1 16 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 1 16
    215649548603409804 (-7262953463220) 112481453883220
    (full_gram_row01_query 16) (full_residual_row01_query 16)
    complete_dot_01_16 (by decide +kernel)

theorem complete_dot_01_17 :
    (∑ k, IntegerResidualGenerated.H0.cnum 1 k * IntegerResidualGenerated.H0.cnum 17 k) = (-70623368895702) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 1 17
    fullFactorRow01 fullFactorRow17 full_factor_row01_query full_factor_row17_query).trans
    (by decide +kernel)

theorem full_entry_01_17 :
    IntegerResidualGenerated.H0.EntryIdentity 1 17 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 1 17
    (-135399175439062260) 18031146510102 (-70623368895702)
    (full_gram_row01_query 17) (full_residual_row01_query 17)
    complete_dot_01_17 (by decide +kernel)

theorem complete_dot_01_18 :
    (∑ k, IntegerResidualGenerated.H0.cnum 1 k * IntegerResidualGenerated.H0.cnum 18 k) = 18031326159742 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 1 18
    fullFactorRow01 fullFactorRow18 full_factor_row01_query full_factor_row18_query).trans
    (by decide +kernel)

theorem full_entry_01_18 :
    IntegerResidualGenerated.H0.EntryIdentity 1 18 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 1 18
    34569671460686817 (-5084096705142) 18031326159742
    (full_gram_row01_query 18) (full_residual_row01_query 18)
    complete_dot_01_18 (by decide +kernel)

theorem complete_dot_01_19 :
    (∑ k, IntegerResidualGenerated.H0.cnum 1 k * IntegerResidualGenerated.H0.cnum 19 k) = 18031326159742 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 1 19
    fullFactorRow01 fullFactorRow19 full_factor_row01_query full_factor_row19_query).trans
    (by decide +kernel)

theorem full_entry_01_19 :
    IntegerResidualGenerated.H0.EntryIdentity 1 19 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 1 19
    34569671460686817 (-5084096705142) 18031326159742
    (full_gram_row01_query 19) (full_residual_row01_query 19)
    complete_dot_01_19 (by decide +kernel)

theorem complete_dot_01_20 :
    (∑ k, IntegerResidualGenerated.H0.cnum 1 k * IntegerResidualGenerated.H0.cnum 20 k) = (-94683513823514) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 1 20
    fullFactorRow01 fullFactorRow20 full_factor_row01_query full_factor_row20_query).trans
    (by decide +kernel)

theorem full_entry_01_20 :
    IntegerResidualGenerated.H0.EntryIdentity 1 20 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 1 20
    (-181527332438635040) (-5052680175686) (-94683513823514)
    (full_gram_row01_query 20) (full_residual_row01_query 20)
    complete_dot_01_20 (by decide +kernel)

theorem complete_dot_01_21 :
    (∑ k, IntegerResidualGenerated.H0.cnum 1 k * IntegerResidualGenerated.H0.cnum 21 k) = (-94683513823514) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 1 21
    fullFactorRow01 fullFactorRow21 full_factor_row01_query full_factor_row21_query).trans
    (by decide +kernel)

theorem full_entry_01_21 :
    IntegerResidualGenerated.H0.EntryIdentity 1 21 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 1 21
    (-181527332438635040) (-5052680175686) (-94683513823514)
    (full_gram_row01_query 21) (full_residual_row01_query 21)
    complete_dot_01_21 (by decide +kernel)

theorem complete_dot_01_22 :
    (∑ k, IntegerResidualGenerated.H0.cnum 1 k * IntegerResidualGenerated.H0.cnum 22 k) = (-94683513823514) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 1 22
    fullFactorRow01 fullFactorRow22 full_factor_row01_query full_factor_row22_query).trans
    (by decide +kernel)

theorem full_entry_01_22 :
    IntegerResidualGenerated.H0.EntryIdentity 1 22 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 1 22
    (-181527332438635040) (-5052680175686) (-94683513823514)
    (full_gram_row01_query 22) (full_residual_row01_query 22)
    complete_dot_01_22 (by decide +kernel)

theorem complete_dot_01_23 :
    (∑ k, IntegerResidualGenerated.H0.cnum 1 k * IntegerResidualGenerated.H0.cnum 23 k) = 112481453883220 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 1 23
    fullFactorRow01 fullFactorRow23 full_factor_row01_query full_factor_row23_query).trans
    (by decide +kernel)

theorem full_entry_01_23 :
    IntegerResidualGenerated.H0.EntryIdentity 1 23 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 1 23
    215649548603409804 (-7262953463220) 112481453883220
    (full_gram_row01_query 23) (full_residual_row01_query 23)
    complete_dot_01_23 (by decide +kernel)

theorem complete_dot_01_24 :
    (∑ k, IntegerResidualGenerated.H0.cnum 1 k * IntegerResidualGenerated.H0.cnum 24 k) = (-70623368895702) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 1 24
    fullFactorRow01 fullFactorRow24 full_factor_row01_query full_factor_row24_query).trans
    (by decide +kernel)

theorem full_entry_01_24 :
    IntegerResidualGenerated.H0.EntryIdentity 1 24 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 1 24
    (-135399175439062260) 18031146510102 (-70623368895702)
    (full_gram_row01_query 24) (full_residual_row01_query 24)
    complete_dot_01_24 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_01_01 :
    (∑ k, IntegerResidualGenerated.K0.cnum 1 k * IntegerResidualGenerated.K0.cnum 1 k) = 313169562366313 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 1 1
    fullFactorRow01 fullFactorRow01 full_factor_row01_query full_factor_row01_query).trans
    (by decide +kernel)

theorem full_entry_01_01 :
    IntegerResidualGenerated.K0.EntryIdentity 1 1 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 1 1
    2268232945443962145 7219794649839438051 313169562366313
    (full_gram_row01_query 1) (full_residual_row01_query 1)
    complete_dot_01_01 (by decide +kernel)

theorem complete_dot_01_02 :
    (∑ k, IntegerResidualGenerated.K0.cnum 1 k * IntegerResidualGenerated.K0.cnum 2 k) = 160840451947793 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 1 2
    fullFactorRow01 fullFactorRow02 full_factor_row01_query full_factor_row02_query).trans
    (by decide +kernel)

theorem full_entry_01_02 :
    IntegerResidualGenerated.K0.EntryIdentity 1 2 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 1 2
    1161231628368748860 76088275549011 160840451947793
    (full_gram_row01_query 2) (full_residual_row01_query 2)
    complete_dot_01_02 (by decide +kernel)

theorem complete_dot_01_03 :
    (∑ k, IntegerResidualGenerated.K0.cnum 1 k * IntegerResidualGenerated.K0.cnum 3 k) = 160840451947793 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 1 3
    fullFactorRow01 fullFactorRow03 full_factor_row01_query full_factor_row03_query).trans
    (by decide +kernel)

theorem full_entry_01_03 :
    IntegerResidualGenerated.K0.EntryIdentity 1 3 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 1 3
    1161231628368748860 76088275549011 160840451947793
    (full_gram_row01_query 3) (full_residual_row01_query 3)
    complete_dot_01_03 (by decide +kernel)

theorem complete_dot_01_04 :
    (∑ k, IntegerResidualGenerated.K0.cnum 1 k * IntegerResidualGenerated.K0.cnum 4 k) = 197798651504841 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 1 4
    fullFactorRow01 fullFactorRow04 full_factor_row01_query full_factor_row04_query).trans
    (by decide +kernel)

theorem full_entry_01_04 :
    IntegerResidualGenerated.K0.EntryIdentity 1 4 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 1 4
    1428061476628975320 113057914898907 197798651504841
    (full_gram_row01_query 4) (full_residual_row01_query 4)
    complete_dot_01_04 (by decide +kernel)

theorem complete_dot_01_05 :
    (∑ k, IntegerResidualGenerated.K0.cnum 1 k * IntegerResidualGenerated.K0.cnum 5 k) = (-112905099451028) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 1 5
    fullFactorRow01 fullFactorRow05 full_factor_row01_query full_factor_row05_query).trans
    (by decide +kernel)

theorem full_entry_01_05 :
    IntegerResidualGenerated.K0.EntryIdentity 1 5 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 1 5
    (-815149241816210840) (-53237364063356) (-112905099451028)
    (full_gram_row01_query 5) (full_residual_row01_query 5)
    complete_dot_01_05 (by decide +kernel)

theorem complete_dot_01_06 :
    (∑ k, IntegerResidualGenerated.K0.cnum 1 k * IntegerResidualGenerated.K0.cnum 6 k) = (-65128779789300) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 1 6
    fullFactorRow01 fullFactorRow06 full_factor_row01_query full_factor_row06_query).trans
    (by decide +kernel)

theorem full_entry_01_06 :
    IntegerResidualGenerated.K0.EntryIdentity 1 6 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 1 6
    (-470215009082123910) (-3236390081100) (-65128779789300)
    (full_gram_row01_query 6) (full_residual_row01_query 6)
    complete_dot_01_06 (by decide +kernel)

theorem complete_dot_01_07 :
    (∑ k, IntegerResidualGenerated.K0.cnum 1 k * IntegerResidualGenerated.K0.cnum 7 k) = (-65128779789300) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 1 7
    fullFactorRow01 fullFactorRow07 full_factor_row01_query full_factor_row07_query).trans
    (by decide +kernel)

theorem full_entry_01_07 :
    IntegerResidualGenerated.K0.EntryIdentity 1 7 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 1 7
    (-470215009082123910) (-3236390081100) (-65128779789300)
    (full_gram_row01_query 7) (full_residual_row01_query 7)
    complete_dot_01_07 (by decide +kernel)

theorem complete_dot_01_08 :
    (∑ k, IntegerResidualGenerated.K0.cnum 1 k * IntegerResidualGenerated.K0.cnum 8 k) = 197798651504841 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 1 8
    fullFactorRow01 fullFactorRow08 full_factor_row01_query full_factor_row08_query).trans
    (by decide +kernel)

theorem full_entry_01_08 :
    IntegerResidualGenerated.K0.EntryIdentity 1 8 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 1 8
    1428061476628975320 113057914898907 197798651504841
    (full_gram_row01_query 8) (full_residual_row01_query 8)
    complete_dot_01_08 (by decide +kernel)

theorem complete_dot_01_09 :
    (∑ k, IntegerResidualGenerated.K0.cnum 1 k * IntegerResidualGenerated.K0.cnum 9 k) = (-112905099451028) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 1 9
    fullFactorRow01 fullFactorRow09 full_factor_row01_query full_factor_row09_query).trans
    (by decide +kernel)

theorem full_entry_01_09 :
    IntegerResidualGenerated.K0.EntryIdentity 1 9 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 1 9
    (-815149241816210840) (-53237364063356) (-112905099451028)
    (full_gram_row01_query 9) (full_residual_row01_query 9)
    complete_dot_01_09 (by decide +kernel)

theorem complete_dot_01_10 :
    (∑ k, IntegerResidualGenerated.K0.cnum 1 k * IntegerResidualGenerated.K0.cnum 10 k) = (-65128779789300) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 1 10
    fullFactorRow01 fullFactorRow10 full_factor_row01_query full_factor_row10_query).trans
    (by decide +kernel)

theorem full_entry_01_10 :
    IntegerResidualGenerated.K0.EntryIdentity 1 10 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 1 10
    (-470215009082123910) (-3236390081100) (-65128779789300)
    (full_gram_row01_query 10) (full_residual_row01_query 10)
    complete_dot_01_10 (by decide +kernel)

theorem complete_dot_01_11 :
    (∑ k, IntegerResidualGenerated.K0.cnum 1 k * IntegerResidualGenerated.K0.cnum 11 k) = (-65128779789300) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 1 11
    fullFactorRow01 fullFactorRow11 full_factor_row01_query full_factor_row11_query).trans
    (by decide +kernel)

theorem full_entry_01_11 :
    IntegerResidualGenerated.K0.EntryIdentity 1 11 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 1 11
    (-470215009082123910) (-3236390081100) (-65128779789300)
    (full_gram_row01_query 11) (full_residual_row01_query 11)
    complete_dot_01_11 (by decide +kernel)

theorem complete_dot_01_12 :
    (∑ k, IntegerResidualGenerated.K0.cnum 1 k * IntegerResidualGenerated.K0.cnum 12 k) = 197798651504841 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 1 12
    fullFactorRow01 fullFactorRow12 full_factor_row01_query full_factor_row12_query).trans
    (by decide +kernel)

theorem full_entry_01_12 :
    IntegerResidualGenerated.K0.EntryIdentity 1 12 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 1 12
    1428061476628975320 113057914898907 197798651504841
    (full_gram_row01_query 12) (full_residual_row01_query 12)
    complete_dot_01_12 (by decide +kernel)

theorem complete_dot_01_13 :
    (∑ k, IntegerResidualGenerated.K0.cnum 1 k * IntegerResidualGenerated.K0.cnum 13 k) = (-112905099451028) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 1 13
    fullFactorRow01 fullFactorRow13 full_factor_row01_query full_factor_row13_query).trans
    (by decide +kernel)

theorem full_entry_01_13 :
    IntegerResidualGenerated.K0.EntryIdentity 1 13 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 1 13
    (-815149241816210840) (-53237364063356) (-112905099451028)
    (full_gram_row01_query 13) (full_residual_row01_query 13)
    complete_dot_01_13 (by decide +kernel)

theorem complete_dot_01_14 :
    (∑ k, IntegerResidualGenerated.K0.cnum 1 k * IntegerResidualGenerated.K0.cnum 14 k) = (-65128779789300) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 1 14
    fullFactorRow01 fullFactorRow14 full_factor_row01_query full_factor_row14_query).trans
    (by decide +kernel)

theorem full_entry_01_14 :
    IntegerResidualGenerated.K0.EntryIdentity 1 14 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 1 14
    (-470215009082123910) (-3236390081100) (-65128779789300)
    (full_gram_row01_query 14) (full_residual_row01_query 14)
    complete_dot_01_14 (by decide +kernel)

theorem complete_dot_01_15 :
    (∑ k, IntegerResidualGenerated.K0.cnum 1 k * IntegerResidualGenerated.K0.cnum 15 k) = (-65128779789300) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 1 15
    fullFactorRow01 fullFactorRow15 full_factor_row01_query full_factor_row15_query).trans
    (by decide +kernel)

theorem full_entry_01_15 :
    IntegerResidualGenerated.K0.EntryIdentity 1 15 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 1 15
    (-470215009082123910) (-3236390081100) (-65128779789300)
    (full_gram_row01_query 15) (full_residual_row01_query 15)
    complete_dot_01_15 (by decide +kernel)

theorem complete_dot_01_16 :
    (∑ k, IntegerResidualGenerated.K0.cnum 1 k * IntegerResidualGenerated.K0.cnum 16 k) = 197798651504841 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 1 16
    fullFactorRow01 fullFactorRow16 full_factor_row01_query full_factor_row16_query).trans
    (by decide +kernel)

theorem full_entry_01_16 :
    IntegerResidualGenerated.K0.EntryIdentity 1 16 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 1 16
    1428061476628975320 113057914898907 197798651504841
    (full_gram_row01_query 16) (full_residual_row01_query 16)
    complete_dot_01_16 (by decide +kernel)

theorem complete_dot_01_17 :
    (∑ k, IntegerResidualGenerated.K0.cnum 1 k * IntegerResidualGenerated.K0.cnum 17 k) = (-112905099451028) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 1 17
    fullFactorRow01 fullFactorRow17 full_factor_row01_query full_factor_row17_query).trans
    (by decide +kernel)

theorem full_entry_01_17 :
    IntegerResidualGenerated.K0.EntryIdentity 1 17 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 1 17
    (-815149241816210840) (-53237364063356) (-112905099451028)
    (full_gram_row01_query 17) (full_residual_row01_query 17)
    complete_dot_01_17 (by decide +kernel)

theorem complete_dot_01_18 :
    (∑ k, IntegerResidualGenerated.K0.cnum 1 k * IntegerResidualGenerated.K0.cnum 18 k) = (-65128779789300) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 1 18
    fullFactorRow01 fullFactorRow18 full_factor_row01_query full_factor_row18_query).trans
    (by decide +kernel)

theorem full_entry_01_18 :
    IntegerResidualGenerated.K0.EntryIdentity 1 18 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 1 18
    (-470215009082123910) (-3236390081100) (-65128779789300)
    (full_gram_row01_query 18) (full_residual_row01_query 18)
    complete_dot_01_18 (by decide +kernel)

theorem complete_dot_01_19 :
    (∑ k, IntegerResidualGenerated.K0.cnum 1 k * IntegerResidualGenerated.K0.cnum 19 k) = (-65128779789300) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 1 19
    fullFactorRow01 fullFactorRow19 full_factor_row01_query full_factor_row19_query).trans
    (by decide +kernel)

theorem full_entry_01_19 :
    IntegerResidualGenerated.K0.EntryIdentity 1 19 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 1 19
    (-470215009082123910) (-3236390081100) (-65128779789300)
    (full_gram_row01_query 19) (full_residual_row01_query 19)
    complete_dot_01_19 (by decide +kernel)

theorem complete_dot_01_20 :
    (∑ k, IntegerResidualGenerated.K0.cnum 1 k * IntegerResidualGenerated.K0.cnum 20 k) = (-88279386636472) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 1 20
    fullFactorRow01 fullFactorRow20 full_factor_row01_query full_factor_row20_query).trans
    (by decide +kernel)

theorem full_entry_01_20 :
    IntegerResidualGenerated.K0.EntryIdentity 1 20 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 1 20
    (-637357154710120020) (-22615558659144) (-88279386636472)
    (full_gram_row01_query 20) (full_residual_row01_query 20)
    complete_dot_01_20 (by decide +kernel)

theorem complete_dot_01_21 :
    (∑ k, IntegerResidualGenerated.K0.cnum 1 k * IntegerResidualGenerated.K0.cnum 21 k) = (-88279386636472) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 1 21
    fullFactorRow01 fullFactorRow21 full_factor_row01_query full_factor_row21_query).trans
    (by decide +kernel)

theorem full_entry_01_21 :
    IntegerResidualGenerated.K0.EntryIdentity 1 21 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 1 21
    (-637357154710120020) (-22615558659144) (-88279386636472)
    (full_gram_row01_query 21) (full_residual_row01_query 21)
    complete_dot_01_21 (by decide +kernel)

theorem complete_dot_01_22 :
    (∑ k, IntegerResidualGenerated.K0.cnum 1 k * IntegerResidualGenerated.K0.cnum 22 k) = (-88279386636472) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 1 22
    fullFactorRow01 fullFactorRow22 full_factor_row01_query full_factor_row22_query).trans
    (by decide +kernel)

theorem full_entry_01_22 :
    IntegerResidualGenerated.K0.EntryIdentity 1 22 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 1 22
    (-637357154710120020) (-22615558659144) (-88279386636472)
    (full_gram_row01_query 22) (full_residual_row01_query 22)
    complete_dot_01_22 (by decide +kernel)

theorem complete_dot_01_23 :
    (∑ k, IntegerResidualGenerated.K0.cnum 1 k * IntegerResidualGenerated.K0.cnum 23 k) = 197798651504841 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 1 23
    fullFactorRow01 fullFactorRow23 full_factor_row01_query full_factor_row23_query).trans
    (by decide +kernel)

theorem full_entry_01_23 :
    IntegerResidualGenerated.K0.EntryIdentity 1 23 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 1 23
    1428061476628975320 113057914898907 197798651504841
    (full_gram_row01_query 23) (full_residual_row01_query 23)
    complete_dot_01_23 (by decide +kernel)

theorem complete_dot_01_24 :
    (∑ k, IntegerResidualGenerated.K0.cnum 1 k * IntegerResidualGenerated.K0.cnum 24 k) = (-112905099451028) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 1 24
    fullFactorRow01 fullFactorRow24 full_factor_row01_query full_factor_row24_query).trans
    (by decide +kernel)

theorem full_entry_01_24 :
    IntegerResidualGenerated.K0.EntryIdentity 1 24 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 1 24
    (-815149241816210840) (-53237364063356) (-112905099451028)
    (full_gram_row01_query 24) (full_residual_row01_query 24)
    complete_dot_01_24 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
