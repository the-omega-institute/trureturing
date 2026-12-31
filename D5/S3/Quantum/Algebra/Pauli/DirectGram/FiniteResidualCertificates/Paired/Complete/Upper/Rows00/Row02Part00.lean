/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows00/Row02Part00
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows00/Row02Part00.PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.complete_dot_02_02
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row25
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Gram.Row02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Residual.Row02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Pilot

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_dot_02_02 :
    (∑ k, IntegerResidualGenerated.H0.cnum 2 k * IntegerResidualGenerated.H0.cnum 2 k) = 384830432691754 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 2 2
    fullFactorRow02 fullFactorRow02 full_factor_row02_query full_factor_row02_query).trans
    (by decide +kernel)

theorem full_entry_02_02 :
    IntegerResidualGenerated.H0.EntryIdentity 2 2 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 2 2
    739714495112656635 1917204725593174446 384830432691754
    (full_gram_row02_query 2) (full_residual_row02_query 2)
    complete_dot_02_02 (by decide +kernel)

theorem complete_dot_02_03 :
    (∑ k, IntegerResidualGenerated.H0.cnum 2 k * IntegerResidualGenerated.H0.cnum 3 k) = 108242459337514 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 2 3
    fullFactorRow02 fullFactorRow03 full_factor_row02_query full_factor_row03_query).trans
    (by decide +kernel)

theorem full_entry_02_03 :
    IntegerResidualGenerated.H0.EntryIdentity 2 3 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 2 3
    207522555943481460 4659140281686 108242459337514
    (full_gram_row02_query 3) (full_residual_row02_query 3)
    complete_dot_02_03 (by decide +kernel)

theorem complete_dot_02_04 :
    (∑ k, IntegerResidualGenerated.H0.cnum 2 k * IntegerResidualGenerated.H0.cnum 4 k) = 112481444066044 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 2 4
    fullFactorRow02 fullFactorRow04 full_factor_row02_query full_factor_row04_query).trans
    (by decide +kernel)

theorem full_entry_02_04 :
    IntegerResidualGenerated.H0.EntryIdentity 2 4 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 2 4
    215649548603409804 11558546181156 112481444066044
    (full_gram_row02_query 4) (full_residual_row02_query 4)
    complete_dot_02_04 (by decide +kernel)

theorem complete_dot_02_05 :
    (∑ k, IntegerResidualGenerated.H0.cnum 2 k * IntegerResidualGenerated.H0.cnum 5 k) = 18031326906610 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 2 5
    fullFactorRow02 fullFactorRow05 full_factor_row02_query full_factor_row05_query).trans
    (by decide +kernel)

theorem full_entry_02_05 :
    IntegerResidualGenerated.H0.EntryIdentity 2 5 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 2 5
    34569671460686817 (-6515992781610) 18031326906610
    (full_gram_row02_query 5) (full_residual_row02_query 5)
    complete_dot_02_05 (by decide +kernel)

theorem complete_dot_02_06 :
    (∑ k, IntegerResidualGenerated.H0.cnum 2 k * IntegerResidualGenerated.H0.cnum 6 k) = (-70623363519170) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 2 6
    fullFactorRow02 fullFactorRow06 full_factor_row02_query full_factor_row06_query).trans
    (by decide +kernel)

theorem full_entry_02_06 :
    IntegerResidualGenerated.H0.EntryIdentity 2 6 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 2 6
    (-135399175439062260) 7723253983170 (-70623363519170)
    (full_gram_row02_query 6) (full_residual_row02_query 6)
    complete_dot_02_06 (by decide +kernel)

theorem complete_dot_02_07 :
    (∑ k, IntegerResidualGenerated.H0.cnum 2 k * IntegerResidualGenerated.H0.cnum 7 k) = 18031319035390 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 2 7
    fullFactorRow02 fullFactorRow07 full_factor_row02_query full_factor_row07_query).trans
    (by decide +kernel)

theorem full_entry_02_07 :
    IntegerResidualGenerated.H0.EntryIdentity 2 7 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 2 7
    34569671460686817 8574718073610 18031319035390
    (full_gram_row02_query 7) (full_residual_row02_query 7)
    complete_dot_02_07 (by decide +kernel)

theorem complete_dot_02_08 :
    (∑ k, IntegerResidualGenerated.H0.cnum 2 k * IntegerResidualGenerated.H0.cnum 8 k) = 112481444066044 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 2 8
    fullFactorRow02 fullFactorRow08 full_factor_row02_query full_factor_row08_query).trans
    (by decide +kernel)

theorem full_entry_02_08 :
    IntegerResidualGenerated.H0.EntryIdentity 2 8 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 2 8
    215649548603409804 11558546181156 112481444066044
    (full_gram_row02_query 8) (full_residual_row02_query 8)
    complete_dot_02_08 (by decide +kernel)

theorem complete_dot_02_09 :
    (∑ k, IntegerResidualGenerated.H0.cnum 2 k * IntegerResidualGenerated.H0.cnum 9 k) = 18031326906610 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 2 9
    fullFactorRow02 fullFactorRow09 full_factor_row02_query full_factor_row09_query).trans
    (by decide +kernel)

theorem full_entry_02_09 :
    IntegerResidualGenerated.H0.EntryIdentity 2 9 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 2 9
    34569671460686817 (-6515992781610) 18031326906610
    (full_gram_row02_query 9) (full_residual_row02_query 9)
    complete_dot_02_09 (by decide +kernel)

theorem complete_dot_02_10 :
    (∑ k, IntegerResidualGenerated.H0.cnum 2 k * IntegerResidualGenerated.H0.cnum 10 k) = (-70623363519170) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 2 10
    fullFactorRow02 fullFactorRow10 full_factor_row02_query full_factor_row10_query).trans
    (by decide +kernel)

theorem full_entry_02_10 :
    IntegerResidualGenerated.H0.EntryIdentity 2 10 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 2 10
    (-135399175439062260) 7723253983170 (-70623363519170)
    (full_gram_row02_query 10) (full_residual_row02_query 10)
    complete_dot_02_10 (by decide +kernel)

theorem complete_dot_02_11 :
    (∑ k, IntegerResidualGenerated.H0.cnum 2 k * IntegerResidualGenerated.H0.cnum 11 k) = 18031319035390 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 2 11
    fullFactorRow02 fullFactorRow11 full_factor_row02_query full_factor_row11_query).trans
    (by decide +kernel)

theorem full_entry_02_11 :
    IntegerResidualGenerated.H0.EntryIdentity 2 11 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 2 11
    34569671460686817 8574718073610 18031319035390
    (full_gram_row02_query 11) (full_residual_row02_query 11)
    complete_dot_02_11 (by decide +kernel)

theorem complete_dot_02_12 :
    (∑ k, IntegerResidualGenerated.H0.cnum 2 k * IntegerResidualGenerated.H0.cnum 12 k) = 112481444066044 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 2 12
    fullFactorRow02 fullFactorRow12 full_factor_row02_query full_factor_row12_query).trans
    (by decide +kernel)

theorem full_entry_02_12 :
    IntegerResidualGenerated.H0.EntryIdentity 2 12 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 2 12
    215649548603409804 11558546181156 112481444066044
    (full_gram_row02_query 12) (full_residual_row02_query 12)
    complete_dot_02_12 (by decide +kernel)

theorem complete_dot_02_13 :
    (∑ k, IntegerResidualGenerated.H0.cnum 2 k * IntegerResidualGenerated.H0.cnum 13 k) = 18031326906610 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 2 13
    fullFactorRow02 fullFactorRow13 full_factor_row02_query full_factor_row13_query).trans
    (by decide +kernel)

theorem full_entry_02_13 :
    IntegerResidualGenerated.H0.EntryIdentity 2 13 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 2 13
    34569671460686817 (-6515992781610) 18031326906610
    (full_gram_row02_query 13) (full_residual_row02_query 13)
    complete_dot_02_13 (by decide +kernel)

theorem complete_dot_02_14 :
    (∑ k, IntegerResidualGenerated.H0.cnum 2 k * IntegerResidualGenerated.H0.cnum 14 k) = (-70623363519170) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 2 14
    fullFactorRow02 fullFactorRow14 full_factor_row02_query full_factor_row14_query).trans
    (by decide +kernel)

theorem full_entry_02_14 :
    IntegerResidualGenerated.H0.EntryIdentity 2 14 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 2 14
    (-135399175439062260) 7723253983170 (-70623363519170)
    (full_gram_row02_query 14) (full_residual_row02_query 14)
    complete_dot_02_14 (by decide +kernel)

theorem complete_dot_02_15 :
    (∑ k, IntegerResidualGenerated.H0.cnum 2 k * IntegerResidualGenerated.H0.cnum 15 k) = 18031319035390 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 2 15
    fullFactorRow02 fullFactorRow15 full_factor_row02_query full_factor_row15_query).trans
    (by decide +kernel)

theorem full_entry_02_15 :
    IntegerResidualGenerated.H0.EntryIdentity 2 15 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 2 15
    34569671460686817 8574718073610 18031319035390
    (full_gram_row02_query 15) (full_residual_row02_query 15)
    complete_dot_02_15 (by decide +kernel)

theorem complete_dot_02_16 :
    (∑ k, IntegerResidualGenerated.H0.cnum 2 k * IntegerResidualGenerated.H0.cnum 16 k) = 112481444066044 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 2 16
    fullFactorRow02 fullFactorRow16 full_factor_row02_query full_factor_row16_query).trans
    (by decide +kernel)

theorem full_entry_02_16 :
    IntegerResidualGenerated.H0.EntryIdentity 2 16 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 2 16
    215649548603409804 11558546181156 112481444066044
    (full_gram_row02_query 16) (full_residual_row02_query 16)
    complete_dot_02_16 (by decide +kernel)

theorem complete_dot_02_17 :
    (∑ k, IntegerResidualGenerated.H0.cnum 2 k * IntegerResidualGenerated.H0.cnum 17 k) = 18031326906610 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 2 17
    fullFactorRow02 fullFactorRow17 full_factor_row02_query full_factor_row17_query).trans
    (by decide +kernel)

theorem full_entry_02_17 :
    IntegerResidualGenerated.H0.EntryIdentity 2 17 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 2 17
    34569671460686817 (-6515992781610) 18031326906610
    (full_gram_row02_query 17) (full_residual_row02_query 17)
    complete_dot_02_17 (by decide +kernel)

theorem complete_dot_02_18 :
    (∑ k, IntegerResidualGenerated.H0.cnum 2 k * IntegerResidualGenerated.H0.cnum 18 k) = (-70623363519170) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 2 18
    fullFactorRow02 fullFactorRow18 full_factor_row02_query full_factor_row18_query).trans
    (by decide +kernel)

theorem full_entry_02_18 :
    IntegerResidualGenerated.H0.EntryIdentity 2 18 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 2 18
    (-135399175439062260) 7723253983170 (-70623363519170)
    (full_gram_row02_query 18) (full_residual_row02_query 18)
    complete_dot_02_18 (by decide +kernel)

theorem complete_dot_02_19 :
    (∑ k, IntegerResidualGenerated.H0.cnum 2 k * IntegerResidualGenerated.H0.cnum 19 k) = 18031319035390 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 2 19
    fullFactorRow02 fullFactorRow19 full_factor_row02_query full_factor_row19_query).trans
    (by decide +kernel)

theorem full_entry_02_19 :
    IntegerResidualGenerated.H0.EntryIdentity 2 19 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 2 19
    34569671460686817 8574718073610 18031319035390
    (full_gram_row02_query 19) (full_residual_row02_query 19)
    complete_dot_02_19 (by decide +kernel)

theorem complete_dot_02_20 :
    (∑ k, IntegerResidualGenerated.H0.cnum 2 k * IntegerResidualGenerated.H0.cnum 20 k) = (-94683518436770) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 2 20
    fullFactorRow02 fullFactorRow20 full_factor_row02_query full_factor_row20_query).trans
    (by decide +kernel)

theorem full_entry_02_20 :
    IntegerResidualGenerated.H0.EntryIdentity 2 20 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 2 20
    (-181527332438635040) 3791858840770 (-94683518436770)
    (full_gram_row02_query 20) (full_residual_row02_query 20)
    complete_dot_02_20 (by decide +kernel)

theorem complete_dot_02_21 :
    (∑ k, IntegerResidualGenerated.H0.cnum 2 k * IntegerResidualGenerated.H0.cnum 21 k) = (-94683518436770) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 2 21
    fullFactorRow02 fullFactorRow21 full_factor_row02_query full_factor_row21_query).trans
    (by decide +kernel)

theorem full_entry_02_21 :
    IntegerResidualGenerated.H0.EntryIdentity 2 21 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 2 21
    (-181527332438635040) 3791858840770 (-94683518436770)
    (full_gram_row02_query 21) (full_residual_row02_query 21)
    complete_dot_02_21 (by decide +kernel)

theorem complete_dot_02_22 :
    (∑ k, IntegerResidualGenerated.H0.cnum 2 k * IntegerResidualGenerated.H0.cnum 22 k) = (-94683518436770) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 2 22
    fullFactorRow02 fullFactorRow22 full_factor_row02_query full_factor_row22_query).trans
    (by decide +kernel)

theorem full_entry_02_22 :
    IntegerResidualGenerated.H0.EntryIdentity 2 22 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 2 22
    (-181527332438635040) 3791858840770 (-94683518436770)
    (full_gram_row02_query 22) (full_residual_row02_query 22)
    complete_dot_02_22 (by decide +kernel)

theorem complete_dot_02_23 :
    (∑ k, IntegerResidualGenerated.H0.cnum 2 k * IntegerResidualGenerated.H0.cnum 23 k) = 112481444066044 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 2 23
    fullFactorRow02 fullFactorRow23 full_factor_row02_query full_factor_row23_query).trans
    (by decide +kernel)

theorem full_entry_02_23 :
    IntegerResidualGenerated.H0.EntryIdentity 2 23 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 2 23
    215649548603409804 11558546181156 112481444066044
    (full_gram_row02_query 23) (full_residual_row02_query 23)
    complete_dot_02_23 (by decide +kernel)

theorem complete_dot_02_24 :
    (∑ k, IntegerResidualGenerated.H0.cnum 2 k * IntegerResidualGenerated.H0.cnum 24 k) = 18031326906610 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 2 24
    fullFactorRow02 fullFactorRow24 full_factor_row02_query full_factor_row24_query).trans
    (by decide +kernel)

theorem full_entry_02_24 :
    IntegerResidualGenerated.H0.EntryIdentity 2 24 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 2 24
    34569671460686817 (-6515992781610) 18031326906610
    (full_gram_row02_query 24) (full_residual_row02_query 24)
    complete_dot_02_24 (by decide +kernel)

theorem complete_dot_02_25 :
    (∑ k, IntegerResidualGenerated.H0.cnum 2 k * IntegerResidualGenerated.H0.cnum 25 k) = (-70623363519170) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 2 25
    fullFactorRow02 fullFactorRow25 full_factor_row02_query full_factor_row25_query).trans
    (by decide +kernel)

theorem full_entry_02_25 :
    IntegerResidualGenerated.H0.EntryIdentity 2 25 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 2 25
    (-135399175439062260) 7723253983170 (-70623363519170)
    (full_gram_row02_query 25) (full_residual_row02_query 25)
    complete_dot_02_25 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_02_02 :
    (∑ k, IntegerResidualGenerated.K0.cnum 2 k * IntegerResidualGenerated.K0.cnum 2 k) = 313169557634657 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 2 2
    fullFactorRow02 fullFactorRow02 full_factor_row02_query full_factor_row02_query).trans
    (by decide +kernel)

theorem full_entry_02_02 :
    IntegerResidualGenerated.K0.EntryIdentity 2 2 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 2 2
    2268232945443962145 7219828811321672139 313169557634657
    (full_gram_row02_query 2) (full_residual_row02_query 2)
    complete_dot_02_02 (by decide +kernel)

theorem complete_dot_02_03 :
    (∑ k, IntegerResidualGenerated.K0.cnum 2 k * IntegerResidualGenerated.K0.cnum 3 k) = 160840448867105 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 2 3
    fullFactorRow02 fullFactorRow03 full_factor_row02_query full_factor_row03_query).trans
    (by decide +kernel)

theorem full_entry_02_03 :
    IntegerResidualGenerated.K0.EntryIdentity 2 3 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 2 3
    1161231628368748860 98330143592835 160840448867105
    (full_gram_row02_query 3) (full_residual_row02_query 3)
    complete_dot_02_03 (by decide +kernel)

theorem complete_dot_02_04 :
    (∑ k, IntegerResidualGenerated.K0.cnum 2 k * IntegerResidualGenerated.K0.cnum 4 k) = 197798660874979 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 2 4
    fullFactorRow02 fullFactorRow04 full_factor_row02_query full_factor_row04_query).trans
    (by decide +kernel)

theorem full_entry_02_04 :
    IntegerResidualGenerated.K0.EntryIdentity 2 4 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 2 4
    1428061476628975320 45407645560233 197798660874979
    (full_gram_row02_query 4) (full_residual_row02_query 4)
    complete_dot_02_04 (by decide +kernel)

theorem complete_dot_02_05 :
    (∑ k, IntegerResidualGenerated.K0.cnum 2 k * IntegerResidualGenerated.K0.cnum 5 k) = (-65128782677984) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 2 5
    fullFactorRow02 fullFactorRow05 full_factor_row02_query full_factor_row05_query).trans
    (by decide +kernel)

theorem full_entry_02_05 :
    IntegerResidualGenerated.K0.EntryIdentity 2 5 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 2 5
    (-470215009082123910) 17619252667632 (-65128782677984)
    (full_gram_row02_query 5) (full_residual_row02_query 5)
    complete_dot_02_05 (by decide +kernel)

theorem complete_dot_02_06 :
    (∑ k, IntegerResidualGenerated.K0.cnum 2 k * IntegerResidualGenerated.K0.cnum 6 k) = (-112905099183986) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 2 6
    fullFactorRow02 fullFactorRow06 full_factor_row02_query full_factor_row06_query).trans
    (by decide +kernel)

theorem full_entry_02_06 :
    IntegerResidualGenerated.K0.EntryIdentity 2 6 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 2 6
    (-815149241816210840) (-55165346684822) (-112905099183986)
    (full_gram_row02_query 6) (full_residual_row02_query 6)
    complete_dot_02_06 (by decide +kernel)

theorem complete_dot_02_07 :
    (∑ k, IntegerResidualGenerated.K0.cnum 2 k * IntegerResidualGenerated.K0.cnum 7 k) = (-65128780336696) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 2 7
    fullFactorRow02 fullFactorRow07 full_factor_row02_query full_factor_row07_query).trans
    (by decide +kernel)

theorem full_entry_02_07 :
    IntegerResidualGenerated.K0.EntryIdentity 2 7 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 2 7
    (-470215009082123910) 715684780008 (-65128780336696)
    (full_gram_row02_query 7) (full_residual_row02_query 7)
    complete_dot_02_07 (by decide +kernel)

theorem complete_dot_02_08 :
    (∑ k, IntegerResidualGenerated.K0.cnum 2 k * IntegerResidualGenerated.K0.cnum 8 k) = 197798660874979 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 2 8
    fullFactorRow02 fullFactorRow08 full_factor_row02_query full_factor_row08_query).trans
    (by decide +kernel)

theorem full_entry_02_08 :
    IntegerResidualGenerated.K0.EntryIdentity 2 8 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 2 8
    1428061476628975320 45407645560233 197798660874979
    (full_gram_row02_query 8) (full_residual_row02_query 8)
    complete_dot_02_08 (by decide +kernel)

theorem complete_dot_02_09 :
    (∑ k, IntegerResidualGenerated.K0.cnum 2 k * IntegerResidualGenerated.K0.cnum 9 k) = (-65128782677984) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 2 9
    fullFactorRow02 fullFactorRow09 full_factor_row02_query full_factor_row09_query).trans
    (by decide +kernel)

theorem full_entry_02_09 :
    IntegerResidualGenerated.K0.EntryIdentity 2 9 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 2 9
    (-470215009082123910) 17619252667632 (-65128782677984)
    (full_gram_row02_query 9) (full_residual_row02_query 9)
    complete_dot_02_09 (by decide +kernel)

theorem complete_dot_02_10 :
    (∑ k, IntegerResidualGenerated.K0.cnum 2 k * IntegerResidualGenerated.K0.cnum 10 k) = (-112905099183986) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 2 10
    fullFactorRow02 fullFactorRow10 full_factor_row02_query full_factor_row10_query).trans
    (by decide +kernel)

theorem full_entry_02_10 :
    IntegerResidualGenerated.K0.EntryIdentity 2 10 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 2 10
    (-815149241816210840) (-55165346684822) (-112905099183986)
    (full_gram_row02_query 10) (full_residual_row02_query 10)
    complete_dot_02_10 (by decide +kernel)

theorem complete_dot_02_11 :
    (∑ k, IntegerResidualGenerated.K0.cnum 2 k * IntegerResidualGenerated.K0.cnum 11 k) = (-65128780336696) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 2 11
    fullFactorRow02 fullFactorRow11 full_factor_row02_query full_factor_row11_query).trans
    (by decide +kernel)

theorem full_entry_02_11 :
    IntegerResidualGenerated.K0.EntryIdentity 2 11 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 2 11
    (-470215009082123910) 715684780008 (-65128780336696)
    (full_gram_row02_query 11) (full_residual_row02_query 11)
    complete_dot_02_11 (by decide +kernel)

theorem complete_dot_02_12 :
    (∑ k, IntegerResidualGenerated.K0.cnum 2 k * IntegerResidualGenerated.K0.cnum 12 k) = 197798660874979 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 2 12
    fullFactorRow02 fullFactorRow12 full_factor_row02_query full_factor_row12_query).trans
    (by decide +kernel)

theorem full_entry_02_12 :
    IntegerResidualGenerated.K0.EntryIdentity 2 12 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 2 12
    1428061476628975320 45407645560233 197798660874979
    (full_gram_row02_query 12) (full_residual_row02_query 12)
    complete_dot_02_12 (by decide +kernel)

theorem complete_dot_02_13 :
    (∑ k, IntegerResidualGenerated.K0.cnum 2 k * IntegerResidualGenerated.K0.cnum 13 k) = (-65128782677984) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 2 13
    fullFactorRow02 fullFactorRow13 full_factor_row02_query full_factor_row13_query).trans
    (by decide +kernel)

theorem full_entry_02_13 :
    IntegerResidualGenerated.K0.EntryIdentity 2 13 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 2 13
    (-470215009082123910) 17619252667632 (-65128782677984)
    (full_gram_row02_query 13) (full_residual_row02_query 13)
    complete_dot_02_13 (by decide +kernel)

theorem complete_dot_02_14 :
    (∑ k, IntegerResidualGenerated.K0.cnum 2 k * IntegerResidualGenerated.K0.cnum 14 k) = (-112905099183986) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 2 14
    fullFactorRow02 fullFactorRow14 full_factor_row02_query full_factor_row14_query).trans
    (by decide +kernel)

theorem full_entry_02_14 :
    IntegerResidualGenerated.K0.EntryIdentity 2 14 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 2 14
    (-815149241816210840) (-55165346684822) (-112905099183986)
    (full_gram_row02_query 14) (full_residual_row02_query 14)
    complete_dot_02_14 (by decide +kernel)

theorem complete_dot_02_15 :
    (∑ k, IntegerResidualGenerated.K0.cnum 2 k * IntegerResidualGenerated.K0.cnum 15 k) = (-65128780336696) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 2 15
    fullFactorRow02 fullFactorRow15 full_factor_row02_query full_factor_row15_query).trans
    (by decide +kernel)

theorem full_entry_02_15 :
    IntegerResidualGenerated.K0.EntryIdentity 2 15 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 2 15
    (-470215009082123910) 715684780008 (-65128780336696)
    (full_gram_row02_query 15) (full_residual_row02_query 15)
    complete_dot_02_15 (by decide +kernel)

theorem complete_dot_02_16 :
    (∑ k, IntegerResidualGenerated.K0.cnum 2 k * IntegerResidualGenerated.K0.cnum 16 k) = 197798660874979 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 2 16
    fullFactorRow02 fullFactorRow16 full_factor_row02_query full_factor_row16_query).trans
    (by decide +kernel)

theorem full_entry_02_16 :
    IntegerResidualGenerated.K0.EntryIdentity 2 16 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 2 16
    1428061476628975320 45407645560233 197798660874979
    (full_gram_row02_query 16) (full_residual_row02_query 16)
    complete_dot_02_16 (by decide +kernel)

theorem complete_dot_02_17 :
    (∑ k, IntegerResidualGenerated.K0.cnum 2 k * IntegerResidualGenerated.K0.cnum 17 k) = (-65128782677984) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 2 17
    fullFactorRow02 fullFactorRow17 full_factor_row02_query full_factor_row17_query).trans
    (by decide +kernel)

theorem full_entry_02_17 :
    IntegerResidualGenerated.K0.EntryIdentity 2 17 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 2 17
    (-470215009082123910) 17619252667632 (-65128782677984)
    (full_gram_row02_query 17) (full_residual_row02_query 17)
    complete_dot_02_17 (by decide +kernel)

theorem complete_dot_02_18 :
    (∑ k, IntegerResidualGenerated.K0.cnum 2 k * IntegerResidualGenerated.K0.cnum 18 k) = (-112905099183986) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 2 18
    fullFactorRow02 fullFactorRow18 full_factor_row02_query full_factor_row18_query).trans
    (by decide +kernel)

theorem full_entry_02_18 :
    IntegerResidualGenerated.K0.EntryIdentity 2 18 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 2 18
    (-815149241816210840) (-55165346684822) (-112905099183986)
    (full_gram_row02_query 18) (full_residual_row02_query 18)
    complete_dot_02_18 (by decide +kernel)

theorem complete_dot_02_19 :
    (∑ k, IntegerResidualGenerated.K0.cnum 2 k * IntegerResidualGenerated.K0.cnum 19 k) = (-65128780336696) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 2 19
    fullFactorRow02 fullFactorRow19 full_factor_row02_query full_factor_row19_query).trans
    (by decide +kernel)

theorem full_entry_02_19 :
    IntegerResidualGenerated.K0.EntryIdentity 2 19 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 2 19
    (-470215009082123910) 715684780008 (-65128780336696)
    (full_gram_row02_query 19) (full_residual_row02_query 19)
    complete_dot_02_19 (by decide +kernel)

theorem complete_dot_02_20 :
    (∑ k, IntegerResidualGenerated.K0.cnum 2 k * IntegerResidualGenerated.K0.cnum 20 k) = (-88279383928004) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 2 20
    fullFactorRow02 fullFactorRow20 full_factor_row02_query full_factor_row20_query).trans
    (by decide +kernel)

theorem full_entry_02_20 :
    IntegerResidualGenerated.K0.EntryIdentity 2 20 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 2 20
    (-637357154710120020) (-42170082796908) (-88279383928004)
    (full_gram_row02_query 20) (full_residual_row02_query 20)
    complete_dot_02_20 (by decide +kernel)

theorem complete_dot_02_21 :
    (∑ k, IntegerResidualGenerated.K0.cnum 2 k * IntegerResidualGenerated.K0.cnum 21 k) = (-88279383928004) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 2 21
    fullFactorRow02 fullFactorRow21 full_factor_row02_query full_factor_row21_query).trans
    (by decide +kernel)

theorem full_entry_02_21 :
    IntegerResidualGenerated.K0.EntryIdentity 2 21 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 2 21
    (-637357154710120020) (-42170082796908) (-88279383928004)
    (full_gram_row02_query 21) (full_residual_row02_query 21)
    complete_dot_02_21 (by decide +kernel)

theorem complete_dot_02_22 :
    (∑ k, IntegerResidualGenerated.K0.cnum 2 k * IntegerResidualGenerated.K0.cnum 22 k) = (-88279383928004) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 2 22
    fullFactorRow02 fullFactorRow22 full_factor_row02_query full_factor_row22_query).trans
    (by decide +kernel)

theorem full_entry_02_22 :
    IntegerResidualGenerated.K0.EntryIdentity 2 22 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 2 22
    (-637357154710120020) (-42170082796908) (-88279383928004)
    (full_gram_row02_query 22) (full_residual_row02_query 22)
    complete_dot_02_22 (by decide +kernel)

theorem complete_dot_02_23 :
    (∑ k, IntegerResidualGenerated.K0.cnum 2 k * IntegerResidualGenerated.K0.cnum 23 k) = 197798660874979 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 2 23
    fullFactorRow02 fullFactorRow23 full_factor_row02_query full_factor_row23_query).trans
    (by decide +kernel)

theorem full_entry_02_23 :
    IntegerResidualGenerated.K0.EntryIdentity 2 23 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 2 23
    1428061476628975320 45407645560233 197798660874979
    (full_gram_row02_query 23) (full_residual_row02_query 23)
    complete_dot_02_23 (by decide +kernel)

theorem complete_dot_02_24 :
    (∑ k, IntegerResidualGenerated.K0.cnum 2 k * IntegerResidualGenerated.K0.cnum 24 k) = (-65128782677984) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 2 24
    fullFactorRow02 fullFactorRow24 full_factor_row02_query full_factor_row24_query).trans
    (by decide +kernel)

theorem full_entry_02_24 :
    IntegerResidualGenerated.K0.EntryIdentity 2 24 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 2 24
    (-470215009082123910) 17619252667632 (-65128782677984)
    (full_gram_row02_query 24) (full_residual_row02_query 24)
    complete_dot_02_24 (by decide +kernel)

theorem complete_dot_02_25 :
    (∑ k, IntegerResidualGenerated.K0.cnum 2 k * IntegerResidualGenerated.K0.cnum 25 k) = (-112905099183986) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 2 25
    fullFactorRow02 fullFactorRow25 full_factor_row02_query full_factor_row25_query).trans
    (by decide +kernel)

theorem full_entry_02_25 :
    IntegerResidualGenerated.K0.EntryIdentity 2 25 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 2 25
    (-815149241816210840) (-55165346684822) (-112905099183986)
    (full_gram_row02_query 25) (full_residual_row02_query 25)
    complete_dot_02_25 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
