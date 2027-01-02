/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Upper/Rows00/Row04Part00
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_entry_04_04 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Upper/Rows00/Row04Part00.full_entry_04_04
   digest: Exact full_entry_04_04 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row10
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row11
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row12
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row13
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row14
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row15
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row16
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row17
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row18
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row19
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row20
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row21
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row22
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row23
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row24
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row25
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row26
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row27
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Gram.Row04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Residual.Row04

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_04_04 :
    (∑ k, IntegerResidualGenerated.K0.cnum 4 k * IntegerResidualGenerated.K0.cnum 4 k) = 313169549190447 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 4 4
    fullFactorRow04 fullFactorRow04 full_factor_row04_query full_factor_row04_query).trans
    (by decide +kernel)

theorem full_entry_04_04 :
    IntegerResidualGenerated.K0.EntryIdentity 4 4 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 4 4
    2268232945443962145 7219889776601036469 313169549190447
    (full_gram_row04_query 4) (full_residual_row04_query 4)
    complete_dot_04_04 (by decide +kernel)

theorem complete_dot_04_05 :
    (∑ k, IntegerResidualGenerated.K0.cnum 4 k * IntegerResidualGenerated.K0.cnum 5 k) = (-112905106274061) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 4 5
    fullFactorRow04 fullFactorRow05 full_factor_row04_query full_factor_row05_query).trans
    (by decide +kernel)

theorem full_entry_04_05 :
    IntegerResidualGenerated.K0.EntryIdentity 4 5 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 4 5
    (-815149241816210840) (-3976614631847) (-112905106274061)
    (full_gram_row04_query 5) (full_residual_row04_query 5)
    complete_dot_04_05 (by decide +kernel)

theorem complete_dot_04_06 :
    (∑ k, IntegerResidualGenerated.K0.cnum 4 k * IntegerResidualGenerated.K0.cnum 6 k) = (-112905109142062) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 4 6
    fullFactorRow04 fullFactorRow06 full_factor_row04_query full_factor_row06_query).trans
    (by decide +kernel)

theorem full_entry_04_06 :
    IntegerResidualGenerated.K0.EntryIdentity 4 6 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 4 6
    (-815149241816210840) 16729701551926 (-112905109142062)
    (full_gram_row04_query 6) (full_residual_row04_query 6)
    complete_dot_04_06 (by decide +kernel)

theorem complete_dot_04_07 :
    (∑ k, IntegerResidualGenerated.K0.cnum 4 k * IntegerResidualGenerated.K0.cnum 7 k) = (-112905106440825) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 4 7
    fullFactorRow04 fullFactorRow07 full_factor_row04_query full_factor_row07_query).trans
    (by decide +kernel)

theorem full_entry_04_07 :
    IntegerResidualGenerated.K0.EntryIdentity 4 7 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 4 7
    (-815149241816210840) (-2772616407275) (-112905106440825)
    (full_gram_row04_query 7) (full_residual_row04_query 7)
    complete_dot_04_07 (by decide +kernel)

theorem complete_dot_04_08 :
    (∑ k, IntegerResidualGenerated.K0.cnum 4 k * IntegerResidualGenerated.K0.cnum 8 k) = 160840452702742 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 4 8
    fullFactorRow04 fullFactorRow08 full_factor_row04_query full_factor_row08_query).trans
    (by decide +kernel)

theorem full_entry_04_08 :
    IntegerResidualGenerated.K0.EntryIdentity 4 8 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 4 8
    1161231628368748860 70637715142434 160840452702742
    (full_gram_row04_query 8) (full_residual_row04_query 8)
    complete_dot_04_08 (by decide +kernel)

theorem complete_dot_04_09 :
    (∑ k, IntegerResidualGenerated.K0.cnum 4 k * IntegerResidualGenerated.K0.cnum 9 k) = (-65128780348916) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 4 9
    fullFactorRow04 fullFactorRow09 full_factor_row04_query full_factor_row09_query).trans
    (by decide +kernel)

theorem full_entry_04_09 :
    IntegerResidualGenerated.K0.EntryIdentity 4 9 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 4 9
    (-470215009082123910) 803910406068 (-65128780348916)
    (full_gram_row04_query 9) (full_residual_row04_query 9)
    complete_dot_04_09 (by decide +kernel)

theorem complete_dot_04_10 :
    (∑ k, IntegerResidualGenerated.K0.cnum 4 k * IntegerResidualGenerated.K0.cnum 10 k) = (-65128783216917) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 4 10
    fullFactorRow04 fullFactorRow10 full_factor_row04_query full_factor_row10_query).trans
    (by decide +kernel)

theorem full_entry_04_10 :
    IntegerResidualGenerated.K0.EntryIdentity 4 10 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 4 10
    (-470215009082123910) 21510226589841 (-65128783216917)
    (full_gram_row04_query 10) (full_residual_row04_query 10)
    complete_dot_04_10 (by decide +kernel)

theorem complete_dot_04_11 :
    (∑ k, IntegerResidualGenerated.K0.cnum 4 k * IntegerResidualGenerated.K0.cnum 11 k) = (-65128780515680) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 4 11
    fullFactorRow04 fullFactorRow11 full_factor_row04_query full_factor_row11_query).trans
    (by decide +kernel)

theorem full_entry_04_11 :
    IntegerResidualGenerated.K0.EntryIdentity 4 11 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 4 11
    (-470215009082123910) 2007908630640 (-65128780515680)
    (full_gram_row04_query 11) (full_residual_row04_query 11)
    complete_dot_04_11 (by decide +kernel)

theorem complete_dot_04_12 :
    (∑ k, IntegerResidualGenerated.K0.cnum 4 k * IntegerResidualGenerated.K0.cnum 12 k) = 160840452702742 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 4 12
    fullFactorRow04 fullFactorRow12 full_factor_row04_query full_factor_row12_query).trans
    (by decide +kernel)

theorem full_entry_04_12 :
    IntegerResidualGenerated.K0.EntryIdentity 4 12 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 4 12
    1161231628368748860 70637715142434 160840452702742
    (full_gram_row04_query 12) (full_residual_row04_query 12)
    complete_dot_04_12 (by decide +kernel)

theorem complete_dot_04_13 :
    (∑ k, IntegerResidualGenerated.K0.cnum 4 k * IntegerResidualGenerated.K0.cnum 13 k) = (-65128780348916) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 4 13
    fullFactorRow04 fullFactorRow13 full_factor_row04_query full_factor_row13_query).trans
    (by decide +kernel)

theorem full_entry_04_13 :
    IntegerResidualGenerated.K0.EntryIdentity 4 13 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 4 13
    (-470215009082123910) 803910406068 (-65128780348916)
    (full_gram_row04_query 13) (full_residual_row04_query 13)
    complete_dot_04_13 (by decide +kernel)

theorem complete_dot_04_14 :
    (∑ k, IntegerResidualGenerated.K0.cnum 4 k * IntegerResidualGenerated.K0.cnum 14 k) = (-65128783216917) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 4 14
    fullFactorRow04 fullFactorRow14 full_factor_row04_query full_factor_row14_query).trans
    (by decide +kernel)

theorem full_entry_04_14 :
    IntegerResidualGenerated.K0.EntryIdentity 4 14 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 4 14
    (-470215009082123910) 21510226589841 (-65128783216917)
    (full_gram_row04_query 14) (full_residual_row04_query 14)
    complete_dot_04_14 (by decide +kernel)

theorem complete_dot_04_15 :
    (∑ k, IntegerResidualGenerated.K0.cnum 4 k * IntegerResidualGenerated.K0.cnum 15 k) = (-65128780515680) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 4 15
    fullFactorRow04 fullFactorRow15 full_factor_row04_query full_factor_row15_query).trans
    (by decide +kernel)

theorem full_entry_04_15 :
    IntegerResidualGenerated.K0.EntryIdentity 4 15 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 4 15
    (-470215009082123910) 2007908630640 (-65128780515680)
    (full_gram_row04_query 15) (full_residual_row04_query 15)
    complete_dot_04_15 (by decide +kernel)

theorem complete_dot_04_16 :
    (∑ k, IntegerResidualGenerated.K0.cnum 4 k * IntegerResidualGenerated.K0.cnum 16 k) = 197798652594852 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 4 16
    fullFactorRow04 fullFactorRow16 full_factor_row04_query full_factor_row16_query).trans
    (by decide +kernel)

theorem full_entry_04_16 :
    IntegerResidualGenerated.K0.EntryIdentity 4 16 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 4 16
    1428061476628975320 105188282911404 197798652594852
    (full_gram_row04_query 16) (full_residual_row04_query 16)
    complete_dot_04_16 (by decide +kernel)

theorem complete_dot_04_17 :
    (∑ k, IntegerResidualGenerated.K0.cnum 4 k * IntegerResidualGenerated.K0.cnum 17 k) = (-88279380632876) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 4 17
    fullFactorRow04 fullFactorRow17 full_factor_row04_query full_factor_row17_query).trans
    (by decide +kernel)

theorem full_entry_04_17 :
    IntegerResidualGenerated.K0.EntryIdentity 4 17 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 4 17
    (-637357154710120020) (-65960158962852) (-88279380632876)
    (full_gram_row04_query 17) (full_residual_row04_query 17)
    complete_dot_04_17 (by decide +kernel)

theorem complete_dot_04_18 :
    (∑ k, IntegerResidualGenerated.K0.cnum 4 k * IntegerResidualGenerated.K0.cnum 18 k) = (-88279383500877) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 4 18
    fullFactorRow04 fullFactorRow18 full_factor_row04_query full_factor_row18_query).trans
    (by decide +kernel)

theorem full_entry_04_18 :
    IntegerResidualGenerated.K0.EntryIdentity 4 18 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 4 18
    (-637357154710120020) (-45253842779079) (-88279383500877)
    (full_gram_row04_query 18) (full_residual_row04_query 18)
    complete_dot_04_18 (by decide +kernel)

theorem complete_dot_04_19 :
    (∑ k, IntegerResidualGenerated.K0.cnum 4 k * IntegerResidualGenerated.K0.cnum 19 k) = (-88279380799640) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 4 19
    fullFactorRow04 fullFactorRow19 full_factor_row04_query full_factor_row19_query).trans
    (by decide +kernel)

theorem full_entry_04_19 :
    IntegerResidualGenerated.K0.EntryIdentity 4 19 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 4 19
    (-637357154710120020) (-64756160738280) (-88279380799640)
    (full_gram_row04_query 19) (full_residual_row04_query 19)
    complete_dot_04_19 (by decide +kernel)

theorem complete_dot_04_20 :
    (∑ k, IntegerResidualGenerated.K0.cnum 4 k * IntegerResidualGenerated.K0.cnum 20 k) = (-112905107299037) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 4 20
    fullFactorRow04 fullFactorRow20 full_factor_row04_query full_factor_row20_query).trans
    (by decide +kernel)

theorem full_entry_04_20 :
    IntegerResidualGenerated.K0.EntryIdentity 4 20 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 4 20
    (-815149241816210840) 3423479418601 (-112905107299037)
    (full_gram_row04_query 20) (full_residual_row04_query 20)
    complete_dot_04_20 (by decide +kernel)

theorem complete_dot_04_21 :
    (∑ k, IntegerResidualGenerated.K0.cnum 4 k * IntegerResidualGenerated.K0.cnum 21 k) = (-65128781373892) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 4 21
    fullFactorRow04 fullFactorRow21 full_factor_row04_query full_factor_row21_query).trans
    (by decide +kernel)

theorem full_entry_04_21 :
    IntegerResidualGenerated.K0.EntryIdentity 4 21 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 4 21
    (-470215009082123910) 8204004456516 (-65128781373892)
    (full_gram_row04_query 21) (full_residual_row04_query 21)
    complete_dot_04_21 (by decide +kernel)

theorem complete_dot_04_22 :
    (∑ k, IntegerResidualGenerated.K0.cnum 4 k * IntegerResidualGenerated.K0.cnum 22 k) = (-65128781373892) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 4 22
    fullFactorRow04 fullFactorRow22 full_factor_row04_query full_factor_row22_query).trans
    (by decide +kernel)

theorem full_entry_04_22 :
    IntegerResidualGenerated.K0.EntryIdentity 4 22 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 4 22
    (-470215009082123910) 8204004456516 (-65128781373892)
    (full_gram_row04_query 22) (full_residual_row04_query 22)
    complete_dot_04_22 (by decide +kernel)

theorem complete_dot_04_23 :
    (∑ k, IntegerResidualGenerated.K0.cnum 4 k * IntegerResidualGenerated.K0.cnum 23 k) = 197798652594852 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 4 23
    fullFactorRow04 fullFactorRow23 full_factor_row04_query full_factor_row23_query).trans
    (by decide +kernel)

theorem full_entry_04_23 :
    IntegerResidualGenerated.K0.EntryIdentity 4 23 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 4 23
    1428061476628975320 105188282911404 197798652594852
    (full_gram_row04_query 23) (full_residual_row04_query 23)
    complete_dot_04_23 (by decide +kernel)

theorem complete_dot_04_24 :
    (∑ k, IntegerResidualGenerated.K0.cnum 4 k * IntegerResidualGenerated.K0.cnum 24 k) = (-88279380632876) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 4 24
    fullFactorRow04 fullFactorRow24 full_factor_row04_query full_factor_row24_query).trans
    (by decide +kernel)

theorem full_entry_04_24 :
    IntegerResidualGenerated.K0.EntryIdentity 4 24 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 4 24
    (-637357154710120020) (-65960158962852) (-88279380632876)
    (full_gram_row04_query 24) (full_residual_row04_query 24)
    complete_dot_04_24 (by decide +kernel)

theorem complete_dot_04_25 :
    (∑ k, IntegerResidualGenerated.K0.cnum 4 k * IntegerResidualGenerated.K0.cnum 25 k) = (-88279383500877) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 4 25
    fullFactorRow04 fullFactorRow25 full_factor_row04_query full_factor_row25_query).trans
    (by decide +kernel)

theorem full_entry_04_25 :
    IntegerResidualGenerated.K0.EntryIdentity 4 25 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 4 25
    (-637357154710120020) (-45253842779079) (-88279383500877)
    (full_gram_row04_query 25) (full_residual_row04_query 25)
    complete_dot_04_25 (by decide +kernel)

theorem complete_dot_04_26 :
    (∑ k, IntegerResidualGenerated.K0.cnum 4 k * IntegerResidualGenerated.K0.cnum 26 k) = (-88279380799640) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 4 26
    fullFactorRow04 fullFactorRow26 full_factor_row04_query full_factor_row26_query).trans
    (by decide +kernel)

theorem full_entry_04_26 :
    IntegerResidualGenerated.K0.EntryIdentity 4 26 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 4 26
    (-637357154710120020) (-64756160738280) (-88279380799640)
    (full_gram_row04_query 26) (full_residual_row04_query 26)
    complete_dot_04_26 (by decide +kernel)

theorem complete_dot_04_27 :
    (∑ k, IntegerResidualGenerated.K0.cnum 4 k * IntegerResidualGenerated.K0.cnum 27 k) = (-112905107299037) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 4 27
    fullFactorRow04 fullFactorRow27 full_factor_row04_query full_factor_row27_query).trans
    (by decide +kernel)

theorem full_entry_04_27 :
    IntegerResidualGenerated.K0.EntryIdentity 4 27 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 4 27
    (-815149241816210840) 3423479418601 (-112905107299037)
    (full_gram_row04_query 27) (full_residual_row04_query 27)
    complete_dot_04_27 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
