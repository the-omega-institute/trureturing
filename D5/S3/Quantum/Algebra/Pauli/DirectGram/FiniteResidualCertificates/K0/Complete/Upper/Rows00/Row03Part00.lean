/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Upper/Rows00/Row03Part00
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_entry_03_03 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Upper/Rows00/Row03Part00.full_entry_03_03
   digest: Exact full_entry_03_03 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row03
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Gram.Row03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Residual.Row03

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_03_03 :
    (∑ k, IntegerResidualGenerated.K0.cnum 3 k * IntegerResidualGenerated.K0.cnum 3 k) = 313169553720305 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 3 3
    fullFactorRow03 fullFactorRow03 full_factor_row03_query full_factor_row03_query).trans
    (by decide +kernel)

theorem full_entry_03_03 :
    IntegerResidualGenerated.K0.EntryIdentity 3 3 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 3 3
    2268232945443962145 7219857072054554235 313169553720305
    (full_gram_row03_query 3) (full_residual_row03_query 3)
    complete_dot_03_03 (by decide +kernel)

theorem complete_dot_03_04 :
    (∑ k, IntegerResidualGenerated.K0.cnum 3 k * IntegerResidualGenerated.K0.cnum 4 k) = 197798651550139 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 3 4
    fullFactorRow03 fullFactorRow04 full_factor_row03_query full_factor_row04_query).trans
    (by decide +kernel)

theorem full_entry_03_04 :
    IntegerResidualGenerated.K0.EntryIdentity 3 4 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 3 4
    1428061476628975320 112730873621553 197798651550139
    (full_gram_row03_query 4) (full_residual_row03_query 4)
    complete_dot_03_04 (by decide +kernel)

theorem complete_dot_03_05 :
    (∑ k, IntegerResidualGenerated.K0.cnum 3 k * IntegerResidualGenerated.K0.cnum 5 k) = (-65128776874184) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 3 5
    fullFactorRow03 fullFactorRow05 full_factor_row03_query full_factor_row05_query).trans
    (by decide +kernel)

theorem full_entry_03_05 :
    IntegerResidualGenerated.K0.EntryIdentity 3 5 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 3 5
    (-470215009082123910) (-24282865869768) (-65128776874184)
    (full_gram_row03_query 5) (full_residual_row03_query 5)
    complete_dot_03_05 (by decide +kernel)

theorem complete_dot_03_06 :
    (∑ k, IntegerResidualGenerated.K0.cnum 3 k * IntegerResidualGenerated.K0.cnum 6 k) = (-65128776558266) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 3 6
    fullFactorRow03 fullFactorRow06 full_factor_row03_query full_factor_row06_query).trans
    (by decide +kernel)

theorem full_entry_03_06 :
    IntegerResidualGenerated.K0.EntryIdentity 3 6 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 3 6
    (-470215009082123910) (-26563722116382) (-65128776558266)
    (full_gram_row03_query 6) (full_residual_row03_query 6)
    complete_dot_03_06 (by decide +kernel)

theorem complete_dot_03_07 :
    (∑ k, IntegerResidualGenerated.K0.cnum 3 k * IntegerResidualGenerated.K0.cnum 7 k) = (-112905097398928) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 3 7
    fullFactorRow03 fullFactorRow07 full_factor_row03_query full_factor_row07_query).trans
    (by decide +kernel)

theorem full_entry_03_07 :
    IntegerResidualGenerated.K0.EntryIdentity 3 7 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 3 7
    (-815149241816210840) (-68053060236656) (-112905097398928)
    (full_gram_row03_query 7) (full_residual_row03_query 7)
    complete_dot_03_07 (by decide +kernel)

theorem complete_dot_03_08 :
    (∑ k, IntegerResidualGenerated.K0.cnum 3 k * IntegerResidualGenerated.K0.cnum 8 k) = 197798651550139 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 3 8
    fullFactorRow03 fullFactorRow08 full_factor_row03_query full_factor_row08_query).trans
    (by decide +kernel)

theorem full_entry_03_08 :
    IntegerResidualGenerated.K0.EntryIdentity 3 8 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 3 8
    1428061476628975320 112730873621553 197798651550139
    (full_gram_row03_query 8) (full_residual_row03_query 8)
    complete_dot_03_08 (by decide +kernel)

theorem complete_dot_03_09 :
    (∑ k, IntegerResidualGenerated.K0.cnum 3 k * IntegerResidualGenerated.K0.cnum 9 k) = (-65128776874184) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 3 9
    fullFactorRow03 fullFactorRow09 full_factor_row03_query full_factor_row09_query).trans
    (by decide +kernel)

theorem full_entry_03_09 :
    IntegerResidualGenerated.K0.EntryIdentity 3 9 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 3 9
    (-470215009082123910) (-24282865869768) (-65128776874184)
    (full_gram_row03_query 9) (full_residual_row03_query 9)
    complete_dot_03_09 (by decide +kernel)

theorem complete_dot_03_10 :
    (∑ k, IntegerResidualGenerated.K0.cnum 3 k * IntegerResidualGenerated.K0.cnum 10 k) = (-65128776558266) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 3 10
    fullFactorRow03 fullFactorRow10 full_factor_row03_query full_factor_row10_query).trans
    (by decide +kernel)

theorem full_entry_03_10 :
    IntegerResidualGenerated.K0.EntryIdentity 3 10 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 3 10
    (-470215009082123910) (-26563722116382) (-65128776558266)
    (full_gram_row03_query 10) (full_residual_row03_query 10)
    complete_dot_03_10 (by decide +kernel)

theorem complete_dot_03_11 :
    (∑ k, IntegerResidualGenerated.K0.cnum 3 k * IntegerResidualGenerated.K0.cnum 11 k) = (-112905097398928) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 3 11
    fullFactorRow03 fullFactorRow11 full_factor_row03_query full_factor_row11_query).trans
    (by decide +kernel)

theorem full_entry_03_11 :
    IntegerResidualGenerated.K0.EntryIdentity 3 11 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 3 11
    (-815149241816210840) (-68053060236656) (-112905097398928)
    (full_gram_row03_query 11) (full_residual_row03_query 11)
    complete_dot_03_11 (by decide +kernel)

theorem complete_dot_03_12 :
    (∑ k, IntegerResidualGenerated.K0.cnum 3 k * IntegerResidualGenerated.K0.cnum 12 k) = 197798651550139 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 3 12
    fullFactorRow03 fullFactorRow12 full_factor_row03_query full_factor_row12_query).trans
    (by decide +kernel)

theorem full_entry_03_12 :
    IntegerResidualGenerated.K0.EntryIdentity 3 12 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 3 12
    1428061476628975320 112730873621553 197798651550139
    (full_gram_row03_query 12) (full_residual_row03_query 12)
    complete_dot_03_12 (by decide +kernel)

theorem complete_dot_03_13 :
    (∑ k, IntegerResidualGenerated.K0.cnum 3 k * IntegerResidualGenerated.K0.cnum 13 k) = (-65128776874184) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 3 13
    fullFactorRow03 fullFactorRow13 full_factor_row03_query full_factor_row13_query).trans
    (by decide +kernel)

theorem full_entry_03_13 :
    IntegerResidualGenerated.K0.EntryIdentity 3 13 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 3 13
    (-470215009082123910) (-24282865869768) (-65128776874184)
    (full_gram_row03_query 13) (full_residual_row03_query 13)
    complete_dot_03_13 (by decide +kernel)

theorem complete_dot_03_14 :
    (∑ k, IntegerResidualGenerated.K0.cnum 3 k * IntegerResidualGenerated.K0.cnum 14 k) = (-65128776558266) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 3 14
    fullFactorRow03 fullFactorRow14 full_factor_row03_query full_factor_row14_query).trans
    (by decide +kernel)

theorem full_entry_03_14 :
    IntegerResidualGenerated.K0.EntryIdentity 3 14 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 3 14
    (-470215009082123910) (-26563722116382) (-65128776558266)
    (full_gram_row03_query 14) (full_residual_row03_query 14)
    complete_dot_03_14 (by decide +kernel)

theorem complete_dot_03_15 :
    (∑ k, IntegerResidualGenerated.K0.cnum 3 k * IntegerResidualGenerated.K0.cnum 15 k) = (-112905097398928) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 3 15
    fullFactorRow03 fullFactorRow15 full_factor_row03_query full_factor_row15_query).trans
    (by decide +kernel)

theorem full_entry_03_15 :
    IntegerResidualGenerated.K0.EntryIdentity 3 15 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 3 15
    (-815149241816210840) (-68053060236656) (-112905097398928)
    (full_gram_row03_query 15) (full_residual_row03_query 15)
    complete_dot_03_15 (by decide +kernel)

theorem complete_dot_03_16 :
    (∑ k, IntegerResidualGenerated.K0.cnum 3 k * IntegerResidualGenerated.K0.cnum 16 k) = 197798651550139 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 3 16
    fullFactorRow03 fullFactorRow16 full_factor_row03_query full_factor_row16_query).trans
    (by decide +kernel)

theorem full_entry_03_16 :
    IntegerResidualGenerated.K0.EntryIdentity 3 16 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 3 16
    1428061476628975320 112730873621553 197798651550139
    (full_gram_row03_query 16) (full_residual_row03_query 16)
    complete_dot_03_16 (by decide +kernel)

theorem complete_dot_03_17 :
    (∑ k, IntegerResidualGenerated.K0.cnum 3 k * IntegerResidualGenerated.K0.cnum 17 k) = (-65128776874184) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 3 17
    fullFactorRow03 fullFactorRow17 full_factor_row03_query full_factor_row17_query).trans
    (by decide +kernel)

theorem full_entry_03_17 :
    IntegerResidualGenerated.K0.EntryIdentity 3 17 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 3 17
    (-470215009082123910) (-24282865869768) (-65128776874184)
    (full_gram_row03_query 17) (full_residual_row03_query 17)
    complete_dot_03_17 (by decide +kernel)

theorem complete_dot_03_18 :
    (∑ k, IntegerResidualGenerated.K0.cnum 3 k * IntegerResidualGenerated.K0.cnum 18 k) = (-65128776558266) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 3 18
    fullFactorRow03 fullFactorRow18 full_factor_row03_query full_factor_row18_query).trans
    (by decide +kernel)

theorem full_entry_03_18 :
    IntegerResidualGenerated.K0.EntryIdentity 3 18 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 3 18
    (-470215009082123910) (-26563722116382) (-65128776558266)
    (full_gram_row03_query 18) (full_residual_row03_query 18)
    complete_dot_03_18 (by decide +kernel)

theorem complete_dot_03_19 :
    (∑ k, IntegerResidualGenerated.K0.cnum 3 k * IntegerResidualGenerated.K0.cnum 19 k) = (-112905097398928) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 3 19
    fullFactorRow03 fullFactorRow19 full_factor_row03_query full_factor_row19_query).trans
    (by decide +kernel)

theorem full_entry_03_19 :
    IntegerResidualGenerated.K0.EntryIdentity 3 19 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 3 19
    (-815149241816210840) (-68053060236656) (-112905097398928)
    (full_gram_row03_query 19) (full_residual_row03_query 19)
    complete_dot_03_19 (by decide +kernel)

theorem complete_dot_03_20 :
    (∑ k, IntegerResidualGenerated.K0.cnum 3 k * IntegerResidualGenerated.K0.cnum 20 k) = (-88279389040244) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 3 20
    fullFactorRow03 fullFactorRow20 full_factor_row03_query full_factor_row20_query).trans
    (by decide +kernel)

theorem full_entry_03_20 :
    IntegerResidualGenerated.K0.EntryIdentity 3 20 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 3 20
    (-637357154710120020) (-5260870475388) (-88279389040244)
    (full_gram_row03_query 20) (full_residual_row03_query 20)
    complete_dot_03_20 (by decide +kernel)

theorem complete_dot_03_21 :
    (∑ k, IntegerResidualGenerated.K0.cnum 3 k * IntegerResidualGenerated.K0.cnum 21 k) = (-88279389040244) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 3 21
    fullFactorRow03 fullFactorRow21 full_factor_row03_query full_factor_row21_query).trans
    (by decide +kernel)

theorem full_entry_03_21 :
    IntegerResidualGenerated.K0.EntryIdentity 3 21 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 3 21
    (-637357154710120020) (-5260870475388) (-88279389040244)
    (full_gram_row03_query 21) (full_residual_row03_query 21)
    complete_dot_03_21 (by decide +kernel)

theorem complete_dot_03_22 :
    (∑ k, IntegerResidualGenerated.K0.cnum 3 k * IntegerResidualGenerated.K0.cnum 22 k) = (-88279389040244) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 3 22
    fullFactorRow03 fullFactorRow22 full_factor_row03_query full_factor_row22_query).trans
    (by decide +kernel)

theorem full_entry_03_22 :
    IntegerResidualGenerated.K0.EntryIdentity 3 22 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 3 22
    (-637357154710120020) (-5260870475388) (-88279389040244)
    (full_gram_row03_query 22) (full_residual_row03_query 22)
    complete_dot_03_22 (by decide +kernel)

theorem complete_dot_03_23 :
    (∑ k, IntegerResidualGenerated.K0.cnum 3 k * IntegerResidualGenerated.K0.cnum 23 k) = 197798651550139 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 3 23
    fullFactorRow03 fullFactorRow23 full_factor_row03_query full_factor_row23_query).trans
    (by decide +kernel)

theorem full_entry_03_23 :
    IntegerResidualGenerated.K0.EntryIdentity 3 23 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 3 23
    1428061476628975320 112730873621553 197798651550139
    (full_gram_row03_query 23) (full_residual_row03_query 23)
    complete_dot_03_23 (by decide +kernel)

theorem complete_dot_03_24 :
    (∑ k, IntegerResidualGenerated.K0.cnum 3 k * IntegerResidualGenerated.K0.cnum 24 k) = (-65128776874184) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 3 24
    fullFactorRow03 fullFactorRow24 full_factor_row03_query full_factor_row24_query).trans
    (by decide +kernel)

theorem full_entry_03_24 :
    IntegerResidualGenerated.K0.EntryIdentity 3 24 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 3 24
    (-470215009082123910) (-24282865869768) (-65128776874184)
    (full_gram_row03_query 24) (full_residual_row03_query 24)
    complete_dot_03_24 (by decide +kernel)

theorem complete_dot_03_25 :
    (∑ k, IntegerResidualGenerated.K0.cnum 3 k * IntegerResidualGenerated.K0.cnum 25 k) = (-65128776558266) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 3 25
    fullFactorRow03 fullFactorRow25 full_factor_row03_query full_factor_row25_query).trans
    (by decide +kernel)

theorem full_entry_03_25 :
    IntegerResidualGenerated.K0.EntryIdentity 3 25 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 3 25
    (-470215009082123910) (-26563722116382) (-65128776558266)
    (full_gram_row03_query 25) (full_residual_row03_query 25)
    complete_dot_03_25 (by decide +kernel)

theorem complete_dot_03_26 :
    (∑ k, IntegerResidualGenerated.K0.cnum 3 k * IntegerResidualGenerated.K0.cnum 26 k) = (-112905097398928) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 3 26
    fullFactorRow03 fullFactorRow26 full_factor_row03_query full_factor_row26_query).trans
    (by decide +kernel)

theorem full_entry_03_26 :
    IntegerResidualGenerated.K0.EntryIdentity 3 26 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 3 26
    (-815149241816210840) (-68053060236656) (-112905097398928)
    (full_gram_row03_query 26) (full_residual_row03_query 26)
    complete_dot_03_26 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
