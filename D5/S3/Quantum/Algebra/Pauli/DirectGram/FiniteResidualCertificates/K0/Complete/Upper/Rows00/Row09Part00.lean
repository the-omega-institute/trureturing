/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Upper/Rows00/Row09Part00
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_entry_09_09 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Upper/Rows00/Row09Part00.full_entry_09_09
   digest: Exact full_entry_09_09 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row28
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row29
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row30
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row31
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row32
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Gram.Row09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Residual.Row09

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_09_09 :
    (∑ k, IntegerResidualGenerated.K0.cnum 9 k * IntegerResidualGenerated.K0.cnum 9 k) = 159745039520514 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 9 9
    fullFactorRow09 fullFactorRow09 full_factor_row09_query full_factor_row09_query).trans
    (by decide +kernel)

theorem full_entry_09_09 :
    IntegerResidualGenerated.K0.EntryIdentity 9 9 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 9 9
    1160542665345899385 7219742131759461678 159745039520514
    (full_gram_row09_query 9) (full_residual_row09_query 9)
    complete_dot_09_09 (by decide +kernel)

theorem complete_dot_09_10 :
    (∑ k, IntegerResidualGenerated.K0.cnum 9 k * IntegerResidualGenerated.K0.cnum 10 k) = 90385138059993 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 9 10
    fullFactorRow09 fullFactorRow10 full_factor_row09_query full_factor_row10_query).trans
    (by decide +kernel)

theorem full_entry_09_10 :
    IntegerResidualGenerated.K0.EntryIdentity 9 10 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 9 10
    652560175251144105 (-4115665736589) 90385138059993
    (full_gram_row09_query 10) (full_residual_row09_query 10)
    complete_dot_09_10 (by decide +kernel)

theorem complete_dot_09_11 :
    (∑ k, IntegerResidualGenerated.K0.cnum 9 k * IntegerResidualGenerated.K0.cnum 11 k) = 90385137154831 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 9 11
    fullFactorRow09 fullFactorRow11 full_factor_row09_query full_factor_row11_query).trans
    (by decide +kernel)

theorem full_entry_09_11 :
    IntegerResidualGenerated.K0.EntryIdentity 9 11 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 9 11
    652560175251144105 2419398431637 90385137154831
    (full_gram_row09_query 11) (full_residual_row09_query 11)
    complete_dot_09_11 (by decide +kernel)

theorem complete_dot_09_12 :
    (∑ k, IntegerResidualGenerated.K0.cnum 9 k * IntegerResidualGenerated.K0.cnum 12 k) = (-65128768596677) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 9 12
    fullFactorRow09 fullFactorRow12 full_factor_row09_query full_factor_row12_query).trans
    (by decide +kernel)

theorem full_entry_09_12 :
    IntegerResidualGenerated.K0.EntryIdentity 9 12 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 9 12
    (-470215009082123910) (-84044587415679) (-65128768596677)
    (full_gram_row09_query 12) (full_residual_row09_query 12)
    complete_dot_09_12 (by decide +kernel)

theorem complete_dot_09_13 :
    (∑ k, IntegerResidualGenerated.K0.cnum 9 k * IntegerResidualGenerated.K0.cnum 13 k) = 90385132374922 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 9 13
    fullFactorRow09 fullFactorRow13 full_factor_row09_query full_factor_row13_query).trans
    (by decide +kernel)

theorem full_entry_09_13 :
    IntegerResidualGenerated.K0.EntryIdentity 9 13 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 9 13
    652560175251144105 36929256372294 90385132374922
    (full_gram_row09_query 13) (full_residual_row09_query 13)
    complete_dot_09_13 (by decide +kernel)

theorem complete_dot_09_14 :
    (∑ k, IntegerResidualGenerated.K0.cnum 9 k * IntegerResidualGenerated.K0.cnum 14 k) = 30028037740373 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 9 14
    fullFactorRow09 fullFactorRow14 full_factor_row09_query full_factor_row14_query).trans
    (by decide +kernel)

theorem full_entry_09_14 :
    IntegerResidualGenerated.K0.EntryIdentity 9 14 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 9 14
    216795638824744320 22703818324671 30028037740373
    (full_gram_row09_query 14) (full_residual_row09_query 14)
    complete_dot_09_14 (by decide +kernel)

theorem complete_dot_09_15 :
    (∑ k, IntegerResidualGenerated.K0.cnum 9 k * IntegerResidualGenerated.K0.cnum 15 k) = 30028036835211 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 9 15
    fullFactorRow09 fullFactorRow15 full_factor_row09_query full_factor_row15_query).trans
    (by decide +kernel)

theorem full_entry_09_15 :
    IntegerResidualGenerated.K0.EntryIdentity 9 15 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 9 15
    216795638824744320 29238882492897 30028036835211
    (full_gram_row09_query 15) (full_residual_row09_query 15)
    complete_dot_09_15 (by decide +kernel)

theorem complete_dot_09_16 :
    (∑ k, IntegerResidualGenerated.K0.cnum 9 k * IntegerResidualGenerated.K0.cnum 16 k) = (-88279391730583) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 9 16
    fullFactorRow09 fullFactorRow16 full_factor_row09_query full_factor_row16_query).trans
    (by decide +kernel)

theorem full_entry_09_16 :
    IntegerResidualGenerated.K0.EntryIdentity 9 16 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 9 16
    (-637357154710120020) 14162766397659 (-88279391730583)
    (full_gram_row09_query 16) (full_residual_row09_query 16)
    complete_dot_09_16 (by decide +kernel)

theorem complete_dot_09_17 :
    (∑ k, IntegerResidualGenerated.K0.cnum 9 k * IntegerResidualGenerated.K0.cnum 17 k) = 17551925123439 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 9 17
    fullFactorRow09 fullFactorRow17 full_factor_row09_query full_factor_row17_query).trans
    (by decide +kernel)

theorem full_entry_09_17 :
    IntegerResidualGenerated.K0.EntryIdentity 9 17 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 9 17
    126720950987036340 35882809780653 17551925123439
    (full_gram_row09_query 17) (full_residual_row09_query 17)
    complete_dot_09_17 (by decide +kernel)

theorem complete_dot_09_18 :
    (∑ k, IntegerResidualGenerated.K0.cnum 9 k * IntegerResidualGenerated.K0.cnum 18 k) = 23843239586302 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 9 18
    fullFactorRow09 fullFactorRow18 full_factor_row09_query full_factor_row18_query).trans
    (by decide +kernel)

theorem full_entry_09_18 :
    IntegerResidualGenerated.K0.EntryIdentity 9 18 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 9 18
    172142765725633560 (-11672080789446) 23843239586302
    (full_gram_row09_query 18) (full_residual_row09_query 18)
    complete_dot_09_18 (by decide +kernel)

theorem complete_dot_09_19 :
    (∑ k, IntegerResidualGenerated.K0.cnum 9 k * IntegerResidualGenerated.K0.cnum 19 k) = 23843235300020 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 9 19
    fullFactorRow09 fullFactorRow19 full_factor_row09_query full_factor_row19_query).trans
    (by decide +kernel)

theorem full_entry_09_19 :
    IntegerResidualGenerated.K0.EntryIdentity 9 19 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 9 19
    172142765725633560 19273902264540 23843235300020
    (full_gram_row09_query 19) (full_residual_row09_query 19)
    complete_dot_09_19 (by decide +kernel)

theorem complete_dot_09_20 :
    (∑ k, IntegerResidualGenerated.K0.cnum 9 k * IntegerResidualGenerated.K0.cnum 20 k) = 23843234896892 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 9 20
    fullFactorRow09 fullFactorRow20 full_factor_row09_query full_factor_row20_query).trans
    (by decide +kernel)

theorem full_entry_09_20 :
    IntegerResidualGenerated.K0.EntryIdentity 9 20 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 9 20
    172142765725633560 22184394914484 23843234896892
    (full_gram_row09_query 20) (full_residual_row09_query 20)
    complete_dot_09_20 (by decide +kernel)

theorem complete_dot_09_21 :
    (∑ k, IntegerResidualGenerated.K0.cnum 9 k * IntegerResidualGenerated.K0.cnum 21 k) = 17551929250799 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 9 21
    fullFactorRow09 fullFactorRow21 full_factor_row09_query full_factor_row21_query).trans
    (by decide +kernel)

theorem full_entry_09_21 :
    IntegerResidualGenerated.K0.EntryIdentity 9 21 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 9 21
    126720950987036340 6084207491373 17551929250799
    (full_gram_row09_query 21) (full_residual_row09_query 21)
    complete_dot_09_21 (by decide +kernel)

theorem complete_dot_09_22 :
    (∑ k, IntegerResidualGenerated.K0.cnum 9 k * IntegerResidualGenerated.K0.cnum 22 k) = 23843240495011 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 9 22
    fullFactorRow09 fullFactorRow22 full_factor_row09_query full_factor_row22_query).trans
    (by decide +kernel)

theorem full_entry_09_22 :
    IntegerResidualGenerated.K0.EntryIdentity 9 22 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 9 22
    172142765725633560 (-18232753492503) 23843240495011
    (full_gram_row09_query 22) (full_residual_row09_query 22)
    complete_dot_09_22 (by decide +kernel)

theorem complete_dot_09_23 :
    (∑ k, IntegerResidualGenerated.K0.cnum 9 k * IntegerResidualGenerated.K0.cnum 23 k) = (-88279391730583) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 9 23
    fullFactorRow09 fullFactorRow23 full_factor_row09_query full_factor_row23_query).trans
    (by decide +kernel)

theorem full_entry_09_23 :
    IntegerResidualGenerated.K0.EntryIdentity 9 23 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 9 23
    (-637357154710120020) 14162766397659 (-88279391730583)
    (full_gram_row09_query 23) (full_residual_row09_query 23)
    complete_dot_09_23 (by decide +kernel)

theorem complete_dot_09_24 :
    (∑ k, IntegerResidualGenerated.K0.cnum 9 k * IntegerResidualGenerated.K0.cnum 24 k) = 17551925123439 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 9 24
    fullFactorRow09 fullFactorRow24 full_factor_row09_query full_factor_row24_query).trans
    (by decide +kernel)

theorem full_entry_09_24 :
    IntegerResidualGenerated.K0.EntryIdentity 9 24 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 9 24
    126720950987036340 35882809780653 17551925123439
    (full_gram_row09_query 24) (full_residual_row09_query 24)
    complete_dot_09_24 (by decide +kernel)

theorem complete_dot_09_25 :
    (∑ k, IntegerResidualGenerated.K0.cnum 9 k * IntegerResidualGenerated.K0.cnum 25 k) = 23843239586302 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 9 25
    fullFactorRow09 fullFactorRow25 full_factor_row09_query full_factor_row25_query).trans
    (by decide +kernel)

theorem full_entry_09_25 :
    IntegerResidualGenerated.K0.EntryIdentity 9 25 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 9 25
    172142765725633560 (-11672080789446) 23843239586302
    (full_gram_row09_query 25) (full_residual_row09_query 25)
    complete_dot_09_25 (by decide +kernel)

theorem complete_dot_09_26 :
    (∑ k, IntegerResidualGenerated.K0.cnum 9 k * IntegerResidualGenerated.K0.cnum 26 k) = 23843235300020 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 9 26
    fullFactorRow09 fullFactorRow26 full_factor_row09_query full_factor_row26_query).trans
    (by decide +kernel)

theorem full_entry_09_26 :
    IntegerResidualGenerated.K0.EntryIdentity 9 26 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 9 26
    172142765725633560 19273902264540 23843235300020
    (full_gram_row09_query 26) (full_residual_row09_query 26)
    complete_dot_09_26 (by decide +kernel)

theorem complete_dot_09_27 :
    (∑ k, IntegerResidualGenerated.K0.cnum 9 k * IntegerResidualGenerated.K0.cnum 27 k) = 23843234896892 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 9 27
    fullFactorRow09 fullFactorRow27 full_factor_row09_query full_factor_row27_query).trans
    (by decide +kernel)

theorem full_entry_09_27 :
    IntegerResidualGenerated.K0.EntryIdentity 9 27 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 9 27
    172142765725633560 22184394914484 23843234896892
    (full_gram_row09_query 27) (full_residual_row09_query 27)
    complete_dot_09_27 (by decide +kernel)

theorem complete_dot_09_28 :
    (∑ k, IntegerResidualGenerated.K0.cnum 9 k * IntegerResidualGenerated.K0.cnum 28 k) = 17551929250799 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 9 28
    fullFactorRow09 fullFactorRow28 full_factor_row09_query full_factor_row28_query).trans
    (by decide +kernel)

theorem full_entry_09_28 :
    IntegerResidualGenerated.K0.EntryIdentity 9 28 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 9 28
    126720950987036340 6084207491373 17551929250799
    (full_gram_row09_query 28) (full_residual_row09_query 28)
    complete_dot_09_28 (by decide +kernel)

theorem complete_dot_09_29 :
    (∑ k, IntegerResidualGenerated.K0.cnum 9 k * IntegerResidualGenerated.K0.cnum 29 k) = 23843240495011 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 9 29
    fullFactorRow09 fullFactorRow29 full_factor_row09_query full_factor_row29_query).trans
    (by decide +kernel)

theorem full_entry_09_29 :
    IntegerResidualGenerated.K0.EntryIdentity 9 29 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 9 29
    172142765725633560 (-18232753492503) 23843240495011
    (full_gram_row09_query 29) (full_residual_row09_query 29)
    complete_dot_09_29 (by decide +kernel)

theorem complete_dot_09_30 :
    (∑ k, IntegerResidualGenerated.K0.cnum 9 k * IntegerResidualGenerated.K0.cnum 30 k) = (-88279391730583) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 9 30
    fullFactorRow09 fullFactorRow30 full_factor_row09_query full_factor_row30_query).trans
    (by decide +kernel)

theorem full_entry_09_30 :
    IntegerResidualGenerated.K0.EntryIdentity 9 30 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 9 30
    (-637357154710120020) 14162766397659 (-88279391730583)
    (full_gram_row09_query 30) (full_residual_row09_query 30)
    complete_dot_09_30 (by decide +kernel)

theorem complete_dot_09_31 :
    (∑ k, IntegerResidualGenerated.K0.cnum 9 k * IntegerResidualGenerated.K0.cnum 31 k) = 17551925123439 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 9 31
    fullFactorRow09 fullFactorRow31 full_factor_row09_query full_factor_row31_query).trans
    (by decide +kernel)

theorem full_entry_09_31 :
    IntegerResidualGenerated.K0.EntryIdentity 9 31 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 9 31
    126720950987036340 35882809780653 17551925123439
    (full_gram_row09_query 31) (full_residual_row09_query 31)
    complete_dot_09_31 (by decide +kernel)

theorem complete_dot_09_32 :
    (∑ k, IntegerResidualGenerated.K0.cnum 9 k * IntegerResidualGenerated.K0.cnum 32 k) = 23843239586302 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 9 32
    fullFactorRow09 fullFactorRow32 full_factor_row09_query full_factor_row32_query).trans
    (by decide +kernel)

theorem full_entry_09_32 :
    IntegerResidualGenerated.K0.EntryIdentity 9 32 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 9 32
    172142765725633560 (-11672080789446) 23843239586302
    (full_gram_row09_query 32) (full_residual_row09_query 32)
    complete_dot_09_32 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
