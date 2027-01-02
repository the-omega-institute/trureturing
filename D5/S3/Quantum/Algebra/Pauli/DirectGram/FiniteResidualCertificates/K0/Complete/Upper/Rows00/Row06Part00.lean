/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Upper/Rows00/Row06Part00
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_entry_06_06 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Upper/Rows00/Row06Part00.full_entry_06_06
   digest: Exact full_entry_06_06 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row28
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row29
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Gram.Row06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Residual.Row06

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_06_06 :
    (∑ k, IntegerResidualGenerated.K0.cnum 6 k * IntegerResidualGenerated.K0.cnum 6 k) = 159745045066463 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 6 6
    fullFactorRow06 fullFactorRow06 full_factor_row06_query full_factor_row06_query).trans
    (by decide +kernel)

theorem full_entry_06_06 :
    IntegerResidualGenerated.K0.EntryIdentity 6 6 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 6 6
    1160542665345899385 7219702091266612101 159745045066463
    (full_gram_row06_query 6) (full_residual_row06_query 6)
    complete_dot_06_06 (by decide +kernel)

theorem complete_dot_06_07 :
    (∑ k, IntegerResidualGenerated.K0.cnum 6 k * IntegerResidualGenerated.K0.cnum 7 k) = 90385142458348 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 6 7
    fullFactorRow06 fullFactorRow07 full_factor_row06_query full_factor_row07_query).trans
    (by decide +kernel)

theorem full_entry_06_07 :
    IntegerResidualGenerated.K0.EntryIdentity 6 7 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 6 7
    652560175251144105 (-35870790410004) 90385142458348
    (full_gram_row06_query 7) (full_residual_row06_query 7)
    complete_dot_06_07 (by decide +kernel)

theorem complete_dot_06_08 :
    (∑ k, IntegerResidualGenerated.K0.cnum 6 k * IntegerResidualGenerated.K0.cnum 8 k) = (-65128773517046) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 6 8
    fullFactorRow06 fullFactorRow08 full_factor_row06_query full_factor_row08_query).trans
    (by decide +kernel)

theorem full_entry_06_08 :
    IntegerResidualGenerated.K0.EntryIdentity 6 8 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 6 8
    (-470215009082123910) (-48520640159442) (-65128773517046)
    (full_gram_row06_query 8) (full_residual_row06_query 8)
    complete_dot_06_08 (by decide +kernel)

theorem complete_dot_06_09 :
    (∑ k, IntegerResidualGenerated.K0.cnum 6 k * IntegerResidualGenerated.K0.cnum 9 k) = 30028046004155 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 6 9
    fullFactorRow06 fullFactorRow09 full_factor_row06_query full_factor_row09_query).trans
    (by decide +kernel)

theorem full_entry_06_09 :
    IntegerResidualGenerated.K0.EntryIdentity 6 9 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 6 9
    216795638824744320 (-36958811836815) 30028046004155
    (full_gram_row06_query 9) (full_residual_row06_query 9)
    complete_dot_06_09 (by decide +kernel)

theorem complete_dot_06_10 :
    (∑ k, IntegerResidualGenerated.K0.cnum 6 k * IntegerResidualGenerated.K0.cnum 10 k) = 90385132527881 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 6 10
    fullFactorRow06 fullFactorRow10 full_factor_row06_query full_factor_row10_query).trans
    (by decide +kernel)

theorem full_entry_06_10 :
    IntegerResidualGenerated.K0.EntryIdentity 6 10 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 6 10
    652560175251144105 35824927113987 90385132527881
    (full_gram_row06_query 10) (full_residual_row06_query 10)
    complete_dot_06_10 (by decide +kernel)

theorem complete_dot_06_11 :
    (∑ k, IntegerResidualGenerated.K0.cnum 6 k * IntegerResidualGenerated.K0.cnum 11 k) = 30028042013470 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 6 11
    fullFactorRow06 fullFactorRow11 full_factor_row06_query full_factor_row11_query).trans
    (by decide +kernel)

theorem full_entry_06_11 :
    IntegerResidualGenerated.K0.EntryIdentity 6 11 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 6 11
    216795638824744320 (-8146972022310) 30028042013470
    (full_gram_row06_query 11) (full_residual_row06_query 11)
    complete_dot_06_11 (by decide +kernel)

theorem complete_dot_06_12 :
    (∑ k, IntegerResidualGenerated.K0.cnum 6 k * IntegerResidualGenerated.K0.cnum 12 k) = (-65128773517046) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 6 12
    fullFactorRow06 fullFactorRow12 full_factor_row06_query full_factor_row12_query).trans
    (by decide +kernel)

theorem full_entry_06_12 :
    IntegerResidualGenerated.K0.EntryIdentity 6 12 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 6 12
    (-470215009082123910) (-48520640159442) (-65128773517046)
    (full_gram_row06_query 12) (full_residual_row06_query 12)
    complete_dot_06_12 (by decide +kernel)

theorem complete_dot_06_13 :
    (∑ k, IntegerResidualGenerated.K0.cnum 6 k * IntegerResidualGenerated.K0.cnum 13 k) = 30028046004155 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 6 13
    fullFactorRow06 fullFactorRow13 full_factor_row06_query full_factor_row13_query).trans
    (by decide +kernel)

theorem full_entry_06_13 :
    IntegerResidualGenerated.K0.EntryIdentity 6 13 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 6 13
    216795638824744320 (-36958811836815) 30028046004155
    (full_gram_row06_query 13) (full_residual_row06_query 13)
    complete_dot_06_13 (by decide +kernel)

theorem complete_dot_06_14 :
    (∑ k, IntegerResidualGenerated.K0.cnum 6 k * IntegerResidualGenerated.K0.cnum 14 k) = 90385132527881 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 6 14
    fullFactorRow06 fullFactorRow14 full_factor_row06_query full_factor_row14_query).trans
    (by decide +kernel)

theorem full_entry_06_14 :
    IntegerResidualGenerated.K0.EntryIdentity 6 14 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 6 14
    652560175251144105 35824927113987 90385132527881
    (full_gram_row06_query 14) (full_residual_row06_query 14)
    complete_dot_06_14 (by decide +kernel)

theorem complete_dot_06_15 :
    (∑ k, IntegerResidualGenerated.K0.cnum 6 k * IntegerResidualGenerated.K0.cnum 15 k) = 30028042013470 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 6 15
    fullFactorRow06 fullFactorRow15 full_factor_row06_query full_factor_row15_query).trans
    (by decide +kernel)

theorem full_entry_06_15 :
    IntegerResidualGenerated.K0.EntryIdentity 6 15 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 6 15
    216795638824744320 (-8146972022310) 30028042013470
    (full_gram_row06_query 15) (full_residual_row06_query 15)
    complete_dot_06_15 (by decide +kernel)

theorem complete_dot_06_16 :
    (∑ k, IntegerResidualGenerated.K0.cnum 6 k * IntegerResidualGenerated.K0.cnum 16 k) = (-88279389116240) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 6 16
    fullFactorRow06 fullFactorRow16 full_factor_row06_query full_factor_row16_query).trans
    (by decide +kernel)

theorem full_entry_06_16 :
    IntegerResidualGenerated.K0.EntryIdentity 6 16 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 6 16
    (-637357154710120020) (-4712196606480) (-88279389116240)
    (full_gram_row06_query 16) (full_residual_row06_query 16)
    complete_dot_06_16 (by decide +kernel)

theorem complete_dot_06_17 :
    (∑ k, IntegerResidualGenerated.K0.cnum 6 k * IntegerResidualGenerated.K0.cnum 17 k) = 23843240401068 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 6 17
    fullFactorRow06 fullFactorRow17 full_factor_row06_query full_factor_row17_query).trans
    (by decide +kernel)

theorem full_entry_06_17 :
    IntegerResidualGenerated.K0.EntryIdentity 6 17 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 6 17
    172142765725633560 (-17554506357564) 23843240401068
    (full_gram_row06_query 17) (full_residual_row06_query 17)
    complete_dot_06_17 (by decide +kernel)

theorem complete_dot_06_18 :
    (∑ k, IntegerResidualGenerated.K0.cnum 6 k * IntegerResidualGenerated.K0.cnum 18 k) = 17551919338752 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 6 18
    fullFactorRow06 fullFactorRow18 full_factor_row06_query full_factor_row18_query).trans
    (by decide +kernel)

theorem full_entry_06_18 :
    IntegerResidualGenerated.K0.EntryIdentity 6 18 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 6 18
    126720950987036340 77646936796704 17551919338752
    (full_gram_row06_query 18) (full_residual_row06_query 18)
    complete_dot_06_18 (by decide +kernel)

theorem complete_dot_06_19 :
    (∑ k, IntegerResidualGenerated.K0.cnum 6 k * IntegerResidualGenerated.K0.cnum 19 k) = 23843236684661 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 6 19
    fullFactorRow06 fullFactorRow19 full_factor_row06_query full_factor_row19_query).trans
    (by decide +kernel)

theorem full_entry_06_19 :
    IntegerResidualGenerated.K0.EntryIdentity 6 19 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 6 19
    172142765725633560 9277108558047 23843236684661
    (full_gram_row06_query 19) (full_residual_row06_query 19)
    complete_dot_06_19 (by decide +kernel)

theorem complete_dot_06_20 :
    (∑ k, IntegerResidualGenerated.K0.cnum 6 k * IntegerResidualGenerated.K0.cnum 20 k) = 17551932049319 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 6 20
    fullFactorRow06 fullFactorRow20 full_factor_row06_query full_factor_row20_query).trans
    (by decide +kernel)

theorem full_entry_06_20 :
    IntegerResidualGenerated.K0.EntryIdentity 6 20 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 6 20
    126720950987036340 (-14120471644587) 17551932049319
    (full_gram_row06_query 20) (full_residual_row06_query 20)
    complete_dot_06_20 (by decide +kernel)

theorem complete_dot_06_21 :
    (∑ k, IntegerResidualGenerated.K0.cnum 6 k * IntegerResidualGenerated.K0.cnum 21 k) = 23843235820484 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 6 21
    fullFactorRow06 fullFactorRow21 full_factor_row06_query full_factor_row21_query).trans
    (by decide +kernel)

theorem full_entry_06_21 :
    IntegerResidualGenerated.K0.EntryIdentity 6 21 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 6 21
    172142765725633560 15516270329868 23843235820484
    (full_gram_row06_query 21) (full_residual_row06_query 21)
    complete_dot_06_21 (by decide +kernel)

theorem complete_dot_06_22 :
    (∑ k, IntegerResidualGenerated.K0.cnum 6 k * IntegerResidualGenerated.K0.cnum 22 k) = 23843235820484 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 6 22
    fullFactorRow06 fullFactorRow22 full_factor_row06_query full_factor_row22_query).trans
    (by decide +kernel)

theorem full_entry_06_22 :
    IntegerResidualGenerated.K0.EntryIdentity 6 22 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 6 22
    172142765725633560 15516270329868 23843235820484
    (full_gram_row06_query 22) (full_residual_row06_query 22)
    complete_dot_06_22 (by decide +kernel)

theorem complete_dot_06_23 :
    (∑ k, IntegerResidualGenerated.K0.cnum 6 k * IntegerResidualGenerated.K0.cnum 23 k) = (-88279389116240) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 6 23
    fullFactorRow06 fullFactorRow23 full_factor_row06_query full_factor_row23_query).trans
    (by decide +kernel)

theorem full_entry_06_23 :
    IntegerResidualGenerated.K0.EntryIdentity 6 23 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 6 23
    (-637357154710120020) (-4712196606480) (-88279389116240)
    (full_gram_row06_query 23) (full_residual_row06_query 23)
    complete_dot_06_23 (by decide +kernel)

theorem complete_dot_06_24 :
    (∑ k, IntegerResidualGenerated.K0.cnum 6 k * IntegerResidualGenerated.K0.cnum 24 k) = 23843240401068 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 6 24
    fullFactorRow06 fullFactorRow24 full_factor_row06_query full_factor_row24_query).trans
    (by decide +kernel)

theorem full_entry_06_24 :
    IntegerResidualGenerated.K0.EntryIdentity 6 24 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 6 24
    172142765725633560 (-17554506357564) 23843240401068
    (full_gram_row06_query 24) (full_residual_row06_query 24)
    complete_dot_06_24 (by decide +kernel)

theorem complete_dot_06_25 :
    (∑ k, IntegerResidualGenerated.K0.cnum 6 k * IntegerResidualGenerated.K0.cnum 25 k) = 17551919338752 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 6 25
    fullFactorRow06 fullFactorRow25 full_factor_row06_query full_factor_row25_query).trans
    (by decide +kernel)

theorem full_entry_06_25 :
    IntegerResidualGenerated.K0.EntryIdentity 6 25 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 6 25
    126720950987036340 77646936796704 17551919338752
    (full_gram_row06_query 25) (full_residual_row06_query 25)
    complete_dot_06_25 (by decide +kernel)

theorem complete_dot_06_26 :
    (∑ k, IntegerResidualGenerated.K0.cnum 6 k * IntegerResidualGenerated.K0.cnum 26 k) = 23843236684661 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 6 26
    fullFactorRow06 fullFactorRow26 full_factor_row06_query full_factor_row26_query).trans
    (by decide +kernel)

theorem full_entry_06_26 :
    IntegerResidualGenerated.K0.EntryIdentity 6 26 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 6 26
    172142765725633560 9277108558047 23843236684661
    (full_gram_row06_query 26) (full_residual_row06_query 26)
    complete_dot_06_26 (by decide +kernel)

theorem complete_dot_06_27 :
    (∑ k, IntegerResidualGenerated.K0.cnum 6 k * IntegerResidualGenerated.K0.cnum 27 k) = 17551932049319 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 6 27
    fullFactorRow06 fullFactorRow27 full_factor_row06_query full_factor_row27_query).trans
    (by decide +kernel)

theorem full_entry_06_27 :
    IntegerResidualGenerated.K0.EntryIdentity 6 27 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 6 27
    126720950987036340 (-14120471644587) 17551932049319
    (full_gram_row06_query 27) (full_residual_row06_query 27)
    complete_dot_06_27 (by decide +kernel)

theorem complete_dot_06_28 :
    (∑ k, IntegerResidualGenerated.K0.cnum 6 k * IntegerResidualGenerated.K0.cnum 28 k) = 23843235820484 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 6 28
    fullFactorRow06 fullFactorRow28 full_factor_row06_query full_factor_row28_query).trans
    (by decide +kernel)

theorem full_entry_06_28 :
    IntegerResidualGenerated.K0.EntryIdentity 6 28 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 6 28
    172142765725633560 15516270329868 23843235820484
    (full_gram_row06_query 28) (full_residual_row06_query 28)
    complete_dot_06_28 (by decide +kernel)

theorem complete_dot_06_29 :
    (∑ k, IntegerResidualGenerated.K0.cnum 6 k * IntegerResidualGenerated.K0.cnum 29 k) = 23843235820484 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 6 29
    fullFactorRow06 fullFactorRow29 full_factor_row06_query full_factor_row29_query).trans
    (by decide +kernel)

theorem full_entry_06_29 :
    IntegerResidualGenerated.K0.EntryIdentity 6 29 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 6 29
    172142765725633560 15516270329868 23843235820484
    (full_gram_row06_query 29) (full_residual_row06_query 29)
    complete_dot_06_29 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
