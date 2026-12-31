/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Upper/Rows00/Row11Part00
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_entry_11_11 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Upper/Rows00/Row11Part00.full_entry_11_11
   digest: Exact full_entry_11_11 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row33
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row34
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Gram.Row11
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Residual.Row11

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_11_11 :
    (∑ k, IntegerResidualGenerated.K0.cnum 11 k * IntegerResidualGenerated.K0.cnum 11 k) = 159745028242956 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 11 11
    fullFactorRow11 fullFactorRow11 full_factor_row11_query full_factor_row11_query).trans
    (by decide +kernel)

theorem full_entry_11_11 :
    IntegerResidualGenerated.K0.EntryIdentity 11 11 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 11 11
    1160542665345899385 7219823553168216012 159745028242956
    (full_gram_row11_query 11) (full_residual_row11_query 11)
    complete_dot_11_11 (by decide +kernel)

theorem complete_dot_11_12 :
    (∑ k, IntegerResidualGenerated.K0.cnum 11 k * IntegerResidualGenerated.K0.cnum 12 k) = (-65128770131631) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 11 12
    fullFactorRow11 fullFactorRow12 full_factor_row11_query full_factor_row12_query).trans
    (by decide +kernel)

theorem full_entry_11_12 :
    IntegerResidualGenerated.K0.EntryIdentity 11 12 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 11 12
    (-470215009082123910) (-72962567970237) (-65128770131631)
    (full_gram_row11_query 12) (full_residual_row11_query 12)
    complete_dot_11_12 (by decide +kernel)

theorem complete_dot_11_13 :
    (∑ k, IntegerResidualGenerated.K0.cnum 11 k * IntegerResidualGenerated.K0.cnum 13 k) = 30028038202126 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 11 13
    fullFactorRow11 fullFactorRow13 full_factor_row11_query full_factor_row13_query).trans
    (by decide +kernel)

theorem full_entry_11_13 :
    IntegerResidualGenerated.K0.EntryIdentity 11 13 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 11 13
    216795638824744320 19370066482602 30028038202126
    (full_gram_row11_query 13) (full_residual_row11_query 13)
    complete_dot_11_13 (by decide +kernel)

theorem complete_dot_11_14 :
    (∑ k, IntegerResidualGenerated.K0.cnum 11 k * IntegerResidualGenerated.K0.cnum 14 k) = 30028042801690 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 11 14
    fullFactorRow11 fullFactorRow14 full_factor_row11_query full_factor_row14_query).trans
    (by decide +kernel)

theorem full_entry_11_14 :
    IntegerResidualGenerated.K0.EntryIdentity 11 14 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 11 14
    216795638824744320 (-13837741496370) 30028042801690
    (full_gram_row11_query 14) (full_residual_row11_query 14)
    complete_dot_11_14 (by decide +kernel)

theorem complete_dot_11_15 :
    (∑ k, IntegerResidualGenerated.K0.cnum 11 k * IntegerResidualGenerated.K0.cnum 15 k) = 90385126595551 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 11 15
    fullFactorRow11 fullFactorRow15 full_factor_row11_query full_factor_row15_query).trans
    (by decide +kernel)

theorem full_entry_11_15 :
    IntegerResidualGenerated.K0.EntryIdentity 11 15 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 11 15
    652560175251144105 78655003075077 90385126595551
    (full_gram_row11_query 15) (full_residual_row11_query 15)
    complete_dot_11_15 (by decide +kernel)

theorem complete_dot_11_16 :
    (∑ k, IntegerResidualGenerated.K0.cnum 11 k * IntegerResidualGenerated.K0.cnum 16 k) = (-88279391073604) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 11 16
    fullFactorRow11 fullFactorRow16 full_factor_row11_query full_factor_row16_query).trans
    (by decide +kernel)

theorem full_entry_11_16 :
    IntegerResidualGenerated.K0.EntryIdentity 11 16 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 11 16
    (-637357154710120020) 9419527151892 (-88279391073604)
    (full_gram_row11_query 16) (full_residual_row11_query 16)
    complete_dot_11_16 (by decide +kernel)

theorem complete_dot_11_17 :
    (∑ k, IntegerResidualGenerated.K0.cnum 11 k * IntegerResidualGenerated.K0.cnum 17 k) = 23843239467422 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 11 17
    fullFactorRow11 fullFactorRow17 full_factor_row11_query full_factor_row17_query).trans
    (by decide +kernel)

theorem full_entry_11_17 :
    IntegerResidualGenerated.K0.EntryIdentity 11 17 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 11 17
    172142765725633560 (-10813794175206) 23843239467422
    (full_gram_row11_query 17) (full_residual_row11_query 17)
    complete_dot_11_17 (by decide +kernel)

theorem complete_dot_11_18 :
    (∑ k, IntegerResidualGenerated.K0.cnum 11 k * IntegerResidualGenerated.K0.cnum 18 k) = 23843235980697 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 11 18
    fullFactorRow11 fullFactorRow18 full_factor_row11_query full_factor_row18_query).trans
    (by decide +kernel)

theorem full_entry_11_18 :
    IntegerResidualGenerated.K0.EntryIdentity 11 18 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 11 18
    172142765725633560 14359568838219 23843235980697
    (full_gram_row11_query 18) (full_residual_row11_query 18)
    complete_dot_11_18 (by decide +kernel)

theorem complete_dot_11_19 :
    (∑ k, IntegerResidualGenerated.K0.cnum 11 k * IntegerResidualGenerated.K0.cnum 19 k) = 17551928240664 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 11 19
    fullFactorRow11 fullFactorRow19 full_factor_row11_query full_factor_row19_query).trans
    (by decide +kernel)

theorem full_entry_11_19 :
    IntegerResidualGenerated.K0.EntryIdentity 11 19 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 11 19
    126720950987036340 13377152890728 17551928240664
    (full_gram_row11_query 19) (full_residual_row11_query 19)
    complete_dot_11_19 (by decide +kernel)

theorem complete_dot_11_20 :
    (∑ k, IntegerResidualGenerated.K0.cnum 11 k * IntegerResidualGenerated.K0.cnum 20 k) = 23843239736770 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 11 20
    fullFactorRow11 fullFactorRow20 full_factor_row11_query full_factor_row20_query).trans
    (by decide +kernel)

theorem full_entry_11_20 :
    IntegerResidualGenerated.K0.EntryIdentity 11 20 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 11 20
    172142765725633560 (-12758425593210) 23843239736770
    (full_gram_row11_query 20) (full_residual_row11_query 20)
    complete_dot_11_20 (by decide +kernel)

theorem complete_dot_11_21 :
    (∑ k, IntegerResidualGenerated.K0.cnum 11 k * IntegerResidualGenerated.K0.cnum 21 k) = 17551925794476 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 11 21
    fullFactorRow11 fullFactorRow21 full_factor_row11_query full_factor_row21_query).trans
    (by decide +kernel)

theorem full_entry_11_21 :
    IntegerResidualGenerated.K0.EntryIdentity 11 21 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 11 21
    126720950987036340 31038074966052 17551925794476
    (full_gram_row11_query 21) (full_residual_row11_query 21)
    complete_dot_11_21 (by decide +kernel)

theorem complete_dot_11_22 :
    (∑ k, IntegerResidualGenerated.K0.cnum 11 k * IntegerResidualGenerated.K0.cnum 22 k) = 23843240412169 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 11 22
    fullFactorRow11 fullFactorRow22 full_factor_row11_query full_factor_row22_query).trans
    (by decide +kernel)

theorem full_entry_11_22 :
    IntegerResidualGenerated.K0.EntryIdentity 11 22 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 11 22
    172142765725633560 (-17634653057637) 23843240412169
    (full_gram_row11_query 22) (full_residual_row11_query 22)
    complete_dot_11_22 (by decide +kernel)

theorem complete_dot_11_23 :
    (∑ k, IntegerResidualGenerated.K0.cnum 11 k * IntegerResidualGenerated.K0.cnum 23 k) = (-88279391073604) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 11 23
    fullFactorRow11 fullFactorRow23 full_factor_row11_query full_factor_row23_query).trans
    (by decide +kernel)

theorem full_entry_11_23 :
    IntegerResidualGenerated.K0.EntryIdentity 11 23 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 11 23
    (-637357154710120020) 9419527151892 (-88279391073604)
    (full_gram_row11_query 23) (full_residual_row11_query 23)
    complete_dot_11_23 (by decide +kernel)

theorem complete_dot_11_24 :
    (∑ k, IntegerResidualGenerated.K0.cnum 11 k * IntegerResidualGenerated.K0.cnum 24 k) = 23843239467422 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 11 24
    fullFactorRow11 fullFactorRow24 full_factor_row11_query full_factor_row24_query).trans
    (by decide +kernel)

theorem full_entry_11_24 :
    IntegerResidualGenerated.K0.EntryIdentity 11 24 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 11 24
    172142765725633560 (-10813794175206) 23843239467422
    (full_gram_row11_query 24) (full_residual_row11_query 24)
    complete_dot_11_24 (by decide +kernel)

theorem complete_dot_11_25 :
    (∑ k, IntegerResidualGenerated.K0.cnum 11 k * IntegerResidualGenerated.K0.cnum 25 k) = 23843235980697 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 11 25
    fullFactorRow11 fullFactorRow25 full_factor_row11_query full_factor_row25_query).trans
    (by decide +kernel)

theorem full_entry_11_25 :
    IntegerResidualGenerated.K0.EntryIdentity 11 25 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 11 25
    172142765725633560 14359568838219 23843235980697
    (full_gram_row11_query 25) (full_residual_row11_query 25)
    complete_dot_11_25 (by decide +kernel)

theorem complete_dot_11_26 :
    (∑ k, IntegerResidualGenerated.K0.cnum 11 k * IntegerResidualGenerated.K0.cnum 26 k) = 17551928240664 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 11 26
    fullFactorRow11 fullFactorRow26 full_factor_row11_query full_factor_row26_query).trans
    (by decide +kernel)

theorem full_entry_11_26 :
    IntegerResidualGenerated.K0.EntryIdentity 11 26 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 11 26
    126720950987036340 13377152890728 17551928240664
    (full_gram_row11_query 26) (full_residual_row11_query 26)
    complete_dot_11_26 (by decide +kernel)

theorem complete_dot_11_27 :
    (∑ k, IntegerResidualGenerated.K0.cnum 11 k * IntegerResidualGenerated.K0.cnum 27 k) = 23843239736770 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 11 27
    fullFactorRow11 fullFactorRow27 full_factor_row11_query full_factor_row27_query).trans
    (by decide +kernel)

theorem full_entry_11_27 :
    IntegerResidualGenerated.K0.EntryIdentity 11 27 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 11 27
    172142765725633560 (-12758425593210) 23843239736770
    (full_gram_row11_query 27) (full_residual_row11_query 27)
    complete_dot_11_27 (by decide +kernel)

theorem complete_dot_11_28 :
    (∑ k, IntegerResidualGenerated.K0.cnum 11 k * IntegerResidualGenerated.K0.cnum 28 k) = 17551925794476 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 11 28
    fullFactorRow11 fullFactorRow28 full_factor_row11_query full_factor_row28_query).trans
    (by decide +kernel)

theorem full_entry_11_28 :
    IntegerResidualGenerated.K0.EntryIdentity 11 28 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 11 28
    126720950987036340 31038074966052 17551925794476
    (full_gram_row11_query 28) (full_residual_row11_query 28)
    complete_dot_11_28 (by decide +kernel)

theorem complete_dot_11_29 :
    (∑ k, IntegerResidualGenerated.K0.cnum 11 k * IntegerResidualGenerated.K0.cnum 29 k) = 23843240412169 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 11 29
    fullFactorRow11 fullFactorRow29 full_factor_row11_query full_factor_row29_query).trans
    (by decide +kernel)

theorem full_entry_11_29 :
    IntegerResidualGenerated.K0.EntryIdentity 11 29 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 11 29
    172142765725633560 (-17634653057637) 23843240412169
    (full_gram_row11_query 29) (full_residual_row11_query 29)
    complete_dot_11_29 (by decide +kernel)

theorem complete_dot_11_30 :
    (∑ k, IntegerResidualGenerated.K0.cnum 11 k * IntegerResidualGenerated.K0.cnum 30 k) = (-88279391073604) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 11 30
    fullFactorRow11 fullFactorRow30 full_factor_row11_query full_factor_row30_query).trans
    (by decide +kernel)

theorem full_entry_11_30 :
    IntegerResidualGenerated.K0.EntryIdentity 11 30 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 11 30
    (-637357154710120020) 9419527151892 (-88279391073604)
    (full_gram_row11_query 30) (full_residual_row11_query 30)
    complete_dot_11_30 (by decide +kernel)

theorem complete_dot_11_31 :
    (∑ k, IntegerResidualGenerated.K0.cnum 11 k * IntegerResidualGenerated.K0.cnum 31 k) = 23843239467422 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 11 31
    fullFactorRow11 fullFactorRow31 full_factor_row11_query full_factor_row31_query).trans
    (by decide +kernel)

theorem full_entry_11_31 :
    IntegerResidualGenerated.K0.EntryIdentity 11 31 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 11 31
    172142765725633560 (-10813794175206) 23843239467422
    (full_gram_row11_query 31) (full_residual_row11_query 31)
    complete_dot_11_31 (by decide +kernel)

theorem complete_dot_11_32 :
    (∑ k, IntegerResidualGenerated.K0.cnum 11 k * IntegerResidualGenerated.K0.cnum 32 k) = 23843235980697 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 11 32
    fullFactorRow11 fullFactorRow32 full_factor_row11_query full_factor_row32_query).trans
    (by decide +kernel)

theorem full_entry_11_32 :
    IntegerResidualGenerated.K0.EntryIdentity 11 32 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 11 32
    172142765725633560 14359568838219 23843235980697
    (full_gram_row11_query 32) (full_residual_row11_query 32)
    complete_dot_11_32 (by decide +kernel)

theorem complete_dot_11_33 :
    (∑ k, IntegerResidualGenerated.K0.cnum 11 k * IntegerResidualGenerated.K0.cnum 33 k) = 17551928240664 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 11 33
    fullFactorRow11 fullFactorRow33 full_factor_row11_query full_factor_row33_query).trans
    (by decide +kernel)

theorem full_entry_11_33 :
    IntegerResidualGenerated.K0.EntryIdentity 11 33 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 11 33
    126720950987036340 13377152890728 17551928240664
    (full_gram_row11_query 33) (full_residual_row11_query 33)
    complete_dot_11_33 (by decide +kernel)

theorem complete_dot_11_34 :
    (∑ k, IntegerResidualGenerated.K0.cnum 11 k * IntegerResidualGenerated.K0.cnum 34 k) = 23843239736770 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 11 34
    fullFactorRow11 fullFactorRow34 full_factor_row11_query full_factor_row34_query).trans
    (by decide +kernel)

theorem full_entry_11_34 :
    IntegerResidualGenerated.K0.EntryIdentity 11 34 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 11 34
    172142765725633560 (-12758425593210) 23843239736770
    (full_gram_row11_query 34) (full_residual_row11_query 34)
    complete_dot_11_34 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
