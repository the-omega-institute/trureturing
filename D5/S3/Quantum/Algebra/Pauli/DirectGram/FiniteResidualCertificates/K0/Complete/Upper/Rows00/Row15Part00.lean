/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Upper/Rows00/Row15Part00
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_entry_15_15 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Upper/Rows00/Row15Part00.full_entry_15_15
   digest: Exact full_entry_15_15 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row35
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row36
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row37
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row38
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Gram.Row15
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Residual.Row15

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_15_15 :
    (∑ k, IntegerResidualGenerated.K0.cnum 15 k * IntegerResidualGenerated.K0.cnum 15 k) = 159745024861942 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 15 15
    fullFactorRow15 fullFactorRow15 full_factor_row15_query full_factor_row15_query).trans
    (by decide +kernel)

theorem full_entry_15_15 :
    IntegerResidualGenerated.K0.EntryIdentity 15 15 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 15 15
    1160542665345899385 7219847963321805834 159745024861942
    (full_gram_row15_query 15) (full_residual_row15_query 15)
    complete_dot_15_15 (by decide +kernel)

theorem complete_dot_15_16 :
    (∑ k, IntegerResidualGenerated.K0.cnum 15 k * IntegerResidualGenerated.K0.cnum 16 k) = (-88279383331855) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 15 16
    fullFactorRow15 fullFactorRow16 full_factor_row15_query full_factor_row16_query).trans
    (by decide +kernel)

theorem full_entry_15_16 :
    IntegerResidualGenerated.K0.EntryIdentity 15 16 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 15 16
    (-637357154710120020) (-46474143251085) (-88279383331855)
    (full_gram_row15_query 16) (full_residual_row15_query 16)
    complete_dot_15_16 (by decide +kernel)

theorem complete_dot_15_17 :
    (∑ k, IntegerResidualGenerated.K0.cnum 15 k * IntegerResidualGenerated.K0.cnum 17 k) = 23843238344256 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 15 17
    fullFactorRow15 fullFactorRow17 full_factor_row15_query full_factor_row17_query).trans
    (by decide +kernel)

theorem full_entry_15_17 :
    IntegerResidualGenerated.K0.EntryIdentity 15 17 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 15 17
    172142765725633560 (-2704790613888) 23843238344256
    (full_gram_row15_query 17) (full_residual_row15_query 17)
    complete_dot_15_17 (by decide +kernel)

theorem complete_dot_15_18 :
    (∑ k, IntegerResidualGenerated.K0.cnum 15 k * IntegerResidualGenerated.K0.cnum 18 k) = 23843238609914 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 15 18
    fullFactorRow15 fullFactorRow18 full_factor_row15_query full_factor_row18_query).trans
    (by decide +kernel)

theorem full_entry_15_18 :
    IntegerResidualGenerated.K0.EntryIdentity 15 18 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 15 18
    172142765725633560 (-4622781069522) 23843238609914
    (full_gram_row15_query 18) (full_residual_row15_query 18)
    complete_dot_15_18 (by decide +kernel)

theorem complete_dot_15_19 :
    (∑ k, IntegerResidualGenerated.K0.cnum 15 k * IntegerResidualGenerated.K0.cnum 19 k) = 17551927914370 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 15 19
    fullFactorRow15 fullFactorRow19 full_factor_row15_query full_factor_row19_query).trans
    (by decide +kernel)

theorem full_entry_15_19 :
    IntegerResidualGenerated.K0.EntryIdentity 15 19 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 15 19
    126720950987036340 15732921501990 17551927914370
    (full_gram_row15_query 19) (full_residual_row15_query 19)
    complete_dot_15_19 (by decide +kernel)

theorem complete_dot_15_20 :
    (∑ k, IntegerResidualGenerated.K0.cnum 15 k * IntegerResidualGenerated.K0.cnum 20 k) = 23843240136294 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 15 20
    fullFactorRow15 fullFactorRow20 full_factor_row15_query full_factor_row20_query).trans
    (by decide +kernel)

theorem full_entry_15_20 :
    IntegerResidualGenerated.K0.EntryIdentity 15 20 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 15 20
    172142765725633560 (-15642898181262) 23843240136294
    (full_gram_row15_query 20) (full_residual_row15_query 20)
    complete_dot_15_20 (by decide +kernel)

theorem complete_dot_15_21 :
    (∑ k, IntegerResidualGenerated.K0.cnum 15 k * IntegerResidualGenerated.K0.cnum 21 k) = 23843235840914 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 15 21
    fullFactorRow15 fullFactorRow21 full_factor_row15_query full_factor_row21_query).trans
    (by decide +kernel)

theorem full_entry_15_21 :
    IntegerResidualGenerated.K0.EntryIdentity 15 21 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 15 21
    172142765725633560 15368770367478 23843235840914
    (full_gram_row15_query 21) (full_residual_row15_query 21)
    complete_dot_15_21 (by decide +kernel)

theorem complete_dot_15_22 :
    (∑ k, IntegerResidualGenerated.K0.cnum 15 k * IntegerResidualGenerated.K0.cnum 22 k) = 17551928254973 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 15 22
    fullFactorRow15 fullFactorRow22 full_factor_row15_query full_factor_row22_query).trans
    (by decide +kernel)

theorem full_entry_15_22 :
    IntegerResidualGenerated.K0.EntryIdentity 15 22 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 15 22
    126720950987036340 13273845158871 17551928254973
    (full_gram_row15_query 22) (full_residual_row15_query 22)
    complete_dot_15_22 (by decide +kernel)

theorem complete_dot_15_23 :
    (∑ k, IntegerResidualGenerated.K0.cnum 15 k * IntegerResidualGenerated.K0.cnum 23 k) = (-88279383331855) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 15 23
    fullFactorRow15 fullFactorRow23 full_factor_row15_query full_factor_row23_query).trans
    (by decide +kernel)

theorem full_entry_15_23 :
    IntegerResidualGenerated.K0.EntryIdentity 15 23 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 15 23
    (-637357154710120020) (-46474143251085) (-88279383331855)
    (full_gram_row15_query 23) (full_residual_row15_query 23)
    complete_dot_15_23 (by decide +kernel)

theorem complete_dot_15_24 :
    (∑ k, IntegerResidualGenerated.K0.cnum 15 k * IntegerResidualGenerated.K0.cnum 24 k) = 23843238344256 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 15 24
    fullFactorRow15 fullFactorRow24 full_factor_row15_query full_factor_row24_query).trans
    (by decide +kernel)

theorem full_entry_15_24 :
    IntegerResidualGenerated.K0.EntryIdentity 15 24 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 15 24
    172142765725633560 (-2704790613888) 23843238344256
    (full_gram_row15_query 24) (full_residual_row15_query 24)
    complete_dot_15_24 (by decide +kernel)

theorem complete_dot_15_25 :
    (∑ k, IntegerResidualGenerated.K0.cnum 15 k * IntegerResidualGenerated.K0.cnum 25 k) = 23843238609914 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 15 25
    fullFactorRow15 fullFactorRow25 full_factor_row15_query full_factor_row25_query).trans
    (by decide +kernel)

theorem full_entry_15_25 :
    IntegerResidualGenerated.K0.EntryIdentity 15 25 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 15 25
    172142765725633560 (-4622781069522) 23843238609914
    (full_gram_row15_query 25) (full_residual_row15_query 25)
    complete_dot_15_25 (by decide +kernel)

theorem complete_dot_15_26 :
    (∑ k, IntegerResidualGenerated.K0.cnum 15 k * IntegerResidualGenerated.K0.cnum 26 k) = 17551927914370 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 15 26
    fullFactorRow15 fullFactorRow26 full_factor_row15_query full_factor_row26_query).trans
    (by decide +kernel)

theorem full_entry_15_26 :
    IntegerResidualGenerated.K0.EntryIdentity 15 26 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 15 26
    126720950987036340 15732921501990 17551927914370
    (full_gram_row15_query 26) (full_residual_row15_query 26)
    complete_dot_15_26 (by decide +kernel)

theorem complete_dot_15_27 :
    (∑ k, IntegerResidualGenerated.K0.cnum 15 k * IntegerResidualGenerated.K0.cnum 27 k) = 23843240136294 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 15 27
    fullFactorRow15 fullFactorRow27 full_factor_row15_query full_factor_row27_query).trans
    (by decide +kernel)

theorem full_entry_15_27 :
    IntegerResidualGenerated.K0.EntryIdentity 15 27 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 15 27
    172142765725633560 (-15642898181262) 23843240136294
    (full_gram_row15_query 27) (full_residual_row15_query 27)
    complete_dot_15_27 (by decide +kernel)

theorem complete_dot_15_28 :
    (∑ k, IntegerResidualGenerated.K0.cnum 15 k * IntegerResidualGenerated.K0.cnum 28 k) = 23843235840914 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 15 28
    fullFactorRow15 fullFactorRow28 full_factor_row15_query full_factor_row28_query).trans
    (by decide +kernel)

theorem full_entry_15_28 :
    IntegerResidualGenerated.K0.EntryIdentity 15 28 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 15 28
    172142765725633560 15368770367478 23843235840914
    (full_gram_row15_query 28) (full_residual_row15_query 28)
    complete_dot_15_28 (by decide +kernel)

theorem complete_dot_15_29 :
    (∑ k, IntegerResidualGenerated.K0.cnum 15 k * IntegerResidualGenerated.K0.cnum 29 k) = 17551928254973 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 15 29
    fullFactorRow15 fullFactorRow29 full_factor_row15_query full_factor_row29_query).trans
    (by decide +kernel)

theorem full_entry_15_29 :
    IntegerResidualGenerated.K0.EntryIdentity 15 29 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 15 29
    126720950987036340 13273845158871 17551928254973
    (full_gram_row15_query 29) (full_residual_row15_query 29)
    complete_dot_15_29 (by decide +kernel)

theorem complete_dot_15_30 :
    (∑ k, IntegerResidualGenerated.K0.cnum 15 k * IntegerResidualGenerated.K0.cnum 30 k) = (-88279383331855) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 15 30
    fullFactorRow15 fullFactorRow30 full_factor_row15_query full_factor_row30_query).trans
    (by decide +kernel)

theorem full_entry_15_30 :
    IntegerResidualGenerated.K0.EntryIdentity 15 30 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 15 30
    (-637357154710120020) (-46474143251085) (-88279383331855)
    (full_gram_row15_query 30) (full_residual_row15_query 30)
    complete_dot_15_30 (by decide +kernel)

theorem complete_dot_15_31 :
    (∑ k, IntegerResidualGenerated.K0.cnum 15 k * IntegerResidualGenerated.K0.cnum 31 k) = 23843238344256 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 15 31
    fullFactorRow15 fullFactorRow31 full_factor_row15_query full_factor_row31_query).trans
    (by decide +kernel)

theorem full_entry_15_31 :
    IntegerResidualGenerated.K0.EntryIdentity 15 31 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 15 31
    172142765725633560 (-2704790613888) 23843238344256
    (full_gram_row15_query 31) (full_residual_row15_query 31)
    complete_dot_15_31 (by decide +kernel)

theorem complete_dot_15_32 :
    (∑ k, IntegerResidualGenerated.K0.cnum 15 k * IntegerResidualGenerated.K0.cnum 32 k) = 23843238609914 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 15 32
    fullFactorRow15 fullFactorRow32 full_factor_row15_query full_factor_row32_query).trans
    (by decide +kernel)

theorem full_entry_15_32 :
    IntegerResidualGenerated.K0.EntryIdentity 15 32 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 15 32
    172142765725633560 (-4622781069522) 23843238609914
    (full_gram_row15_query 32) (full_residual_row15_query 32)
    complete_dot_15_32 (by decide +kernel)

theorem complete_dot_15_33 :
    (∑ k, IntegerResidualGenerated.K0.cnum 15 k * IntegerResidualGenerated.K0.cnum 33 k) = 17551927914370 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 15 33
    fullFactorRow15 fullFactorRow33 full_factor_row15_query full_factor_row33_query).trans
    (by decide +kernel)

theorem full_entry_15_33 :
    IntegerResidualGenerated.K0.EntryIdentity 15 33 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 15 33
    126720950987036340 15732921501990 17551927914370
    (full_gram_row15_query 33) (full_residual_row15_query 33)
    complete_dot_15_33 (by decide +kernel)

theorem complete_dot_15_34 :
    (∑ k, IntegerResidualGenerated.K0.cnum 15 k * IntegerResidualGenerated.K0.cnum 34 k) = 23843240136294 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 15 34
    fullFactorRow15 fullFactorRow34 full_factor_row15_query full_factor_row34_query).trans
    (by decide +kernel)

theorem full_entry_15_34 :
    IntegerResidualGenerated.K0.EntryIdentity 15 34 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 15 34
    172142765725633560 (-15642898181262) 23843240136294
    (full_gram_row15_query 34) (full_residual_row15_query 34)
    complete_dot_15_34 (by decide +kernel)

theorem complete_dot_15_35 :
    (∑ k, IntegerResidualGenerated.K0.cnum 15 k * IntegerResidualGenerated.K0.cnum 35 k) = 23843235840914 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 15 35
    fullFactorRow15 fullFactorRow35 full_factor_row15_query full_factor_row35_query).trans
    (by decide +kernel)

theorem full_entry_15_35 :
    IntegerResidualGenerated.K0.EntryIdentity 15 35 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 15 35
    172142765725633560 15368770367478 23843235840914
    (full_gram_row15_query 35) (full_residual_row15_query 35)
    complete_dot_15_35 (by decide +kernel)

theorem complete_dot_15_36 :
    (∑ k, IntegerResidualGenerated.K0.cnum 15 k * IntegerResidualGenerated.K0.cnum 36 k) = 17551928254973 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 15 36
    fullFactorRow15 fullFactorRow36 full_factor_row15_query full_factor_row36_query).trans
    (by decide +kernel)

theorem full_entry_15_36 :
    IntegerResidualGenerated.K0.EntryIdentity 15 36 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 15 36
    126720950987036340 13273845158871 17551928254973
    (full_gram_row15_query 36) (full_residual_row15_query 36)
    complete_dot_15_36 (by decide +kernel)

theorem complete_dot_15_37 :
    (∑ k, IntegerResidualGenerated.K0.cnum 15 k * IntegerResidualGenerated.K0.cnum 37 k) = (-88279383331855) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 15 37
    fullFactorRow15 fullFactorRow37 full_factor_row15_query full_factor_row37_query).trans
    (by decide +kernel)

theorem full_entry_15_37 :
    IntegerResidualGenerated.K0.EntryIdentity 15 37 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 15 37
    (-637357154710120020) (-46474143251085) (-88279383331855)
    (full_gram_row15_query 37) (full_residual_row15_query 37)
    complete_dot_15_37 (by decide +kernel)

theorem complete_dot_15_38 :
    (∑ k, IntegerResidualGenerated.K0.cnum 15 k * IntegerResidualGenerated.K0.cnum 38 k) = 23843238344256 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 15 38
    fullFactorRow15 fullFactorRow38 full_factor_row15_query full_factor_row38_query).trans
    (by decide +kernel)

theorem full_entry_15_38 :
    IntegerResidualGenerated.K0.EntryIdentity 15 38 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 15 38
    172142765725633560 (-2704790613888) 23843238344256
    (full_gram_row15_query 38) (full_residual_row15_query 38)
    complete_dot_15_38 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
