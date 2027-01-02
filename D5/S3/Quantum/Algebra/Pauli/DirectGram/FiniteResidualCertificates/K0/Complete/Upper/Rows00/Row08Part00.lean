/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Upper/Rows00/Row08Part00
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_entry_08_08 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Upper/Rows00/Row08Part00.full_entry_08_08
   digest: Exact full_entry_08_08 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row30
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row31
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Gram.Row08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Residual.Row08

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_08_08 :
    (∑ k, IntegerResidualGenerated.K0.cnum 8 k * IntegerResidualGenerated.K0.cnum 8 k) = 313169546780840 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 8 8
    fullFactorRow08 fullFactorRow08 full_factor_row08_query full_factor_row08_query).trans
    (by decide +kernel)

theorem full_entry_08_08 :
    IntegerResidualGenerated.K0.EntryIdentity 8 8 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 8 8
    2268232945443962145 7219907173416595680 313169546780840
    (full_gram_row08_query 8) (full_residual_row08_query 8)
    complete_dot_08_08 (by decide +kernel)

theorem complete_dot_08_09 :
    (∑ k, IntegerResidualGenerated.K0.cnum 8 k * IntegerResidualGenerated.K0.cnum 9 k) = (-112905100052250) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 8 9
    fullFactorRow08 fullFactorRow09 full_factor_row08_query full_factor_row09_query).trans
    (by decide +kernel)

theorem full_entry_08_09 :
    IntegerResidualGenerated.K0.EntryIdentity 8 9 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 8 9
    (-815149241816210840) (-48896677700750) (-112905100052250)
    (full_gram_row08_query 9) (full_residual_row08_query 9)
    complete_dot_08_09 (by decide +kernel)

theorem complete_dot_08_10 :
    (∑ k, IntegerResidualGenerated.K0.cnum 8 k * IntegerResidualGenerated.K0.cnum 10 k) = (-112905101815628) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 8 10
    fullFactorRow08 fullFactorRow10 full_factor_row08_query full_factor_row10_query).trans
    (by decide +kernel)

theorem full_entry_08_10 :
    IntegerResidualGenerated.K0.EntryIdentity 8 10 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 8 10
    (-815149241816210840) (-36165488827556) (-112905101815628)
    (full_gram_row08_query 10) (full_residual_row08_query 10)
    complete_dot_08_10 (by decide +kernel)

theorem complete_dot_08_11 :
    (∑ k, IntegerResidualGenerated.K0.cnum 8 k * IntegerResidualGenerated.K0.cnum 11 k) = (-112905103769739) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 8 11
    fullFactorRow08 fullFactorRow11 full_factor_row08_query full_factor_row11_query).trans
    (by decide +kernel)

theorem full_entry_08_11 :
    IntegerResidualGenerated.K0.EntryIdentity 8 11 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 8 11
    (-815149241816210840) (-22057250990753) (-112905103769739)
    (full_gram_row08_query 11) (full_residual_row08_query 11)
    complete_dot_08_11 (by decide +kernel)

theorem complete_dot_08_12 :
    (∑ k, IntegerResidualGenerated.K0.cnum 8 k * IntegerResidualGenerated.K0.cnum 12 k) = 160840448078465 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 8 12
    fullFactorRow08 fullFactorRow12 full_factor_row08_query full_factor_row12_query).trans
    (by decide +kernel)

theorem full_entry_08_12 :
    IntegerResidualGenerated.K0.EntryIdentity 8 12 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 8 12
    1161231628368748860 104023945371555 160840448078465
    (full_gram_row08_query 12) (full_residual_row08_query 12)
    complete_dot_08_12 (by decide +kernel)

theorem complete_dot_08_13 :
    (∑ k, IntegerResidualGenerated.K0.cnum 8 k * IntegerResidualGenerated.K0.cnum 13 k) = (-65128773252300) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 8 13
    fullFactorRow08 fullFactorRow13 full_factor_row08_query full_factor_row13_query).trans
    (by decide +kernel)

theorem full_entry_08_13 :
    IntegerResidualGenerated.K0.EntryIdentity 8 13 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 8 13
    (-470215009082123910) (-50432046182100) (-65128773252300)
    (full_gram_row08_query 13) (full_residual_row08_query 13)
    complete_dot_08_13 (by decide +kernel)

theorem complete_dot_08_14 :
    (∑ k, IntegerResidualGenerated.K0.cnum 8 k * IntegerResidualGenerated.K0.cnum 14 k) = (-65128775015678) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 8 14
    fullFactorRow08 fullFactorRow14 full_factor_row08_query full_factor_row14_query).trans
    (by decide +kernel)

theorem full_entry_08_14 :
    IntegerResidualGenerated.K0.EntryIdentity 8 14 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 8 14
    (-470215009082123910) (-37700857308906) (-65128775015678)
    (full_gram_row08_query 14) (full_residual_row08_query 14)
    complete_dot_08_14 (by decide +kernel)

theorem complete_dot_08_15 :
    (∑ k, IntegerResidualGenerated.K0.cnum 8 k * IntegerResidualGenerated.K0.cnum 15 k) = (-65128776969789) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 8 15
    fullFactorRow08 fullFactorRow15 full_factor_row08_query full_factor_row15_query).trans
    (by decide +kernel)

theorem full_entry_08_15 :
    IntegerResidualGenerated.K0.EntryIdentity 8 15 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 8 15
    (-470215009082123910) (-23592619472103) (-65128776969789)
    (full_gram_row08_query 15) (full_residual_row08_query 15)
    complete_dot_08_15 (by decide +kernel)

theorem complete_dot_08_16 :
    (∑ k, IntegerResidualGenerated.K0.cnum 8 k * IntegerResidualGenerated.K0.cnum 16 k) = 197798659380285 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 8 16
    fullFactorRow08 fullFactorRow16 full_factor_row08_query full_factor_row16_query).trans
    (by decide +kernel)

theorem full_entry_08_16 :
    IntegerResidualGenerated.K0.EntryIdentity 8 16 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 8 16
    1428061476628975320 56198996944695 197798659380285
    (full_gram_row08_query 16) (full_residual_row08_query 16)
    complete_dot_08_16 (by decide +kernel)

theorem complete_dot_08_17 :
    (∑ k, IntegerResidualGenerated.K0.cnum 8 k * IntegerResidualGenerated.K0.cnum 17 k) = (-88279390511489) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 8 17
    fullFactorRow08 fullFactorRow17 full_factor_row08_query full_factor_row17_query).trans
    (by decide +kernel)

theorem full_entry_08_17 :
    IntegerResidualGenerated.K0.EntryIdentity 8 17 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 8 17
    (-637357154710120020) 5361184451997 (-88279390511489)
    (full_gram_row08_query 17) (full_residual_row08_query 17)
    complete_dot_08_17 (by decide +kernel)

theorem complete_dot_08_18 :
    (∑ k, IntegerResidualGenerated.K0.cnum 8 k * IntegerResidualGenerated.K0.cnum 18 k) = (-88279394626803) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 8 18
    fullFactorRow08 fullFactorRow18 full_factor_row08_query full_factor_row18_query).trans
    (by decide +kernel)

theorem full_entry_08_18 :
    IntegerResidualGenerated.K0.EntryIdentity 8 18 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 8 18
    (-637357154710120020) 35072817355719 (-88279394626803)
    (full_gram_row08_query 18) (full_residual_row08_query 18)
    complete_dot_08_18 (by decide +kernel)

theorem complete_dot_08_19 :
    (∑ k, IntegerResidualGenerated.K0.cnum 8 k * IntegerResidualGenerated.K0.cnum 19 k) = (-88279389459314) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 8 19
    fullFactorRow08 fullFactorRow19 full_factor_row08_query full_factor_row19_query).trans
    (by decide +kernel)

theorem full_entry_08_19 :
    IntegerResidualGenerated.K0.EntryIdentity 8 19 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 8 19
    (-637357154710120020) (-2235280204278) (-88279389459314)
    (full_gram_row08_query 19) (full_residual_row08_query 19)
    complete_dot_08_19 (by decide +kernel)

theorem complete_dot_08_20 :
    (∑ k, IntegerResidualGenerated.K0.cnum 8 k * IntegerResidualGenerated.K0.cnum 20 k) = (-65128771765793) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 8 20
    fullFactorRow08 fullFactorRow20 full_factor_row08_query full_factor_row20_query).trans
    (by decide +kernel)

theorem full_entry_08_20 :
    IntegerResidualGenerated.K0.EntryIdentity 8 20 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 8 20
    (-470215009082123910) (-61164289285011) (-65128771765793)
    (full_gram_row08_query 20) (full_residual_row08_query 20)
    complete_dot_08_20 (by decide +kernel)

theorem complete_dot_08_21 :
    (∑ k, IntegerResidualGenerated.K0.cnum 8 k * IntegerResidualGenerated.K0.cnum 21 k) = (-112905097414788) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 8 21
    fullFactorRow08 fullFactorRow21 full_factor_row08_query full_factor_row21_query).trans
    (by decide +kernel)

theorem full_entry_08_21 :
    IntegerResidualGenerated.K0.EntryIdentity 8 21 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 8 21
    (-815149241816210840) (-67938554636876) (-112905097414788)
    (full_gram_row08_query 21) (full_residual_row08_query 21)
    complete_dot_08_21 (by decide +kernel)

theorem complete_dot_08_22 :
    (∑ k, IntegerResidualGenerated.K0.cnum 8 k * IntegerResidualGenerated.K0.cnum 22 k) = (-65128770614838) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 8 22
    fullFactorRow08 fullFactorRow22 full_factor_row08_query full_factor_row22_query).trans
    (by decide +kernel)

theorem full_entry_08_22 :
    IntegerResidualGenerated.K0.EntryIdentity 8 22 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 8 22
    (-470215009082123910) (-69473923118226) (-65128770614838)
    (full_gram_row08_query 22) (full_residual_row08_query 22)
    complete_dot_08_22 (by decide +kernel)

theorem complete_dot_08_23 :
    (∑ k, IntegerResidualGenerated.K0.cnum 8 k * IntegerResidualGenerated.K0.cnum 23 k) = 197798659380285 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 8 23
    fullFactorRow08 fullFactorRow23 full_factor_row08_query full_factor_row23_query).trans
    (by decide +kernel)

theorem full_entry_08_23 :
    IntegerResidualGenerated.K0.EntryIdentity 8 23 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 8 23
    1428061476628975320 56198996944695 197798659380285
    (full_gram_row08_query 23) (full_residual_row08_query 23)
    complete_dot_08_23 (by decide +kernel)

theorem complete_dot_08_24 :
    (∑ k, IntegerResidualGenerated.K0.cnum 8 k * IntegerResidualGenerated.K0.cnum 24 k) = (-88279390511489) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 8 24
    fullFactorRow08 fullFactorRow24 full_factor_row08_query full_factor_row24_query).trans
    (by decide +kernel)

theorem full_entry_08_24 :
    IntegerResidualGenerated.K0.EntryIdentity 8 24 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 8 24
    (-637357154710120020) 5361184451997 (-88279390511489)
    (full_gram_row08_query 24) (full_residual_row08_query 24)
    complete_dot_08_24 (by decide +kernel)

theorem complete_dot_08_25 :
    (∑ k, IntegerResidualGenerated.K0.cnum 8 k * IntegerResidualGenerated.K0.cnum 25 k) = (-88279394626803) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 8 25
    fullFactorRow08 fullFactorRow25 full_factor_row08_query full_factor_row25_query).trans
    (by decide +kernel)

theorem full_entry_08_25 :
    IntegerResidualGenerated.K0.EntryIdentity 8 25 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 8 25
    (-637357154710120020) 35072817355719 (-88279394626803)
    (full_gram_row08_query 25) (full_residual_row08_query 25)
    complete_dot_08_25 (by decide +kernel)

theorem complete_dot_08_26 :
    (∑ k, IntegerResidualGenerated.K0.cnum 8 k * IntegerResidualGenerated.K0.cnum 26 k) = (-88279389459314) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 8 26
    fullFactorRow08 fullFactorRow26 full_factor_row08_query full_factor_row26_query).trans
    (by decide +kernel)

theorem full_entry_08_26 :
    IntegerResidualGenerated.K0.EntryIdentity 8 26 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 8 26
    (-637357154710120020) (-2235280204278) (-88279389459314)
    (full_gram_row08_query 26) (full_residual_row08_query 26)
    complete_dot_08_26 (by decide +kernel)

theorem complete_dot_08_27 :
    (∑ k, IntegerResidualGenerated.K0.cnum 8 k * IntegerResidualGenerated.K0.cnum 27 k) = (-65128771765793) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 8 27
    fullFactorRow08 fullFactorRow27 full_factor_row08_query full_factor_row27_query).trans
    (by decide +kernel)

theorem full_entry_08_27 :
    IntegerResidualGenerated.K0.EntryIdentity 8 27 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 8 27
    (-470215009082123910) (-61164289285011) (-65128771765793)
    (full_gram_row08_query 27) (full_residual_row08_query 27)
    complete_dot_08_27 (by decide +kernel)

theorem complete_dot_08_28 :
    (∑ k, IntegerResidualGenerated.K0.cnum 8 k * IntegerResidualGenerated.K0.cnum 28 k) = (-112905097414788) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 8 28
    fullFactorRow08 fullFactorRow28 full_factor_row08_query full_factor_row28_query).trans
    (by decide +kernel)

theorem full_entry_08_28 :
    IntegerResidualGenerated.K0.EntryIdentity 8 28 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 8 28
    (-815149241816210840) (-67938554636876) (-112905097414788)
    (full_gram_row08_query 28) (full_residual_row08_query 28)
    complete_dot_08_28 (by decide +kernel)

theorem complete_dot_08_29 :
    (∑ k, IntegerResidualGenerated.K0.cnum 8 k * IntegerResidualGenerated.K0.cnum 29 k) = (-65128770614838) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 8 29
    fullFactorRow08 fullFactorRow29 full_factor_row08_query full_factor_row29_query).trans
    (by decide +kernel)

theorem full_entry_08_29 :
    IntegerResidualGenerated.K0.EntryIdentity 8 29 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 8 29
    (-470215009082123910) (-69473923118226) (-65128770614838)
    (full_gram_row08_query 29) (full_residual_row08_query 29)
    complete_dot_08_29 (by decide +kernel)

theorem complete_dot_08_30 :
    (∑ k, IntegerResidualGenerated.K0.cnum 8 k * IntegerResidualGenerated.K0.cnum 30 k) = 197798659380285 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 8 30
    fullFactorRow08 fullFactorRow30 full_factor_row08_query full_factor_row30_query).trans
    (by decide +kernel)

theorem full_entry_08_30 :
    IntegerResidualGenerated.K0.EntryIdentity 8 30 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 8 30
    1428061476628975320 56198996944695 197798659380285
    (full_gram_row08_query 30) (full_residual_row08_query 30)
    complete_dot_08_30 (by decide +kernel)

theorem complete_dot_08_31 :
    (∑ k, IntegerResidualGenerated.K0.cnum 8 k * IntegerResidualGenerated.K0.cnum 31 k) = (-88279390511489) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 8 31
    fullFactorRow08 fullFactorRow31 full_factor_row08_query full_factor_row31_query).trans
    (by decide +kernel)

theorem full_entry_08_31 :
    IntegerResidualGenerated.K0.EntryIdentity 8 31 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 8 31
    (-637357154710120020) 5361184451997 (-88279390511489)
    (full_gram_row08_query 31) (full_residual_row08_query 31)
    complete_dot_08_31 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
