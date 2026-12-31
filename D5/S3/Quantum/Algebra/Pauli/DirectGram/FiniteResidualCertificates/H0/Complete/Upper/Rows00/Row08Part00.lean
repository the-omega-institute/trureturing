/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Upper/Rows00/Row08Part00
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_entry_08_08 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Upper/Rows00/Row08Part00.full_entry_08_08
   digest: Exact full_entry_08_08 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row10
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row11
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row12
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row13
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row14
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row15
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row16
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row17
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row18
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row19
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row20
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row21
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row22
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row23
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row24
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row25
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row26
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row27
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row28
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row29
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row30
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row31
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Gram.Row08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Residual.Row08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Pilot

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_dot_08_08 :
    (∑ k, IntegerResidualGenerated.H0.cnum 8 k * IntegerResidualGenerated.H0.cnum 8 k) = 384830441020566 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 8 8
    fullFactorRow08 fullFactorRow08 full_factor_row08_query full_factor_row08_query).trans
    (by decide +kernel)

theorem full_entry_08_08 :
    IntegerResidualGenerated.H0.EntryIdentity 8 8 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 8 8
    739714495112656635 1917188757586479234 384830441020566
    (full_gram_row08_query 8) (full_residual_row08_query 8)
    complete_dot_08_08 (by decide +kernel)

theorem complete_dot_08_09 :
    (∑ k, IntegerResidualGenerated.H0.cnum 8 k * IntegerResidualGenerated.H0.cnum 9 k) = (-70623352550362) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 8 9
    fullFactorRow08 fullFactorRow09 full_factor_row08_query full_factor_row09_query).trans
    (by decide +kernel)

theorem full_entry_08_09 :
    IntegerResidualGenerated.H0.EntryIdentity 8 9 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 8 9
    (-135399175439062260) (-13306155683238) (-70623352550362)
    (full_gram_row08_query 9) (full_residual_row08_query 9)
    complete_dot_08_09 (by decide +kernel)

theorem complete_dot_08_10 :
    (∑ k, IntegerResidualGenerated.H0.cnum 8 k * IntegerResidualGenerated.H0.cnum 10 k) = (-70623357730039) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 8 10
    fullFactorRow08 fullFactorRow10 full_factor_row08_query full_factor_row10_query).trans
    (by decide +kernel)

theorem full_entry_08_10 :
    IntegerResidualGenerated.H0.EntryIdentity 8 10 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 8 10
    (-135399175439062260) (-3375673759161) (-70623357730039)
    (full_gram_row08_query 10) (full_residual_row08_query 10)
    complete_dot_08_10 (by decide +kernel)

theorem complete_dot_08_11 :
    (∑ k, IntegerResidualGenerated.H0.cnum 8 k * IntegerResidualGenerated.H0.cnum 11 k) = (-70623353260296) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 8 11
    fullFactorRow08 fullFactorRow11 full_factor_row08_query full_factor_row11_query).trans
    (by decide +kernel)

theorem full_entry_08_11 :
    IntegerResidualGenerated.H0.EntryIdentity 8 11 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 8 11
    (-135399175439062260) (-11945069508504) (-70623353260296)
    (full_gram_row08_query 11) (full_residual_row08_query 11)
    complete_dot_08_11 (by decide +kernel)

theorem complete_dot_08_12 :
    (∑ k, IntegerResidualGenerated.H0.cnum 8 k * IntegerResidualGenerated.H0.cnum 12 k) = 108242456036233 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 8 12
    fullFactorRow08 fullFactorRow12 full_factor_row08_query full_factor_row12_query).trans
    (by decide +kernel)

theorem full_entry_08_12 :
    IntegerResidualGenerated.H0.EntryIdentity 8 12 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 8 12
    207522555943481460 10988359516167 108242456036233
    (full_gram_row08_query 12) (full_residual_row08_query 12)
    complete_dot_08_12 (by decide +kernel)

theorem complete_dot_08_13 :
    (∑ k, IntegerResidualGenerated.H0.cnum 8 k * IntegerResidualGenerated.H0.cnum 13 k) = 18031321243885 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 8 13
    fullFactorRow08 fullFactorRow13 full_factor_row08_query full_factor_row13_query).trans
    (by decide +kernel)

theorem full_entry_08_13 :
    IntegerResidualGenerated.H0.EntryIdentity 8 13 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 8 13
    34569671460686817 4340589251115 18031321243885
    (full_gram_row08_query 13) (full_residual_row08_query 13)
    complete_dot_08_13 (by decide +kernel)

theorem complete_dot_08_14 :
    (∑ k, IntegerResidualGenerated.H0.cnum 8 k * IntegerResidualGenerated.H0.cnum 14 k) = 18031316064208 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 8 14
    fullFactorRow08 fullFactorRow14 full_factor_row08_query full_factor_row14_query).trans
    (by decide +kernel)

theorem full_entry_08_14 :
    IntegerResidualGenerated.H0.EntryIdentity 8 14 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 8 14
    34569671460686817 14271071175192 18031316064208
    (full_gram_row08_query 14) (full_residual_row08_query 14)
    complete_dot_08_14 (by decide +kernel)

theorem complete_dot_08_15 :
    (∑ k, IntegerResidualGenerated.H0.cnum 8 k * IntegerResidualGenerated.H0.cnum 15 k) = 18031320533951 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 8 15
    fullFactorRow08 fullFactorRow15 full_factor_row08_query full_factor_row15_query).trans
    (by decide +kernel)

theorem full_entry_08_15 :
    IntegerResidualGenerated.H0.EntryIdentity 8 15 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 8 15
    34569671460686817 5701675425849 18031320533951
    (full_gram_row08_query 15) (full_residual_row08_query 15)
    complete_dot_08_15 (by decide +kernel)

theorem complete_dot_08_16 :
    (∑ k, IntegerResidualGenerated.H0.cnum 8 k * IntegerResidualGenerated.H0.cnum 16 k) = 112481449826709 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 8 16
    fullFactorRow08 fullFactorRow16 full_factor_row08_query full_factor_row16_query).trans
    (by decide +kernel)

theorem full_entry_08_16 :
    IntegerResidualGenerated.H0.EntryIdentity 8 16 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 8 16
    215649548603409804 514193482491 112481449826709
    (full_gram_row08_query 16) (full_residual_row08_query 16)
    complete_dot_08_16 (by decide +kernel)

theorem complete_dot_08_17 :
    (∑ k, IntegerResidualGenerated.H0.cnum 8 k * IntegerResidualGenerated.H0.cnum 17 k) = (-94683514088880) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 8 17
    fullFactorRow08 fullFactorRow17 full_factor_row08_query full_factor_row17_query).trans
    (by decide +kernel)

theorem full_entry_08_17 :
    IntegerResidualGenerated.H0.EntryIdentity 8 17 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 8 17
    (-181527332438635040) (-4543920215120) (-94683514088880)
    (full_gram_row08_query 17) (full_residual_row08_query 17)
    complete_dot_08_17 (by decide +kernel)

theorem complete_dot_08_18 :
    (∑ k, IntegerResidualGenerated.H0.cnum 8 k * IntegerResidualGenerated.H0.cnum 18 k) = (-94683505459447) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 8 18
    fullFactorRow08 fullFactorRow18 full_factor_row08_query full_factor_row18_query).trans
    (by decide +kernel)

theorem full_entry_08_18 :
    IntegerResidualGenerated.H0.EntryIdentity 8 18 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 8 18
    (-181527332438635040) (-21088277792153) (-94683505459447)
    (full_gram_row08_query 18) (full_residual_row08_query 18)
    complete_dot_08_18 (by decide +kernel)

theorem complete_dot_08_19 :
    (∑ k, IntegerResidualGenerated.H0.cnum 8 k * IntegerResidualGenerated.H0.cnum 19 k) = (-94683512323584) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 8 19
    fullFactorRow08 fullFactorRow19 full_factor_row08_query full_factor_row19_query).trans
    (by decide +kernel)

theorem full_entry_08_19 :
    IntegerResidualGenerated.H0.EntryIdentity 8 19 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 8 19
    (-181527332438635040) (-7928347471616) (-94683512323584)
    (full_gram_row08_query 19) (full_residual_row08_query 19)
    complete_dot_08_19 (by decide +kernel)

theorem complete_dot_08_20 :
    (∑ k, IntegerResidualGenerated.H0.cnum 8 k * IntegerResidualGenerated.H0.cnum 20 k) = 18031318838455 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 8 20
    fullFactorRow08 fullFactorRow20 full_factor_row08_query full_factor_row20_query).trans
    (by decide +kernel)

theorem full_entry_08_20 :
    IntegerResidualGenerated.H0.EntryIdentity 8 20 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 8 20
    34569671460686817 8952282052545 18031318838455
    (full_gram_row08_query 20) (full_residual_row08_query 20)
    complete_dot_08_20 (by decide +kernel)

theorem complete_dot_08_21 :
    (∑ k, IntegerResidualGenerated.H0.cnum 8 k * IntegerResidualGenerated.H0.cnum 21 k) = (-70623363954798) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 8 21
    fullFactorRow08 fullFactorRow21 full_factor_row08_query full_factor_row21_query).trans
    (by decide +kernel)

theorem full_entry_08_21 :
    IntegerResidualGenerated.H0.EntryIdentity 8 21 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 8 21
    (-135399175439062260) 8558440420398 (-70623363954798)
    (full_gram_row08_query 21) (full_residual_row08_query 21)
    complete_dot_08_21 (by decide +kernel)

theorem complete_dot_08_22 :
    (∑ k, IntegerResidualGenerated.H0.cnum 8 k * IntegerResidualGenerated.H0.cnum 22 k) = 18031326631026 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 8 22
    fullFactorRow08 fullFactorRow22 full_factor_row08_query full_factor_row22_query).trans
    (by decide +kernel)

theorem full_entry_08_22 :
    IntegerResidualGenerated.H0.EntryIdentity 8 22 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 8 22
    34569671460686817 (-5987642861226) 18031326631026
    (full_gram_row08_query 22) (full_residual_row08_query 22)
    complete_dot_08_22 (by decide +kernel)

theorem complete_dot_08_23 :
    (∑ k, IntegerResidualGenerated.H0.cnum 8 k * IntegerResidualGenerated.H0.cnum 23 k) = 112481449826709 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 8 23
    fullFactorRow08 fullFactorRow23 full_factor_row08_query full_factor_row23_query).trans
    (by decide +kernel)

theorem full_entry_08_23 :
    IntegerResidualGenerated.H0.EntryIdentity 8 23 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 8 23
    215649548603409804 514193482491 112481449826709
    (full_gram_row08_query 23) (full_residual_row08_query 23)
    complete_dot_08_23 (by decide +kernel)

theorem complete_dot_08_24 :
    (∑ k, IntegerResidualGenerated.H0.cnum 8 k * IntegerResidualGenerated.H0.cnum 24 k) = (-94683514088880) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 8 24
    fullFactorRow08 fullFactorRow24 full_factor_row08_query full_factor_row24_query).trans
    (by decide +kernel)

theorem full_entry_08_24 :
    IntegerResidualGenerated.H0.EntryIdentity 8 24 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 8 24
    (-181527332438635040) (-4543920215120) (-94683514088880)
    (full_gram_row08_query 24) (full_residual_row08_query 24)
    complete_dot_08_24 (by decide +kernel)

theorem complete_dot_08_25 :
    (∑ k, IntegerResidualGenerated.H0.cnum 8 k * IntegerResidualGenerated.H0.cnum 25 k) = (-94683505459447) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 8 25
    fullFactorRow08 fullFactorRow25 full_factor_row08_query full_factor_row25_query).trans
    (by decide +kernel)

theorem full_entry_08_25 :
    IntegerResidualGenerated.H0.EntryIdentity 8 25 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 8 25
    (-181527332438635040) (-21088277792153) (-94683505459447)
    (full_gram_row08_query 25) (full_residual_row08_query 25)
    complete_dot_08_25 (by decide +kernel)

theorem complete_dot_08_26 :
    (∑ k, IntegerResidualGenerated.H0.cnum 8 k * IntegerResidualGenerated.H0.cnum 26 k) = (-94683512323584) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 8 26
    fullFactorRow08 fullFactorRow26 full_factor_row08_query full_factor_row26_query).trans
    (by decide +kernel)

theorem full_entry_08_26 :
    IntegerResidualGenerated.H0.EntryIdentity 8 26 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 8 26
    (-181527332438635040) (-7928347471616) (-94683512323584)
    (full_gram_row08_query 26) (full_residual_row08_query 26)
    complete_dot_08_26 (by decide +kernel)

theorem complete_dot_08_27 :
    (∑ k, IntegerResidualGenerated.H0.cnum 8 k * IntegerResidualGenerated.H0.cnum 27 k) = 18031318838455 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 8 27
    fullFactorRow08 fullFactorRow27 full_factor_row08_query full_factor_row27_query).trans
    (by decide +kernel)

theorem full_entry_08_27 :
    IntegerResidualGenerated.H0.EntryIdentity 8 27 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 8 27
    34569671460686817 8952282052545 18031318838455
    (full_gram_row08_query 27) (full_residual_row08_query 27)
    complete_dot_08_27 (by decide +kernel)

theorem complete_dot_08_28 :
    (∑ k, IntegerResidualGenerated.H0.cnum 8 k * IntegerResidualGenerated.H0.cnum 28 k) = (-70623363954798) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 8 28
    fullFactorRow08 fullFactorRow28 full_factor_row08_query full_factor_row28_query).trans
    (by decide +kernel)

theorem full_entry_08_28 :
    IntegerResidualGenerated.H0.EntryIdentity 8 28 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 8 28
    (-135399175439062260) 8558440420398 (-70623363954798)
    (full_gram_row08_query 28) (full_residual_row08_query 28)
    complete_dot_08_28 (by decide +kernel)

theorem complete_dot_08_29 :
    (∑ k, IntegerResidualGenerated.H0.cnum 8 k * IntegerResidualGenerated.H0.cnum 29 k) = 18031326631026 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 8 29
    fullFactorRow08 fullFactorRow29 full_factor_row08_query full_factor_row29_query).trans
    (by decide +kernel)

theorem full_entry_08_29 :
    IntegerResidualGenerated.H0.EntryIdentity 8 29 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 8 29
    34569671460686817 (-5987642861226) 18031326631026
    (full_gram_row08_query 29) (full_residual_row08_query 29)
    complete_dot_08_29 (by decide +kernel)

theorem complete_dot_08_30 :
    (∑ k, IntegerResidualGenerated.H0.cnum 8 k * IntegerResidualGenerated.H0.cnum 30 k) = 112481449826709 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 8 30
    fullFactorRow08 fullFactorRow30 full_factor_row08_query full_factor_row30_query).trans
    (by decide +kernel)

theorem full_entry_08_30 :
    IntegerResidualGenerated.H0.EntryIdentity 8 30 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 8 30
    215649548603409804 514193482491 112481449826709
    (full_gram_row08_query 30) (full_residual_row08_query 30)
    complete_dot_08_30 (by decide +kernel)

theorem complete_dot_08_31 :
    (∑ k, IntegerResidualGenerated.H0.cnum 8 k * IntegerResidualGenerated.H0.cnum 31 k) = (-94683514088880) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 8 31
    fullFactorRow08 fullFactorRow31 full_factor_row08_query full_factor_row31_query).trans
    (by decide +kernel)

theorem full_entry_08_31 :
    IntegerResidualGenerated.H0.EntryIdentity 8 31 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 8 31
    (-181527332438635040) (-4543920215120) (-94683514088880)
    (full_gram_row08_query 31) (full_residual_row08_query 31)
    complete_dot_08_31 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
