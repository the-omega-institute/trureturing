/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Upper/Rows00/Row18Part00
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_entry_18_18 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Upper/Rows00/Row18Part00.full_entry_18_18
   digest: Exact full_entry_18_18 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row39
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row40
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row41
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Gram.Row18
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Residual.Row18

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_18_18 :
    (∑ k, IntegerResidualGenerated.K0.cnum 18 k * IntegerResidualGenerated.K0.cnum 18 k) = 159745026868791 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 18 18
    fullFactorRow18 fullFactorRow18 full_factor_row18_query full_factor_row18_query).trans
    (by decide +kernel)

theorem full_entry_18_18 :
    IntegerResidualGenerated.K0.EntryIdentity 18 18 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 18 18
    1160542665345899385 7219833474327580557 159745026868791
    (full_gram_row18_query 18) (full_residual_row18_query 18)
    complete_dot_18_18 (by decide +kernel)

theorem complete_dot_18_19 :
    (∑ k, IntegerResidualGenerated.K0.cnum 18 k * IntegerResidualGenerated.K0.cnum 19 k) = 90385130585116 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 18 19
    fullFactorRow18 fullFactorRow19 full_factor_row18_query full_factor_row19_query).trans
    (by decide +kernel)

theorem full_entry_18_19 :
    IntegerResidualGenerated.K0.EntryIdentity 18 19 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 18 19
    652560175251144105 49851249406332 90385130585116
    (full_gram_row18_query 19) (full_residual_row18_query 19)
    complete_dot_18_19 (by decide +kernel)

theorem complete_dot_18_20 :
    (∑ k, IntegerResidualGenerated.K0.cnum 18 k * IntegerResidualGenerated.K0.cnum 20 k) = 17551928618845 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 18 20
    fullFactorRow18 fullFactorRow20 full_factor_row18_query full_factor_row20_query).trans
    (by decide +kernel)

theorem full_entry_18_20 :
    IntegerResidualGenerated.K0.EntryIdentity 18 20 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 18 20
    126720950987036340 10646771917815 17551928618845
    (full_gram_row18_query 20) (full_residual_row18_query 20)
    complete_dot_18_20 (by decide +kernel)

theorem complete_dot_18_21 :
    (∑ k, IntegerResidualGenerated.K0.cnum 18 k * IntegerResidualGenerated.K0.cnum 21 k) = 17551933589627 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 18 21
    fullFactorRow18 fullFactorRow21 full_factor_row18_query full_factor_row21_query).trans
    (by decide +kernel)

theorem full_entry_18_21 :
    IntegerResidualGenerated.K0.EntryIdentity 18 21 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 18 21
    126720950987036340 (-25241145754671) 17551933589627
    (full_gram_row18_query 21) (full_residual_row18_query 21)
    complete_dot_18_21 (by decide +kernel)

theorem complete_dot_18_22 :
    (∑ k, IntegerResidualGenerated.K0.cnum 18 k * IntegerResidualGenerated.K0.cnum 22 k) = 17551930775202 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 18 22
    fullFactorRow18 fullFactorRow22 full_factor_row18_query full_factor_row22_query).trans
    (by decide +kernel)

theorem full_entry_18_22 :
    IntegerResidualGenerated.K0.EntryIdentity 18 22 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 18 22
    126720950987036340 (-4921636129146) 17551930775202
    (full_gram_row18_query 22) (full_residual_row18_query 22)
    complete_dot_18_22 (by decide +kernel)

theorem complete_dot_18_23 :
    (∑ k, IntegerResidualGenerated.K0.cnum 18 k * IntegerResidualGenerated.K0.cnum 23 k) = (-65128782197180) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 18 23
    fullFactorRow18 fullFactorRow23 full_factor_row18_query full_factor_row23_query).trans
    (by decide +kernel)

theorem full_entry_18_23 :
    IntegerResidualGenerated.K0.EntryIdentity 18 23 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 18 23
    (-470215009082123910) 14147956930140 (-65128782197180)
    (full_gram_row18_query 23) (full_residual_row18_query 23)
    complete_dot_18_23 (by decide +kernel)

theorem complete_dot_18_24 :
    (∑ k, IntegerResidualGenerated.K0.cnum 18 k * IntegerResidualGenerated.K0.cnum 24 k) = 30028049035451 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 18 24
    fullFactorRow18 fullFactorRow24 full_factor_row18_query full_factor_row24_query).trans
    (by decide +kernel)

theorem full_entry_18_24 :
    IntegerResidualGenerated.K0.EntryIdentity 18 24 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 18 24
    216795638824744320 (-58844080852623) 30028049035451
    (full_gram_row18_query 24) (full_residual_row18_query 24)
    complete_dot_18_24 (by decide +kernel)

theorem complete_dot_18_25 :
    (∑ k, IntegerResidualGenerated.K0.cnum 18 k * IntegerResidualGenerated.K0.cnum 25 k) = 90385139919977 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 18 25
    fullFactorRow18 fullFactorRow25 full_factor_row18_query full_factor_row25_query).trans
    (by decide +kernel)

theorem full_entry_18_25 :
    IntegerResidualGenerated.K0.EntryIdentity 18 25 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 18 25
    652560175251144105 (-17544328000221) 90385139919977
    (full_gram_row18_query 25) (full_residual_row18_query 25)
    complete_dot_18_25 (by decide +kernel)

theorem complete_dot_18_26 :
    (∑ k, IntegerResidualGenerated.K0.cnum 18 k * IntegerResidualGenerated.K0.cnum 26 k) = 30028044842913 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 18 26
    fullFactorRow18 fullFactorRow26 full_factor_row18_query full_factor_row26_query).trans
    (by decide +kernel)

theorem full_entry_18_26 :
    IntegerResidualGenerated.K0.EntryIdentity 18 26 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 18 26
    216795638824744320 (-28574908198749) 30028044842913
    (full_gram_row18_query 26) (full_residual_row18_query 26)
    complete_dot_18_26 (by decide +kernel)

theorem complete_dot_18_27 :
    (∑ k, IntegerResidualGenerated.K0.cnum 18 k * IntegerResidualGenerated.K0.cnum 27 k) = 23843236918779 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 18 27
    fullFactorRow18 fullFactorRow27 full_factor_row18_query full_factor_row27_query).trans
    (by decide +kernel)

theorem full_entry_18_27 :
    IntegerResidualGenerated.K0.EntryIdentity 18 27 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 18 27
    172142765725633560 7586829742833 23843236918779
    (full_gram_row18_query 27) (full_residual_row18_query 27)
    complete_dot_18_27 (by decide +kernel)

theorem complete_dot_18_28 :
    (∑ k, IntegerResidualGenerated.K0.cnum 18 k * IntegerResidualGenerated.K0.cnum 28 k) = 23843241889561 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 18 28
    fullFactorRow18 fullFactorRow28 full_factor_row18_query full_factor_row28_query).trans
    (by decide +kernel)

theorem full_entry_18_28 :
    IntegerResidualGenerated.K0.EntryIdentity 18 28 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 18 28
    172142765725633560 (-28301087929653) 23843241889561
    (full_gram_row18_query 28) (full_residual_row18_query 28)
    complete_dot_18_28 (by decide +kernel)

theorem complete_dot_18_29 :
    (∑ k, IntegerResidualGenerated.K0.cnum 18 k * IntegerResidualGenerated.K0.cnum 29 k) = 23843239075136 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 18 29
    fullFactorRow18 fullFactorRow29 full_factor_row18_query full_factor_row29_query).trans
    (by decide +kernel)

theorem full_entry_18_29 :
    IntegerResidualGenerated.K0.EntryIdentity 18 29 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 18 29
    172142765725633560 (-7981578304128) 23843239075136
    (full_gram_row18_query 29) (full_residual_row18_query 29)
    complete_dot_18_29 (by decide +kernel)

theorem complete_dot_18_30 :
    (∑ k, IntegerResidualGenerated.K0.cnum 18 k * IntegerResidualGenerated.K0.cnum 30 k) = (-65128782197180) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 18 30
    fullFactorRow18 fullFactorRow30 full_factor_row18_query full_factor_row30_query).trans
    (by decide +kernel)

theorem full_entry_18_30 :
    IntegerResidualGenerated.K0.EntryIdentity 18 30 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 18 30
    (-470215009082123910) 14147956930140 (-65128782197180)
    (full_gram_row18_query 30) (full_residual_row18_query 30)
    complete_dot_18_30 (by decide +kernel)

theorem complete_dot_18_31 :
    (∑ k, IntegerResidualGenerated.K0.cnum 18 k * IntegerResidualGenerated.K0.cnum 31 k) = 30028049035451 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 18 31
    fullFactorRow18 fullFactorRow31 full_factor_row18_query full_factor_row31_query).trans
    (by decide +kernel)

theorem full_entry_18_31 :
    IntegerResidualGenerated.K0.EntryIdentity 18 31 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 18 31
    216795638824744320 (-58844080852623) 30028049035451
    (full_gram_row18_query 31) (full_residual_row18_query 31)
    complete_dot_18_31 (by decide +kernel)

theorem complete_dot_18_32 :
    (∑ k, IntegerResidualGenerated.K0.cnum 18 k * IntegerResidualGenerated.K0.cnum 32 k) = 90385139919977 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 18 32
    fullFactorRow18 fullFactorRow32 full_factor_row18_query full_factor_row32_query).trans
    (by decide +kernel)

theorem full_entry_18_32 :
    IntegerResidualGenerated.K0.EntryIdentity 18 32 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 18 32
    652560175251144105 (-17544328000221) 90385139919977
    (full_gram_row18_query 32) (full_residual_row18_query 32)
    complete_dot_18_32 (by decide +kernel)

theorem complete_dot_18_33 :
    (∑ k, IntegerResidualGenerated.K0.cnum 18 k * IntegerResidualGenerated.K0.cnum 33 k) = 30028044842913 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 18 33
    fullFactorRow18 fullFactorRow33 full_factor_row18_query full_factor_row33_query).trans
    (by decide +kernel)

theorem full_entry_18_33 :
    IntegerResidualGenerated.K0.EntryIdentity 18 33 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 18 33
    216795638824744320 (-28574908198749) 30028044842913
    (full_gram_row18_query 33) (full_residual_row18_query 33)
    complete_dot_18_33 (by decide +kernel)

theorem complete_dot_18_34 :
    (∑ k, IntegerResidualGenerated.K0.cnum 18 k * IntegerResidualGenerated.K0.cnum 34 k) = 23843236918779 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 18 34
    fullFactorRow18 fullFactorRow34 full_factor_row18_query full_factor_row34_query).trans
    (by decide +kernel)

theorem full_entry_18_34 :
    IntegerResidualGenerated.K0.EntryIdentity 18 34 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 18 34
    172142765725633560 7586829742833 23843236918779
    (full_gram_row18_query 34) (full_residual_row18_query 34)
    complete_dot_18_34 (by decide +kernel)

theorem complete_dot_18_35 :
    (∑ k, IntegerResidualGenerated.K0.cnum 18 k * IntegerResidualGenerated.K0.cnum 35 k) = 23843241889561 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 18 35
    fullFactorRow18 fullFactorRow35 full_factor_row18_query full_factor_row35_query).trans
    (by decide +kernel)

theorem full_entry_18_35 :
    IntegerResidualGenerated.K0.EntryIdentity 18 35 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 18 35
    172142765725633560 (-28301087929653) 23843241889561
    (full_gram_row18_query 35) (full_residual_row18_query 35)
    complete_dot_18_35 (by decide +kernel)

theorem complete_dot_18_36 :
    (∑ k, IntegerResidualGenerated.K0.cnum 18 k * IntegerResidualGenerated.K0.cnum 36 k) = 23843239075136 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 18 36
    fullFactorRow18 fullFactorRow36 full_factor_row18_query full_factor_row36_query).trans
    (by decide +kernel)

theorem full_entry_18_36 :
    IntegerResidualGenerated.K0.EntryIdentity 18 36 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 18 36
    172142765725633560 (-7981578304128) 23843239075136
    (full_gram_row18_query 36) (full_residual_row18_query 36)
    complete_dot_18_36 (by decide +kernel)

theorem complete_dot_18_37 :
    (∑ k, IntegerResidualGenerated.K0.cnum 18 k * IntegerResidualGenerated.K0.cnum 37 k) = (-88279391500982) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 18 37
    fullFactorRow18 fullFactorRow37 full_factor_row18_query full_factor_row37_query).trans
    (by decide +kernel)

theorem full_entry_18_37 :
    IntegerResidualGenerated.K0.EntryIdentity 18 37 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 18 37
    (-637357154710120020) 12505099297086 (-88279391500982)
    (full_gram_row18_query 37) (full_residual_row18_query 37)
    complete_dot_18_37 (by decide +kernel)

theorem complete_dot_18_38 :
    (∑ k, IntegerResidualGenerated.K0.cnum 18 k * IntegerResidualGenerated.K0.cnum 38 k) = 23843240663949 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 18 38
    fullFactorRow18 fullFactorRow38 full_factor_row18_query full_factor_row38_query).trans
    (by decide +kernel)

theorem full_entry_18_38 :
    IntegerResidualGenerated.K0.EntryIdentity 18 38 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 18 38
    172142765725633560 (-19452447503577) 23843240663949
    (full_gram_row18_query 38) (full_residual_row18_query 38)
    complete_dot_18_38 (by decide +kernel)

theorem complete_dot_18_39 :
    (∑ k, IntegerResidualGenerated.K0.cnum 18 k * IntegerResidualGenerated.K0.cnum 39 k) = 17551933889702 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 18 39
    fullFactorRow18 fullFactorRow39 full_factor_row18_query full_factor_row39_query).trans
    (by decide +kernel)

theorem full_entry_18_39 :
    IntegerResidualGenerated.K0.EntryIdentity 18 39 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 18 39
    126720950987036340 (-27407619137646) 17551933889702
    (full_gram_row18_query 39) (full_residual_row18_query 39)
    complete_dot_18_39 (by decide +kernel)

theorem complete_dot_18_40 :
    (∑ k, IntegerResidualGenerated.K0.cnum 18 k * IntegerResidualGenerated.K0.cnum 40 k) = 23843241286923 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 18 40
    fullFactorRow18 fullFactorRow40 full_factor_row18_query full_factor_row40_query).trans
    (by decide +kernel)

theorem full_entry_18_40 :
    IntegerResidualGenerated.K0.EntryIdentity 18 40 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 18 40
    172142765725633560 (-23950178368479) 23843241286923
    (full_gram_row18_query 40) (full_residual_row18_query 40)
    complete_dot_18_40 (by decide +kernel)

theorem complete_dot_18_41 :
    (∑ k, IntegerResidualGenerated.K0.cnum 18 k * IntegerResidualGenerated.K0.cnum 41 k) = 57589061924855 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 18 41
    fullFactorRow18 fullFactorRow41 full_factor_row18_query full_factor_row41_query).trans
    (by decide +kernel)

theorem full_entry_18_41 :
    IntegerResidualGenerated.K0.EntryIdentity 18 41 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 18 41
    415779953383582884 (-996813273915) 57589061924855
    (full_gram_row18_query 41) (full_residual_row18_query 41)
    complete_dot_18_41 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
