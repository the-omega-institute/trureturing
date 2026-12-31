/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Upper/Rows24/Row24Part00
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_entry_24_24 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Upper/Rows24/Row24Part00.full_entry_24_24
   digest: Exact full_entry_24_24 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row42
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row43
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row44
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row45
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row46
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row47
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Gram.Row24
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Residual.Row24

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_24_24 :
    (∑ k, IntegerResidualGenerated.K0.cnum 24 k * IntegerResidualGenerated.K0.cnum 24 k) = 159745038041523 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 24 24
    fullFactorRow24 fullFactorRow24 full_factor_row24_query full_factor_row24_query).trans
    (by decide +kernel)

theorem full_entry_24_24 :
    IntegerResidualGenerated.K0.EntryIdentity 24 24 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 24 24
    1160542665345899385 7219752809738750721 159745038041523
    (full_gram_row24_query 24) (full_residual_row24_query 24)
    complete_dot_24_24 (by decide +kernel)

theorem complete_dot_24_25 :
    (∑ k, IntegerResidualGenerated.K0.cnum 24 k * IntegerResidualGenerated.K0.cnum 25 k) = 90385139396508 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 24 25
    fullFactorRow24 fullFactorRow25 full_factor_row24_query full_factor_row25_query).trans
    (by decide +kernel)

theorem full_entry_24_25 :
    IntegerResidualGenerated.K0.EntryIdentity 24 25 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 24 25
    652560175251144105 (-13765000647684) 90385139396508
    (full_gram_row24_query 25) (full_residual_row24_query 25)
    complete_dot_24_25 (by decide +kernel)

theorem complete_dot_24_26 :
    (∑ k, IntegerResidualGenerated.K0.cnum 24 k * IntegerResidualGenerated.K0.cnum 26 k) = 90385137579244 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 24 26
    fullFactorRow24 fullFactorRow26 full_factor_row24_query full_factor_row26_query).trans
    (by decide +kernel)

theorem full_entry_24_26 :
    IntegerResidualGenerated.K0.EntryIdentity 24 26 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 24 26
    652560175251144105 (-644767086612) 90385137579244
    (full_gram_row24_query 26) (full_residual_row24_query 26)
    complete_dot_24_26 (by decide +kernel)

theorem complete_dot_24_27 :
    (∑ k, IntegerResidualGenerated.K0.cnum 24 k * IntegerResidualGenerated.K0.cnum 27 k) = 17551925673947 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 24 27
    fullFactorRow24 fullFactorRow27 full_factor_row24_query full_factor_row27_query).trans
    (by decide +kernel)

theorem full_entry_24_27 :
    IntegerResidualGenerated.K0.EntryIdentity 24 27 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 24 27
    126720950987036340 31908266985969 17551925673947
    (full_gram_row24_query 27) (full_residual_row24_query 27)
    complete_dot_24_27 (by decide +kernel)

theorem complete_dot_24_28 :
    (∑ k, IntegerResidualGenerated.K0.cnum 24 k * IntegerResidualGenerated.K0.cnum 28 k) = 17551927396707 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 24 28
    fullFactorRow24 fullFactorRow28 full_factor_row24_query full_factor_row28_query).trans
    (by decide +kernel)

theorem full_entry_24_28 :
    IntegerResidualGenerated.K0.EntryIdentity 24 28 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 24 28
    126720950987036340 19470330852489 17551927396707
    (full_gram_row24_query 28) (full_residual_row24_query 28)
    complete_dot_24_28 (by decide +kernel)

theorem complete_dot_24_29 :
    (∑ k, IntegerResidualGenerated.K0.cnum 24 k * IntegerResidualGenerated.K0.cnum 29 k) = 17551923706093 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 24 29
    fullFactorRow24 fullFactorRow29 full_factor_row24_query full_factor_row29_query).trans
    (by decide +kernel)

theorem full_entry_24_29 :
    IntegerResidualGenerated.K0.EntryIdentity 24 29 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 24 29
    126720950987036340 46115726163111 17551923706093
    (full_gram_row24_query 29) (full_residual_row24_query 29)
    complete_dot_24_29 (by decide +kernel)

theorem complete_dot_24_30 :
    (∑ k, IntegerResidualGenerated.K0.cnum 24 k * IntegerResidualGenerated.K0.cnum 30 k) = (-65128770100455) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 24 30
    fullFactorRow24 fullFactorRow30 full_factor_row24_query full_factor_row30_query).trans
    (by decide +kernel)

theorem full_entry_24_30 :
    IntegerResidualGenerated.K0.EntryIdentity 24 30 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 24 30
    (-470215009082123910) (-73187651613285) (-65128770100455)
    (full_gram_row24_query 30) (full_residual_row24_query 30)
    complete_dot_24_30 (by decide +kernel)

theorem complete_dot_24_31 :
    (∑ k, IntegerResidualGenerated.K0.cnum 24 k * IntegerResidualGenerated.K0.cnum 31 k) = 90385130677888 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 24 31
    fullFactorRow24 fullFactorRow31 full_factor_row24_query full_factor_row31_query).trans
    (by decide +kernel)

theorem full_entry_24_31 :
    IntegerResidualGenerated.K0.EntryIdentity 24 31 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 24 31
    652560175251144105 49181456625576 90385130677888
    (full_gram_row24_query 31) (full_residual_row24_query 31)
    complete_dot_24_31 (by decide +kernel)

theorem complete_dot_24_32 :
    (∑ k, IntegerResidualGenerated.K0.cnum 24 k * IntegerResidualGenerated.K0.cnum 32 k) = 30028042410049 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 24 32
    fullFactorRow24 fullFactorRow32 full_factor_row24_query full_factor_row32_query).trans
    (by decide +kernel)

theorem full_entry_24_32 :
    IntegerResidualGenerated.K0.EntryIdentity 24 32 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 24 32
    216795638824744320 (-11010182378877) 30028042410049
    (full_gram_row24_query 32) (full_residual_row24_query 32)
    complete_dot_24_32 (by decide +kernel)

theorem complete_dot_24_33 :
    (∑ k, IntegerResidualGenerated.K0.cnum 24 k * IntegerResidualGenerated.K0.cnum 33 k) = 30028040592785 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 24 33
    fullFactorRow24 fullFactorRow33 full_factor_row24_query full_factor_row33_query).trans
    (by decide +kernel)

theorem full_entry_24_33 :
    IntegerResidualGenerated.K0.EntryIdentity 24 33 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 24 33
    216795638824744320 2110051182195 30028040592785
    (full_gram_row24_query 33) (full_residual_row24_query 33)
    complete_dot_24_33 (by decide +kernel)

theorem complete_dot_24_34 :
    (∑ k, IntegerResidualGenerated.K0.cnum 24 k * IntegerResidualGenerated.K0.cnum 34 k) = 23843229241608 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 24 34
    fullFactorRow24 fullFactorRow34 full_factor_row24_query full_factor_row34_query).trans
    (by decide +kernel)

theorem full_entry_24_34 :
    IntegerResidualGenerated.K0.EntryIdentity 24 34 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 24 34
    172142765725633560 63014261645016 23843229241608
    (full_gram_row24_query 34) (full_residual_row24_query 34)
    complete_dot_24_34 (by decide +kernel)

theorem complete_dot_24_35 :
    (∑ k, IntegerResidualGenerated.K0.cnum 24 k * IntegerResidualGenerated.K0.cnum 35 k) = 23843230964368 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 24 35
    fullFactorRow24 fullFactorRow35 full_factor_row24_query full_factor_row35_query).trans
    (by decide +kernel)

theorem full_entry_24_35 :
    IntegerResidualGenerated.K0.EntryIdentity 24 35 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 24 35
    172142765725633560 50576325511536 23843230964368
    (full_gram_row24_query 35) (full_residual_row24_query 35)
    complete_dot_24_35 (by decide +kernel)

theorem complete_dot_24_36 :
    (∑ k, IntegerResidualGenerated.K0.cnum 24 k * IntegerResidualGenerated.K0.cnum 36 k) = 23843227273754 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 24 36
    fullFactorRow24 fullFactorRow36 full_factor_row24_query full_factor_row36_query).trans
    (by decide +kernel)

theorem full_entry_24_36 :
    IntegerResidualGenerated.K0.EntryIdentity 24 36 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 24 36
    172142765725633560 77221720822158 23843227273754
    (full_gram_row24_query 36) (full_residual_row24_query 36)
    complete_dot_24_36 (by decide +kernel)

theorem complete_dot_24_37 :
    (∑ k, IntegerResidualGenerated.K0.cnum 24 k * IntegerResidualGenerated.K0.cnum 37 k) = (-88279391708498) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 24 37
    fullFactorRow24 fullFactorRow37 full_factor_row24_query full_factor_row37_query).trans
    (by decide +kernel)

theorem full_entry_24_37 :
    IntegerResidualGenerated.K0.EntryIdentity 24 37 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 24 37
    (-637357154710120020) 14003317710954 (-88279391708498)
    (full_gram_row24_query 37) (full_residual_row24_query 37)
    complete_dot_24_37 (by decide +kernel)

theorem complete_dot_24_38 :
    (∑ k, IntegerResidualGenerated.K0.cnum 24 k * IntegerResidualGenerated.K0.cnum 38 k) = 17551928433116 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 24 38
    fullFactorRow24 fullFactorRow38 full_factor_row24_query full_factor_row38_query).trans
    (by decide +kernel)

theorem full_entry_24_38 :
    IntegerResidualGenerated.K0.EntryIdentity 24 38 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 24 38
    126720950987036340 11987693137332 17551928433116
    (full_gram_row24_query 38) (full_residual_row24_query 38)
    complete_dot_24_38 (by decide +kernel)

theorem complete_dot_24_39 :
    (∑ k, IntegerResidualGenerated.K0.cnum 24 k * IntegerResidualGenerated.K0.cnum 39 k) = 23843244487442 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 24 39
    fullFactorRow24 fullFactorRow39 full_factor_row24_query full_factor_row39_query).trans
    (by decide +kernel)

theorem full_entry_24_39 :
    IntegerResidualGenerated.K0.EntryIdentity 24 39 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 24 39
    172142765725633560 (-47057199030666) 23843244487442
    (full_gram_row24_query 39) (full_residual_row24_query 39)
    complete_dot_24_39 (by decide +kernel)

theorem complete_dot_24_40 :
    (∑ k, IntegerResidualGenerated.K0.cnum 24 k * IntegerResidualGenerated.K0.cnum 40 k) = 23843246014566 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 24 40
    fullFactorRow24 fullFactorRow40 full_factor_row24_query full_factor_row40_query).trans
    (by decide +kernel)

theorem full_entry_24_40 :
    IntegerResidualGenerated.K0.EntryIdentity 24 40 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 24 40
    172142765725633560 (-58082687653518) 23843246014566
    (full_gram_row24_query 40) (full_residual_row24_query 40)
    complete_dot_24_40 (by decide +kernel)

theorem complete_dot_24_41 :
    (∑ k, IntegerResidualGenerated.K0.cnum 24 k * IntegerResidualGenerated.K0.cnum 41 k) = 57589060549171 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 24 41
    fullFactorRow24 fullFactorRow41 full_factor_row24_query full_factor_row41_query).trans
    (by decide +kernel)

theorem full_entry_24_41 :
    IntegerResidualGenerated.K0.EntryIdentity 24 41 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 24 41
    415779953383582884 8935312925817 57589060549171
    (full_gram_row24_query 41) (full_residual_row24_query 41)
    complete_dot_24_41 (by decide +kernel)

theorem complete_dot_24_42 :
    (∑ k, IntegerResidualGenerated.K0.cnum 24 k * IntegerResidualGenerated.K0.cnum 42 k) = 57589062805070 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 24 42
    fullFactorRow24 fullFactorRow42 full_factor_row24_query full_factor_row42_query).trans
    (by decide +kernel)

theorem full_entry_24_42 :
    IntegerResidualGenerated.K0.EntryIdentity 24 42 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 24 42
    415779953383582884 (-7351765765110) 57589062805070
    (full_gram_row24_query 42) (full_residual_row24_query 42)
    complete_dot_24_42 (by decide +kernel)

theorem complete_dot_24_43 :
    (∑ k, IntegerResidualGenerated.K0.cnum 24 k * IntegerResidualGenerated.K0.cnum 43 k) = 57589064454522 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 24 43
    fullFactorRow24 fullFactorRow43 full_factor_row24_query full_factor_row43_query).trans
    (by decide +kernel)

theorem full_entry_24_43 :
    IntegerResidualGenerated.K0.EntryIdentity 24 43 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 24 43
    415779953383582884 (-19260434779506) 57589064454522
    (full_gram_row24_query 43) (full_residual_row24_query 43)
    complete_dot_24_43 (by decide +kernel)

theorem complete_dot_24_44 :
    (∑ k, IntegerResidualGenerated.K0.cnum 24 k * IntegerResidualGenerated.K0.cnum 44 k) = 23843236274197 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 24 44
    fullFactorRow24 fullFactorRow44 full_factor_row24_query full_factor_row44_query).trans
    (by decide +kernel)

theorem full_entry_24_44 :
    IntegerResidualGenerated.K0.EntryIdentity 24 44 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 24 44
    172142765725633560 12240565462719 23843236274197
    (full_gram_row24_query 44) (full_residual_row24_query 44)
    complete_dot_24_44 (by decide +kernel)

theorem complete_dot_24_45 :
    (∑ k, IntegerResidualGenerated.K0.cnum 24 k * IntegerResidualGenerated.K0.cnum 45 k) = 17551931219771 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 24 45
    fullFactorRow24 fullFactorRow45 full_factor_row24_query full_factor_row45_query).trans
    (by decide +kernel)

theorem full_entry_24_45 :
    IntegerResidualGenerated.K0.EntryIdentity 24 45 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 24 45
    126720950987036340 (-8131323391983) 17551931219771
    (full_gram_row24_query 45) (full_residual_row24_query 45)
    complete_dot_24_45 (by decide +kernel)

theorem complete_dot_24_46 :
    (∑ k, IntegerResidualGenerated.K0.cnum 24 k * IntegerResidualGenerated.K0.cnum 46 k) = 23843234787432 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 24 46
    fullFactorRow24 fullFactorRow46 full_factor_row24_query full_factor_row46_query).trans
    (by decide +kernel)

theorem full_entry_24_46 :
    IntegerResidualGenerated.K0.EntryIdentity 24 46 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 24 46
    172142765725633560 22974671267064 23843234787432
    (full_gram_row24_query 46) (full_residual_row24_query 46)
    complete_dot_24_46 (by decide +kernel)

theorem complete_dot_24_47 :
    (∑ k, IntegerResidualGenerated.K0.cnum 24 k * IntegerResidualGenerated.K0.cnum 47 k) = (-88279391708498) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 24 47
    fullFactorRow24 fullFactorRow47 full_factor_row24_query full_factor_row47_query).trans
    (by decide +kernel)

theorem full_entry_24_47 :
    IntegerResidualGenerated.K0.EntryIdentity 24 47 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 24 47
    (-637357154710120020) 14003317710954 (-88279391708498)
    (full_gram_row24_query 47) (full_residual_row24_query 47)
    complete_dot_24_47 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
