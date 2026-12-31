/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Upper/Rows24/Row40Part00
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_entry_40_40 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Upper/Rows24/Row40Part00.full_entry_40_40
   digest: Exact full_entry_40_40 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row40
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row41
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row42
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row43
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row44
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row45
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row46
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row47
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row48
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row49
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row50
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row51
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row52
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row53
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row54
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row55
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row56
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row57
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row58
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row59
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row60
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row61
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row62
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row63
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Gram.Row40
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Residual.Row40

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_40_40 :
    (∑ k, IntegerResidualGenerated.K0.cnum 40 k * IntegerResidualGenerated.K0.cnum 40 k) = 159745026961688 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 40 40
    fullFactorRow40 fullFactorRow40 full_factor_row40_query full_factor_row40_query).trans
    (by decide +kernel)

theorem full_entry_40_40 :
    IntegerResidualGenerated.K0.EntryIdentity 40 40 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 40 40
    1160542665345899385 7219832803632328176 159745026961688
    (full_gram_row40_query 40) (full_residual_row40_query 40)
    complete_dot_40_40 (by decide +kernel)

theorem complete_dot_40_41 :
    (∑ k, IntegerResidualGenerated.K0.cnum 40 k * IntegerResidualGenerated.K0.cnum 41 k) = 17551928578002 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 40 41
    fullFactorRow40 fullFactorRow41 full_factor_row40_query full_factor_row41_query).trans
    (by decide +kernel)

theorem full_entry_40_41 :
    IntegerResidualGenerated.K0.EntryIdentity 40 41 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 40 41
    126720950987036340 10941649106454 17551928578002
    (full_gram_row40_query 41) (full_residual_row40_query 41)
    complete_dot_40_41 (by decide +kernel)

theorem complete_dot_40_42 :
    (∑ k, IntegerResidualGenerated.K0.cnum 40 k * IntegerResidualGenerated.K0.cnum 42 k) = 17551931811930 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 40 42
    fullFactorRow40 fullFactorRow42 full_factor_row40_query full_factor_row42_query).trans
    (by decide +kernel)

theorem full_entry_40_42 :
    IntegerResidualGenerated.K0.EntryIdentity 40 42 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 40 42
    126720950987036340 (-12406576951890) 17551931811930
    (full_gram_row40_query 42) (full_residual_row40_query 42)
    complete_dot_40_42 (by decide +kernel)

theorem complete_dot_40_43 :
    (∑ k, IntegerResidualGenerated.K0.cnum 40 k * IntegerResidualGenerated.K0.cnum 43 k) = 17551930439536 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 40 43
    fullFactorRow40 fullFactorRow43 full_factor_row40_query full_factor_row43_query).trans
    (by decide +kernel)

theorem full_entry_40_43 :
    IntegerResidualGenerated.K0.EntryIdentity 40 43 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 40 43
    126720950987036340 (-2498203805328) 17551930439536
    (full_gram_row40_query 43) (full_residual_row40_query 43)
    complete_dot_40_43 (by decide +kernel)

theorem complete_dot_40_44 :
    (∑ k, IntegerResidualGenerated.K0.cnum 40 k * IntegerResidualGenerated.K0.cnum 44 k) = 17551930643288 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 40 44
    fullFactorRow40 fullFactorRow44 full_factor_row40_query full_factor_row44_query).trans
    (by decide +kernel)

theorem full_entry_40_44 :
    IntegerResidualGenerated.K0.EntryIdentity 40 44 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 40 44
    126720950987036340 (-3969246993624) 17551930643288
    (full_gram_row40_query 44) (full_residual_row40_query 44)
    complete_dot_40_44 (by decide +kernel)

theorem complete_dot_40_45 :
    (∑ k, IntegerResidualGenerated.K0.cnum 40 k * IntegerResidualGenerated.K0.cnum 45 k) = 17551925006408 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 40 45
    fullFactorRow40 fullFactorRow45 full_factor_row40_query full_factor_row45_query).trans
    (by decide +kernel)

theorem full_entry_40_45 :
    IntegerResidualGenerated.K0.EntryIdentity 40 45 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 40 45
    126720950987036340 36727747034616 17551925006408
    (full_gram_row40_query 45) (full_residual_row40_query 45)
    complete_dot_40_45 (by decide +kernel)

theorem complete_dot_40_46 :
    (∑ k, IntegerResidualGenerated.K0.cnum 40 k * IntegerResidualGenerated.K0.cnum 46 k) = 17551924725806 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 40 46
    fullFactorRow40 fullFactorRow46 full_factor_row40_query full_factor_row46_query).trans
    (by decide +kernel)

theorem full_entry_40_46 :
    IntegerResidualGenerated.K0.EntryIdentity 40 46 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 40 46
    126720950987036340 38753629777962 17551924725806
    (full_gram_row40_query 46) (full_residual_row40_query 46)
    complete_dot_40_46 (by decide +kernel)

theorem complete_dot_40_47 :
    (∑ k, IntegerResidualGenerated.K0.cnum 40 k * IntegerResidualGenerated.K0.cnum 47 k) = (-65128778066841) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 40 47
    fullFactorRow40 fullFactorRow47 full_factor_row40_query full_factor_row47_query).trans
    (by decide +kernel)

theorem full_entry_40_47 :
    IntegerResidualGenerated.K0.EntryIdentity 40 47 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 40 47
    (-470215009082123910) (-15672153062907) (-65128778066841)
    (full_gram_row40_query 47) (full_residual_row40_query 47)
    complete_dot_40_47 (by decide +kernel)

theorem complete_dot_40_48 :
    (∑ k, IntegerResidualGenerated.K0.cnum 40 k * IntegerResidualGenerated.K0.cnum 48 k) = 30028037195948 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 40 48
    fullFactorRow40 fullFactorRow48 full_factor_row40_query full_factor_row48_query).trans
    (by decide +kernel)

theorem full_entry_40_48 :
    IntegerResidualGenerated.K0.EntryIdentity 40 48 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 40 48
    216795638824744320 26634443240196 30028037195948
    (full_gram_row40_query 48) (full_residual_row40_query 48)
    complete_dot_40_48 (by decide +kernel)

theorem complete_dot_40_49 :
    (∑ k, IntegerResidualGenerated.K0.cnum 40 k * IntegerResidualGenerated.K0.cnum 49 k) = 30028036073801 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 40 49
    fullFactorRow40 fullFactorRow49 full_factor_row40_query full_factor_row49_query).trans
    (by decide +kernel)

theorem full_entry_40_49 :
    IntegerResidualGenerated.K0.EntryIdentity 40 49 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 40 49
    216795638824744320 34736089852827 30028036073801
    (full_gram_row40_query 49) (full_residual_row40_query 49)
    complete_dot_40_49 (by decide +kernel)

theorem complete_dot_40_50 :
    (∑ k, IntegerResidualGenerated.K0.cnum 40 k * IntegerResidualGenerated.K0.cnum 50 k) = 90385130069761 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 40 50
    fullFactorRow40 fullFactorRow50 full_factor_row40_query full_factor_row50_query).trans
    (by decide +kernel)

theorem full_entry_40_50 :
    IntegerResidualGenerated.K0.EntryIdentity 40 50 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 40 50
    652560175251144105 53571995520747 90385130069761
    (full_gram_row40_query 50) (full_residual_row40_query 50)
    complete_dot_40_50 (by decide +kernel)

theorem complete_dot_40_51 :
    (∑ k, IntegerResidualGenerated.K0.cnum 40 k * IntegerResidualGenerated.K0.cnum 51 k) = 23843233842818 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 40 51
    fullFactorRow40 fullFactorRow51 full_factor_row40_query full_factor_row51_query).trans
    (by decide +kernel)

theorem full_entry_40_51 :
    IntegerResidualGenerated.K0.EntryIdentity 40 51 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 40 51
    172142765725633560 29794569919686 23843233842818
    (full_gram_row40_query 51) (full_residual_row40_query 51)
    complete_dot_40_51 (by decide +kernel)

theorem complete_dot_40_52 :
    (∑ k, IntegerResidualGenerated.K0.cnum 40 k * IntegerResidualGenerated.K0.cnum 52 k) = 23843237076746 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 40 52
    fullFactorRow40 fullFactorRow52 full_factor_row40_query full_factor_row52_query).trans
    (by decide +kernel)

theorem full_entry_40_52 :
    IntegerResidualGenerated.K0.EntryIdentity 40 52 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 40 52
    172142765725633560 6446343861342 23843237076746
    (full_gram_row40_query 52) (full_residual_row40_query 52)
    complete_dot_40_52 (by decide +kernel)

theorem complete_dot_40_53 :
    (∑ k, IntegerResidualGenerated.K0.cnum 40 k * IntegerResidualGenerated.K0.cnum 53 k) = 23843235704352 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 40 53
    fullFactorRow40 fullFactorRow53 full_factor_row40_query full_factor_row53_query).trans
    (by decide +kernel)

theorem full_entry_40_53 :
    IntegerResidualGenerated.K0.EntryIdentity 40 53 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 40 53
    172142765725633560 16354717007904 23843235704352
    (full_gram_row40_query 53) (full_residual_row40_query 53)
    complete_dot_40_53 (by decide +kernel)

theorem complete_dot_40_54 :
    (∑ k, IntegerResidualGenerated.K0.cnum 40 k * IntegerResidualGenerated.K0.cnum 54 k) = 23843235908104 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 40 54
    fullFactorRow40 fullFactorRow54 full_factor_row40_query full_factor_row54_query).trans
    (by decide +kernel)

theorem full_entry_40_54 :
    IntegerResidualGenerated.K0.EntryIdentity 40 54 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 40 54
    172142765725633560 14883673819608 23843235908104
    (full_gram_row40_query 54) (full_residual_row40_query 54)
    complete_dot_40_54 (by decide +kernel)

theorem complete_dot_40_55 :
    (∑ k, IntegerResidualGenerated.K0.cnum 40 k * IntegerResidualGenerated.K0.cnum 55 k) = 23843230271224 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 40 55
    fullFactorRow40 fullFactorRow55 full_factor_row40_query full_factor_row55_query).trans
    (by decide +kernel)

theorem full_entry_40_55 :
    IntegerResidualGenerated.K0.EntryIdentity 40 55 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 40 55
    172142765725633560 55580667847848 23843230271224
    (full_gram_row40_query 55) (full_residual_row40_query 55)
    complete_dot_40_55 (by decide +kernel)

theorem complete_dot_40_56 :
    (∑ k, IntegerResidualGenerated.K0.cnum 40 k * IntegerResidualGenerated.K0.cnum 56 k) = 23843229990622 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 40 56
    fullFactorRow40 fullFactorRow56 full_factor_row40_query full_factor_row56_query).trans
    (by decide +kernel)

theorem full_entry_40_56 :
    IntegerResidualGenerated.K0.EntryIdentity 40 56 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 40 56
    172142765725633560 57606550591194 23843229990622
    (full_gram_row40_query 56) (full_residual_row40_query 56)
    complete_dot_40_56 (by decide +kernel)

theorem complete_dot_40_57 :
    (∑ k, IntegerResidualGenerated.K0.cnum 40 k * IntegerResidualGenerated.K0.cnum 57 k) = (-65128778066841) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 40 57
    fullFactorRow40 fullFactorRow57 full_factor_row40_query full_factor_row57_query).trans
    (by decide +kernel)

theorem full_entry_40_57 :
    IntegerResidualGenerated.K0.EntryIdentity 40 57 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 40 57
    (-470215009082123910) (-15672153062907) (-65128778066841)
    (full_gram_row40_query 57) (full_residual_row40_query 57)
    complete_dot_40_57 (by decide +kernel)

theorem complete_dot_40_58 :
    (∑ k, IntegerResidualGenerated.K0.cnum 40 k * IntegerResidualGenerated.K0.cnum 58 k) = 30028037195948 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 40 58
    fullFactorRow40 fullFactorRow58 full_factor_row40_query full_factor_row58_query).trans
    (by decide +kernel)

theorem full_entry_40_58 :
    IntegerResidualGenerated.K0.EntryIdentity 40 58 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 40 58
    216795638824744320 26634443240196 30028037195948
    (full_gram_row40_query 58) (full_residual_row40_query 58)
    complete_dot_40_58 (by decide +kernel)

theorem complete_dot_40_59 :
    (∑ k, IntegerResidualGenerated.K0.cnum 40 k * IntegerResidualGenerated.K0.cnum 59 k) = 30028036073801 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 40 59
    fullFactorRow40 fullFactorRow59 full_factor_row40_query full_factor_row59_query).trans
    (by decide +kernel)

theorem full_entry_40_59 :
    IntegerResidualGenerated.K0.EntryIdentity 40 59 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 40 59
    216795638824744320 34736089852827 30028036073801
    (full_gram_row40_query 59) (full_residual_row40_query 59)
    complete_dot_40_59 (by decide +kernel)

theorem complete_dot_40_60 :
    (∑ k, IntegerResidualGenerated.K0.cnum 40 k * IntegerResidualGenerated.K0.cnum 60 k) = 90385130069761 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 40 60
    fullFactorRow40 fullFactorRow60 full_factor_row40_query full_factor_row60_query).trans
    (by decide +kernel)

theorem full_entry_40_60 :
    IntegerResidualGenerated.K0.EntryIdentity 40 60 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 40 60
    652560175251144105 53571995520747 90385130069761
    (full_gram_row40_query 60) (full_residual_row40_query 60)
    complete_dot_40_60 (by decide +kernel)

theorem complete_dot_40_61 :
    (∑ k, IntegerResidualGenerated.K0.cnum 40 k * IntegerResidualGenerated.K0.cnum 61 k) = 23843233842818 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 40 61
    fullFactorRow40 fullFactorRow61 full_factor_row40_query full_factor_row61_query).trans
    (by decide +kernel)

theorem full_entry_40_61 :
    IntegerResidualGenerated.K0.EntryIdentity 40 61 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 40 61
    172142765725633560 29794569919686 23843233842818
    (full_gram_row40_query 61) (full_residual_row40_query 61)
    complete_dot_40_61 (by decide +kernel)

theorem complete_dot_40_62 :
    (∑ k, IntegerResidualGenerated.K0.cnum 40 k * IntegerResidualGenerated.K0.cnum 62 k) = 23843237076746 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 40 62
    fullFactorRow40 fullFactorRow62 full_factor_row40_query full_factor_row62_query).trans
    (by decide +kernel)

theorem full_entry_40_62 :
    IntegerResidualGenerated.K0.EntryIdentity 40 62 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 40 62
    172142765725633560 6446343861342 23843237076746
    (full_gram_row40_query 62) (full_residual_row40_query 62)
    complete_dot_40_62 (by decide +kernel)

theorem complete_dot_40_63 :
    (∑ k, IntegerResidualGenerated.K0.cnum 40 k * IntegerResidualGenerated.K0.cnum 63 k) = 23843235704352 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 40 63
    fullFactorRow40 fullFactorRow63 full_factor_row40_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_40_63 :
    IntegerResidualGenerated.K0.EntryIdentity 40 63 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 40 63
    172142765725633560 16354717007904 23843235704352
    (full_gram_row40_query 63) (full_residual_row40_query 63)
    complete_dot_40_63 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
