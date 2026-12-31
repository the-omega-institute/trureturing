/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows00/Row08Part01
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows00/Row08Part01.PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.complete_dot_08_32
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row32
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row33
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row34
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row35
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row36
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row37
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row38
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row39
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row40
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row41
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row42
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row43
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row44
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row45
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row46
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row47
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row48
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row49
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row50
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row51
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row52
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row53
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row54
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row55
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Gram.Row08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Residual.Row08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Pilot

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_dot_08_32 :
    (∑ k, IntegerResidualGenerated.H0.cnum 8 k * IntegerResidualGenerated.H0.cnum 32 k) = (-94683505459447) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 8 32
    fullFactorRow08 fullFactorRow32 full_factor_row08_query full_factor_row32_query).trans
    (by decide +kernel)

theorem full_entry_08_32 :
    IntegerResidualGenerated.H0.EntryIdentity 8 32 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 8 32
    (-181527332438635040) (-21088277792153) (-94683505459447)
    (full_gram_row08_query 32) (full_residual_row08_query 32)
    complete_dot_08_32 (by decide +kernel)

theorem complete_dot_08_33 :
    (∑ k, IntegerResidualGenerated.H0.cnum 8 k * IntegerResidualGenerated.H0.cnum 33 k) = (-94683512323584) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 8 33
    fullFactorRow08 fullFactorRow33 full_factor_row08_query full_factor_row33_query).trans
    (by decide +kernel)

theorem full_entry_08_33 :
    IntegerResidualGenerated.H0.EntryIdentity 8 33 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 8 33
    (-181527332438635040) (-7928347471616) (-94683512323584)
    (full_gram_row08_query 33) (full_residual_row08_query 33)
    complete_dot_08_33 (by decide +kernel)

theorem complete_dot_08_34 :
    (∑ k, IntegerResidualGenerated.H0.cnum 8 k * IntegerResidualGenerated.H0.cnum 34 k) = 18031318838455 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 8 34
    fullFactorRow08 fullFactorRow34 full_factor_row08_query full_factor_row34_query).trans
    (by decide +kernel)

theorem full_entry_08_34 :
    IntegerResidualGenerated.H0.EntryIdentity 8 34 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 8 34
    34569671460686817 8952282052545 18031318838455
    (full_gram_row08_query 34) (full_residual_row08_query 34)
    complete_dot_08_34 (by decide +kernel)

theorem complete_dot_08_35 :
    (∑ k, IntegerResidualGenerated.H0.cnum 8 k * IntegerResidualGenerated.H0.cnum 35 k) = (-70623363954798) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 8 35
    fullFactorRow08 fullFactorRow35 full_factor_row08_query full_factor_row35_query).trans
    (by decide +kernel)

theorem full_entry_08_35 :
    IntegerResidualGenerated.H0.EntryIdentity 8 35 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 8 35
    (-135399175439062260) 8558440420398 (-70623363954798)
    (full_gram_row08_query 35) (full_residual_row08_query 35)
    complete_dot_08_35 (by decide +kernel)

theorem complete_dot_08_36 :
    (∑ k, IntegerResidualGenerated.H0.cnum 8 k * IntegerResidualGenerated.H0.cnum 36 k) = 18031326631026 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 8 36
    fullFactorRow08 fullFactorRow36 full_factor_row08_query full_factor_row36_query).trans
    (by decide +kernel)

theorem full_entry_08_36 :
    IntegerResidualGenerated.H0.EntryIdentity 8 36 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 8 36
    34569671460686817 (-5987642861226) 18031326631026
    (full_gram_row08_query 36) (full_residual_row08_query 36)
    complete_dot_08_36 (by decide +kernel)

theorem complete_dot_08_37 :
    (∑ k, IntegerResidualGenerated.H0.cnum 8 k * IntegerResidualGenerated.H0.cnum 37 k) = 112481449826709 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 8 37
    fullFactorRow08 fullFactorRow37 full_factor_row08_query full_factor_row37_query).trans
    (by decide +kernel)

theorem full_entry_08_37 :
    IntegerResidualGenerated.H0.EntryIdentity 8 37 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 8 37
    215649548603409804 514193482491 112481449826709
    (full_gram_row08_query 37) (full_residual_row08_query 37)
    complete_dot_08_37 (by decide +kernel)

theorem complete_dot_08_38 :
    (∑ k, IntegerResidualGenerated.H0.cnum 8 k * IntegerResidualGenerated.H0.cnum 38 k) = (-94683514088880) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 8 38
    fullFactorRow08 fullFactorRow38 full_factor_row08_query full_factor_row38_query).trans
    (by decide +kernel)

theorem full_entry_08_38 :
    IntegerResidualGenerated.H0.EntryIdentity 8 38 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 8 38
    (-181527332438635040) (-4543920215120) (-94683514088880)
    (full_gram_row08_query 38) (full_residual_row08_query 38)
    complete_dot_08_38 (by decide +kernel)

theorem complete_dot_08_39 :
    (∑ k, IntegerResidualGenerated.H0.cnum 8 k * IntegerResidualGenerated.H0.cnum 39 k) = (-94683505459447) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 8 39
    fullFactorRow08 fullFactorRow39 full_factor_row08_query full_factor_row39_query).trans
    (by decide +kernel)

theorem full_entry_08_39 :
    IntegerResidualGenerated.H0.EntryIdentity 8 39 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 8 39
    (-181527332438635040) (-21088277792153) (-94683505459447)
    (full_gram_row08_query 39) (full_residual_row08_query 39)
    complete_dot_08_39 (by decide +kernel)

theorem complete_dot_08_40 :
    (∑ k, IntegerResidualGenerated.H0.cnum 8 k * IntegerResidualGenerated.H0.cnum 40 k) = (-94683512323584) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 8 40
    fullFactorRow08 fullFactorRow40 full_factor_row08_query full_factor_row40_query).trans
    (by decide +kernel)

theorem full_entry_08_40 :
    IntegerResidualGenerated.H0.EntryIdentity 8 40 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 8 40
    (-181527332438635040) (-7928347471616) (-94683512323584)
    (full_gram_row08_query 40) (full_residual_row08_query 40)
    complete_dot_08_40 (by decide +kernel)

theorem complete_dot_08_41 :
    (∑ k, IntegerResidualGenerated.H0.cnum 8 k * IntegerResidualGenerated.H0.cnum 41 k) = 18031318838455 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 8 41
    fullFactorRow08 fullFactorRow41 full_factor_row08_query full_factor_row41_query).trans
    (by decide +kernel)

theorem full_entry_08_41 :
    IntegerResidualGenerated.H0.EntryIdentity 8 41 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 8 41
    34569671460686817 8952282052545 18031318838455
    (full_gram_row08_query 41) (full_residual_row08_query 41)
    complete_dot_08_41 (by decide +kernel)

theorem complete_dot_08_42 :
    (∑ k, IntegerResidualGenerated.H0.cnum 8 k * IntegerResidualGenerated.H0.cnum 42 k) = (-70623363954798) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 8 42
    fullFactorRow08 fullFactorRow42 full_factor_row08_query full_factor_row42_query).trans
    (by decide +kernel)

theorem full_entry_08_42 :
    IntegerResidualGenerated.H0.EntryIdentity 8 42 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 8 42
    (-135399175439062260) 8558440420398 (-70623363954798)
    (full_gram_row08_query 42) (full_residual_row08_query 42)
    complete_dot_08_42 (by decide +kernel)

theorem complete_dot_08_43 :
    (∑ k, IntegerResidualGenerated.H0.cnum 8 k * IntegerResidualGenerated.H0.cnum 43 k) = 18031326631026 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 8 43
    fullFactorRow08 fullFactorRow43 full_factor_row08_query full_factor_row43_query).trans
    (by decide +kernel)

theorem full_entry_08_43 :
    IntegerResidualGenerated.H0.EntryIdentity 8 43 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 8 43
    34569671460686817 (-5987642861226) 18031326631026
    (full_gram_row08_query 43) (full_residual_row08_query 43)
    complete_dot_08_43 (by decide +kernel)

theorem complete_dot_08_44 :
    (∑ k, IntegerResidualGenerated.H0.cnum 8 k * IntegerResidualGenerated.H0.cnum 44 k) = (-94683521604957) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 8 44
    fullFactorRow08 fullFactorRow44 full_factor_row08_query full_factor_row44_query).trans
    (by decide +kernel)

theorem full_entry_08_44 :
    IntegerResidualGenerated.H0.EntryIdentity 8 44 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 8 44
    (-181527332438635040) 9865910125357 (-94683521604957)
    (full_gram_row08_query 44) (full_residual_row08_query 44)
    complete_dot_08_44 (by decide +kernel)

theorem complete_dot_08_45 :
    (∑ k, IntegerResidualGenerated.H0.cnum 8 k * IntegerResidualGenerated.H0.cnum 45 k) = (-94683521604957) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 8 45
    fullFactorRow08 fullFactorRow45 full_factor_row08_query full_factor_row45_query).trans
    (by decide +kernel)

theorem full_entry_08_45 :
    IntegerResidualGenerated.H0.EntryIdentity 8 45 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 8 45
    (-181527332438635040) 9865910125357 (-94683521604957)
    (full_gram_row08_query 45) (full_residual_row08_query 45)
    complete_dot_08_45 (by decide +kernel)

theorem complete_dot_08_46 :
    (∑ k, IntegerResidualGenerated.H0.cnum 8 k * IntegerResidualGenerated.H0.cnum 46 k) = (-94683521604957) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 8 46
    fullFactorRow08 fullFactorRow46 full_factor_row08_query full_factor_row46_query).trans
    (by decide +kernel)

theorem full_entry_08_46 :
    IntegerResidualGenerated.H0.EntryIdentity 8 46 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 8 46
    (-181527332438635040) 9865910125357 (-94683521604957)
    (full_gram_row08_query 46) (full_residual_row08_query 46)
    complete_dot_08_46 (by decide +kernel)

theorem complete_dot_08_47 :
    (∑ k, IntegerResidualGenerated.H0.cnum 8 k * IntegerResidualGenerated.H0.cnum 47 k) = 112481449826709 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 8 47
    fullFactorRow08 fullFactorRow47 full_factor_row08_query full_factor_row47_query).trans
    (by decide +kernel)

theorem full_entry_08_47 :
    IntegerResidualGenerated.H0.EntryIdentity 8 47 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 8 47
    215649548603409804 514193482491 112481449826709
    (full_gram_row08_query 47) (full_residual_row08_query 47)
    complete_dot_08_47 (by decide +kernel)

theorem complete_dot_08_48 :
    (∑ k, IntegerResidualGenerated.H0.cnum 8 k * IntegerResidualGenerated.H0.cnum 48 k) = (-94683514088880) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 8 48
    fullFactorRow08 fullFactorRow48 full_factor_row08_query full_factor_row48_query).trans
    (by decide +kernel)

theorem full_entry_08_48 :
    IntegerResidualGenerated.H0.EntryIdentity 8 48 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 8 48
    (-181527332438635040) (-4543920215120) (-94683514088880)
    (full_gram_row08_query 48) (full_residual_row08_query 48)
    complete_dot_08_48 (by decide +kernel)

theorem complete_dot_08_49 :
    (∑ k, IntegerResidualGenerated.H0.cnum 8 k * IntegerResidualGenerated.H0.cnum 49 k) = (-94683505459447) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 8 49
    fullFactorRow08 fullFactorRow49 full_factor_row08_query full_factor_row49_query).trans
    (by decide +kernel)

theorem full_entry_08_49 :
    IntegerResidualGenerated.H0.EntryIdentity 8 49 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 8 49
    (-181527332438635040) (-21088277792153) (-94683505459447)
    (full_gram_row08_query 49) (full_residual_row08_query 49)
    complete_dot_08_49 (by decide +kernel)

theorem complete_dot_08_50 :
    (∑ k, IntegerResidualGenerated.H0.cnum 8 k * IntegerResidualGenerated.H0.cnum 50 k) = (-94683512323584) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 8 50
    fullFactorRow08 fullFactorRow50 full_factor_row08_query full_factor_row50_query).trans
    (by decide +kernel)

theorem full_entry_08_50 :
    IntegerResidualGenerated.H0.EntryIdentity 8 50 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 8 50
    (-181527332438635040) (-7928347471616) (-94683512323584)
    (full_gram_row08_query 50) (full_residual_row08_query 50)
    complete_dot_08_50 (by decide +kernel)

theorem complete_dot_08_51 :
    (∑ k, IntegerResidualGenerated.H0.cnum 8 k * IntegerResidualGenerated.H0.cnum 51 k) = 18031318838455 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 8 51
    fullFactorRow08 fullFactorRow51 full_factor_row08_query full_factor_row51_query).trans
    (by decide +kernel)

theorem full_entry_08_51 :
    IntegerResidualGenerated.H0.EntryIdentity 8 51 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 8 51
    34569671460686817 8952282052545 18031318838455
    (full_gram_row08_query 51) (full_residual_row08_query 51)
    complete_dot_08_51 (by decide +kernel)

theorem complete_dot_08_52 :
    (∑ k, IntegerResidualGenerated.H0.cnum 8 k * IntegerResidualGenerated.H0.cnum 52 k) = (-70623363954798) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 8 52
    fullFactorRow08 fullFactorRow52 full_factor_row08_query full_factor_row52_query).trans
    (by decide +kernel)

theorem full_entry_08_52 :
    IntegerResidualGenerated.H0.EntryIdentity 8 52 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 8 52
    (-135399175439062260) 8558440420398 (-70623363954798)
    (full_gram_row08_query 52) (full_residual_row08_query 52)
    complete_dot_08_52 (by decide +kernel)

theorem complete_dot_08_53 :
    (∑ k, IntegerResidualGenerated.H0.cnum 8 k * IntegerResidualGenerated.H0.cnum 53 k) = 18031326631026 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 8 53
    fullFactorRow08 fullFactorRow53 full_factor_row08_query full_factor_row53_query).trans
    (by decide +kernel)

theorem full_entry_08_53 :
    IntegerResidualGenerated.H0.EntryIdentity 8 53 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 8 53
    34569671460686817 (-5987642861226) 18031326631026
    (full_gram_row08_query 53) (full_residual_row08_query 53)
    complete_dot_08_53 (by decide +kernel)

theorem complete_dot_08_54 :
    (∑ k, IntegerResidualGenerated.H0.cnum 8 k * IntegerResidualGenerated.H0.cnum 54 k) = (-94683521604957) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 8 54
    fullFactorRow08 fullFactorRow54 full_factor_row08_query full_factor_row54_query).trans
    (by decide +kernel)

theorem full_entry_08_54 :
    IntegerResidualGenerated.H0.EntryIdentity 8 54 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 8 54
    (-181527332438635040) 9865910125357 (-94683521604957)
    (full_gram_row08_query 54) (full_residual_row08_query 54)
    complete_dot_08_54 (by decide +kernel)

theorem complete_dot_08_55 :
    (∑ k, IntegerResidualGenerated.H0.cnum 8 k * IntegerResidualGenerated.H0.cnum 55 k) = (-94683521604957) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 8 55
    fullFactorRow08 fullFactorRow55 full_factor_row08_query full_factor_row55_query).trans
    (by decide +kernel)

theorem full_entry_08_55 :
    IntegerResidualGenerated.H0.EntryIdentity 8 55 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 8 55
    (-181527332438635040) 9865910125357 (-94683521604957)
    (full_gram_row08_query 55) (full_residual_row08_query 55)
    complete_dot_08_55 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_08_32 :
    (∑ k, IntegerResidualGenerated.K0.cnum 8 k * IntegerResidualGenerated.K0.cnum 32 k) = (-88279394626803) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 8 32
    fullFactorRow08 fullFactorRow32 full_factor_row08_query full_factor_row32_query).trans
    (by decide +kernel)

theorem full_entry_08_32 :
    IntegerResidualGenerated.K0.EntryIdentity 8 32 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 8 32
    (-637357154710120020) 35072817355719 (-88279394626803)
    (full_gram_row08_query 32) (full_residual_row08_query 32)
    complete_dot_08_32 (by decide +kernel)

theorem complete_dot_08_33 :
    (∑ k, IntegerResidualGenerated.K0.cnum 8 k * IntegerResidualGenerated.K0.cnum 33 k) = (-88279389459314) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 8 33
    fullFactorRow08 fullFactorRow33 full_factor_row08_query full_factor_row33_query).trans
    (by decide +kernel)

theorem full_entry_08_33 :
    IntegerResidualGenerated.K0.EntryIdentity 8 33 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 8 33
    (-637357154710120020) (-2235280204278) (-88279389459314)
    (full_gram_row08_query 33) (full_residual_row08_query 33)
    complete_dot_08_33 (by decide +kernel)

theorem complete_dot_08_34 :
    (∑ k, IntegerResidualGenerated.K0.cnum 8 k * IntegerResidualGenerated.K0.cnum 34 k) = (-65128771765793) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 8 34
    fullFactorRow08 fullFactorRow34 full_factor_row08_query full_factor_row34_query).trans
    (by decide +kernel)

theorem full_entry_08_34 :
    IntegerResidualGenerated.K0.EntryIdentity 8 34 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 8 34
    (-470215009082123910) (-61164289285011) (-65128771765793)
    (full_gram_row08_query 34) (full_residual_row08_query 34)
    complete_dot_08_34 (by decide +kernel)

theorem complete_dot_08_35 :
    (∑ k, IntegerResidualGenerated.K0.cnum 8 k * IntegerResidualGenerated.K0.cnum 35 k) = (-112905097414788) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 8 35
    fullFactorRow08 fullFactorRow35 full_factor_row08_query full_factor_row35_query).trans
    (by decide +kernel)

theorem full_entry_08_35 :
    IntegerResidualGenerated.K0.EntryIdentity 8 35 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 8 35
    (-815149241816210840) (-67938554636876) (-112905097414788)
    (full_gram_row08_query 35) (full_residual_row08_query 35)
    complete_dot_08_35 (by decide +kernel)

theorem complete_dot_08_36 :
    (∑ k, IntegerResidualGenerated.K0.cnum 8 k * IntegerResidualGenerated.K0.cnum 36 k) = (-65128770614838) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 8 36
    fullFactorRow08 fullFactorRow36 full_factor_row08_query full_factor_row36_query).trans
    (by decide +kernel)

theorem full_entry_08_36 :
    IntegerResidualGenerated.K0.EntryIdentity 8 36 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 8 36
    (-470215009082123910) (-69473923118226) (-65128770614838)
    (full_gram_row08_query 36) (full_residual_row08_query 36)
    complete_dot_08_36 (by decide +kernel)

theorem complete_dot_08_37 :
    (∑ k, IntegerResidualGenerated.K0.cnum 8 k * IntegerResidualGenerated.K0.cnum 37 k) = 197798659380285 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 8 37
    fullFactorRow08 fullFactorRow37 full_factor_row08_query full_factor_row37_query).trans
    (by decide +kernel)

theorem full_entry_08_37 :
    IntegerResidualGenerated.K0.EntryIdentity 8 37 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 8 37
    1428061476628975320 56198996944695 197798659380285
    (full_gram_row08_query 37) (full_residual_row08_query 37)
    complete_dot_08_37 (by decide +kernel)

theorem complete_dot_08_38 :
    (∑ k, IntegerResidualGenerated.K0.cnum 8 k * IntegerResidualGenerated.K0.cnum 38 k) = (-88279390511489) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 8 38
    fullFactorRow08 fullFactorRow38 full_factor_row08_query full_factor_row38_query).trans
    (by decide +kernel)

theorem full_entry_08_38 :
    IntegerResidualGenerated.K0.EntryIdentity 8 38 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 8 38
    (-637357154710120020) 5361184451997 (-88279390511489)
    (full_gram_row08_query 38) (full_residual_row08_query 38)
    complete_dot_08_38 (by decide +kernel)

theorem complete_dot_08_39 :
    (∑ k, IntegerResidualGenerated.K0.cnum 8 k * IntegerResidualGenerated.K0.cnum 39 k) = (-88279394626803) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 8 39
    fullFactorRow08 fullFactorRow39 full_factor_row08_query full_factor_row39_query).trans
    (by decide +kernel)

theorem full_entry_08_39 :
    IntegerResidualGenerated.K0.EntryIdentity 8 39 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 8 39
    (-637357154710120020) 35072817355719 (-88279394626803)
    (full_gram_row08_query 39) (full_residual_row08_query 39)
    complete_dot_08_39 (by decide +kernel)

theorem complete_dot_08_40 :
    (∑ k, IntegerResidualGenerated.K0.cnum 8 k * IntegerResidualGenerated.K0.cnum 40 k) = (-88279389459314) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 8 40
    fullFactorRow08 fullFactorRow40 full_factor_row08_query full_factor_row40_query).trans
    (by decide +kernel)

theorem full_entry_08_40 :
    IntegerResidualGenerated.K0.EntryIdentity 8 40 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 8 40
    (-637357154710120020) (-2235280204278) (-88279389459314)
    (full_gram_row08_query 40) (full_residual_row08_query 40)
    complete_dot_08_40 (by decide +kernel)

theorem complete_dot_08_41 :
    (∑ k, IntegerResidualGenerated.K0.cnum 8 k * IntegerResidualGenerated.K0.cnum 41 k) = (-65128771765793) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 8 41
    fullFactorRow08 fullFactorRow41 full_factor_row08_query full_factor_row41_query).trans
    (by decide +kernel)

theorem full_entry_08_41 :
    IntegerResidualGenerated.K0.EntryIdentity 8 41 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 8 41
    (-470215009082123910) (-61164289285011) (-65128771765793)
    (full_gram_row08_query 41) (full_residual_row08_query 41)
    complete_dot_08_41 (by decide +kernel)

theorem complete_dot_08_42 :
    (∑ k, IntegerResidualGenerated.K0.cnum 8 k * IntegerResidualGenerated.K0.cnum 42 k) = (-112905097414788) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 8 42
    fullFactorRow08 fullFactorRow42 full_factor_row08_query full_factor_row42_query).trans
    (by decide +kernel)

theorem full_entry_08_42 :
    IntegerResidualGenerated.K0.EntryIdentity 8 42 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 8 42
    (-815149241816210840) (-67938554636876) (-112905097414788)
    (full_gram_row08_query 42) (full_residual_row08_query 42)
    complete_dot_08_42 (by decide +kernel)

theorem complete_dot_08_43 :
    (∑ k, IntegerResidualGenerated.K0.cnum 8 k * IntegerResidualGenerated.K0.cnum 43 k) = (-65128770614838) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 8 43
    fullFactorRow08 fullFactorRow43 full_factor_row08_query full_factor_row43_query).trans
    (by decide +kernel)

theorem full_entry_08_43 :
    IntegerResidualGenerated.K0.EntryIdentity 8 43 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 8 43
    (-470215009082123910) (-69473923118226) (-65128770614838)
    (full_gram_row08_query 43) (full_residual_row08_query 43)
    complete_dot_08_43 (by decide +kernel)

theorem complete_dot_08_44 :
    (∑ k, IntegerResidualGenerated.K0.cnum 8 k * IntegerResidualGenerated.K0.cnum 44 k) = (-88279388155513) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 8 44
    fullFactorRow08 fullFactorRow44 full_factor_row08_query full_factor_row44_query).trans
    (by decide +kernel)

theorem full_entry_08_44 :
    IntegerResidualGenerated.K0.EntryIdentity 8 44 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 8 44
    (-637357154710120020) (-11648427461451) (-88279388155513)
    (full_gram_row08_query 44) (full_residual_row08_query 44)
    complete_dot_08_44 (by decide +kernel)

theorem complete_dot_08_45 :
    (∑ k, IntegerResidualGenerated.K0.cnum 8 k * IntegerResidualGenerated.K0.cnum 45 k) = (-88279388155513) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 8 45
    fullFactorRow08 fullFactorRow45 full_factor_row08_query full_factor_row45_query).trans
    (by decide +kernel)

theorem full_entry_08_45 :
    IntegerResidualGenerated.K0.EntryIdentity 8 45 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 8 45
    (-637357154710120020) (-11648427461451) (-88279388155513)
    (full_gram_row08_query 45) (full_residual_row08_query 45)
    complete_dot_08_45 (by decide +kernel)

theorem complete_dot_08_46 :
    (∑ k, IntegerResidualGenerated.K0.cnum 8 k * IntegerResidualGenerated.K0.cnum 46 k) = (-88279388155513) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 8 46
    fullFactorRow08 fullFactorRow46 full_factor_row08_query full_factor_row46_query).trans
    (by decide +kernel)

theorem full_entry_08_46 :
    IntegerResidualGenerated.K0.EntryIdentity 8 46 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 8 46
    (-637357154710120020) (-11648427461451) (-88279388155513)
    (full_gram_row08_query 46) (full_residual_row08_query 46)
    complete_dot_08_46 (by decide +kernel)

theorem complete_dot_08_47 :
    (∑ k, IntegerResidualGenerated.K0.cnum 8 k * IntegerResidualGenerated.K0.cnum 47 k) = 197798659380285 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 8 47
    fullFactorRow08 fullFactorRow47 full_factor_row08_query full_factor_row47_query).trans
    (by decide +kernel)

theorem full_entry_08_47 :
    IntegerResidualGenerated.K0.EntryIdentity 8 47 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 8 47
    1428061476628975320 56198996944695 197798659380285
    (full_gram_row08_query 47) (full_residual_row08_query 47)
    complete_dot_08_47 (by decide +kernel)

theorem complete_dot_08_48 :
    (∑ k, IntegerResidualGenerated.K0.cnum 8 k * IntegerResidualGenerated.K0.cnum 48 k) = (-88279390511489) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 8 48
    fullFactorRow08 fullFactorRow48 full_factor_row08_query full_factor_row48_query).trans
    (by decide +kernel)

theorem full_entry_08_48 :
    IntegerResidualGenerated.K0.EntryIdentity 8 48 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 8 48
    (-637357154710120020) 5361184451997 (-88279390511489)
    (full_gram_row08_query 48) (full_residual_row08_query 48)
    complete_dot_08_48 (by decide +kernel)

theorem complete_dot_08_49 :
    (∑ k, IntegerResidualGenerated.K0.cnum 8 k * IntegerResidualGenerated.K0.cnum 49 k) = (-88279394626803) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 8 49
    fullFactorRow08 fullFactorRow49 full_factor_row08_query full_factor_row49_query).trans
    (by decide +kernel)

theorem full_entry_08_49 :
    IntegerResidualGenerated.K0.EntryIdentity 8 49 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 8 49
    (-637357154710120020) 35072817355719 (-88279394626803)
    (full_gram_row08_query 49) (full_residual_row08_query 49)
    complete_dot_08_49 (by decide +kernel)

theorem complete_dot_08_50 :
    (∑ k, IntegerResidualGenerated.K0.cnum 8 k * IntegerResidualGenerated.K0.cnum 50 k) = (-88279389459314) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 8 50
    fullFactorRow08 fullFactorRow50 full_factor_row08_query full_factor_row50_query).trans
    (by decide +kernel)

theorem full_entry_08_50 :
    IntegerResidualGenerated.K0.EntryIdentity 8 50 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 8 50
    (-637357154710120020) (-2235280204278) (-88279389459314)
    (full_gram_row08_query 50) (full_residual_row08_query 50)
    complete_dot_08_50 (by decide +kernel)

theorem complete_dot_08_51 :
    (∑ k, IntegerResidualGenerated.K0.cnum 8 k * IntegerResidualGenerated.K0.cnum 51 k) = (-65128771765793) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 8 51
    fullFactorRow08 fullFactorRow51 full_factor_row08_query full_factor_row51_query).trans
    (by decide +kernel)

theorem full_entry_08_51 :
    IntegerResidualGenerated.K0.EntryIdentity 8 51 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 8 51
    (-470215009082123910) (-61164289285011) (-65128771765793)
    (full_gram_row08_query 51) (full_residual_row08_query 51)
    complete_dot_08_51 (by decide +kernel)

theorem complete_dot_08_52 :
    (∑ k, IntegerResidualGenerated.K0.cnum 8 k * IntegerResidualGenerated.K0.cnum 52 k) = (-112905097414788) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 8 52
    fullFactorRow08 fullFactorRow52 full_factor_row08_query full_factor_row52_query).trans
    (by decide +kernel)

theorem full_entry_08_52 :
    IntegerResidualGenerated.K0.EntryIdentity 8 52 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 8 52
    (-815149241816210840) (-67938554636876) (-112905097414788)
    (full_gram_row08_query 52) (full_residual_row08_query 52)
    complete_dot_08_52 (by decide +kernel)

theorem complete_dot_08_53 :
    (∑ k, IntegerResidualGenerated.K0.cnum 8 k * IntegerResidualGenerated.K0.cnum 53 k) = (-65128770614838) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 8 53
    fullFactorRow08 fullFactorRow53 full_factor_row08_query full_factor_row53_query).trans
    (by decide +kernel)

theorem full_entry_08_53 :
    IntegerResidualGenerated.K0.EntryIdentity 8 53 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 8 53
    (-470215009082123910) (-69473923118226) (-65128770614838)
    (full_gram_row08_query 53) (full_residual_row08_query 53)
    complete_dot_08_53 (by decide +kernel)

theorem complete_dot_08_54 :
    (∑ k, IntegerResidualGenerated.K0.cnum 8 k * IntegerResidualGenerated.K0.cnum 54 k) = (-88279388155513) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 8 54
    fullFactorRow08 fullFactorRow54 full_factor_row08_query full_factor_row54_query).trans
    (by decide +kernel)

theorem full_entry_08_54 :
    IntegerResidualGenerated.K0.EntryIdentity 8 54 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 8 54
    (-637357154710120020) (-11648427461451) (-88279388155513)
    (full_gram_row08_query 54) (full_residual_row08_query 54)
    complete_dot_08_54 (by decide +kernel)

theorem complete_dot_08_55 :
    (∑ k, IntegerResidualGenerated.K0.cnum 8 k * IntegerResidualGenerated.K0.cnum 55 k) = (-88279388155513) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 8 55
    fullFactorRow08 fullFactorRow55 full_factor_row08_query full_factor_row55_query).trans
    (by decide +kernel)

theorem full_entry_08_55 :
    IntegerResidualGenerated.K0.EntryIdentity 8 55 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 8 55
    (-637357154710120020) (-11648427461451) (-88279388155513)
    (full_gram_row08_query 55) (full_residual_row08_query 55)
    complete_dot_08_55 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
