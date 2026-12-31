/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows24/Row37Part00
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows24/Row37Part00.PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.complete_dot_37_37
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row56
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row57
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row58
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row59
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row60
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Gram.Row37
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Residual.Row37
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Pilot

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_dot_37_37 :
    (∑ k, IntegerResidualGenerated.H0.cnum 37 k * IntegerResidualGenerated.H0.cnum 37 k) = 384830456358135 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 37 37
    fullFactorRow37 fullFactorRow37 full_factor_row37_query full_factor_row37_query).trans
    (by decide +kernel)

theorem full_entry_37_37 :
    IntegerResidualGenerated.H0.EntryIdentity 37 37 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 37 37
    739714495112656635 1917159352383854865 384830456358135
    (full_gram_row37_query 37) (full_residual_row37_query 37)
    complete_dot_37_37 (by decide +kernel)

theorem complete_dot_37_38 :
    (∑ k, IntegerResidualGenerated.H0.cnum 37 k * IntegerResidualGenerated.H0.cnum 38 k) = (-70623364203666) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 37 38
    fullFactorRow37 fullFactorRow38 full_factor_row37_query full_factor_row38_query).trans
    (by decide +kernel)

theorem full_entry_37_38 :
    IntegerResidualGenerated.H0.EntryIdentity 37 38 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 37 38
    (-135399175439062260) 9035570398866 (-70623364203666)
    (full_gram_row37_query 38) (full_residual_row37_query 38)
    complete_dot_37_38 (by decide +kernel)

theorem complete_dot_37_39 :
    (∑ k, IntegerResidualGenerated.H0.cnum 37 k * IntegerResidualGenerated.H0.cnum 39 k) = (-70623364708900) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 37 39
    fullFactorRow37 fullFactorRow39 full_factor_row37_query full_factor_row39_query).trans
    (by decide +kernel)

theorem full_entry_37_39 :
    IntegerResidualGenerated.H0.EntryIdentity 37 39 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 37 39
    (-135399175439062260) 10004205528900 (-70623364708900)
    (full_gram_row37_query 39) (full_residual_row37_query 39)
    complete_dot_37_39 (by decide +kernel)

theorem complete_dot_37_40 :
    (∑ k, IntegerResidualGenerated.H0.cnum 37 k * IntegerResidualGenerated.H0.cnum 40 k) = (-70623363883639) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 37 40
    fullFactorRow37 fullFactorRow40 full_factor_row37_query full_factor_row40_query).trans
    (by decide +kernel)

theorem full_entry_37_40 :
    IntegerResidualGenerated.H0.EntryIdentity 37 40 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 37 40
    (-135399175439062260) 8422014314439 (-70623363883639)
    (full_gram_row37_query 40) (full_residual_row37_query 40)
    complete_dot_37_40 (by decide +kernel)

theorem complete_dot_37_41 :
    (∑ k, IntegerResidualGenerated.H0.cnum 37 k * IntegerResidualGenerated.H0.cnum 41 k) = (-70623365055399) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 37 41
    fullFactorRow37 fullFactorRow41 full_factor_row37_query full_factor_row41_query).trans
    (by decide +kernel)

theorem full_entry_37_41 :
    IntegerResidualGenerated.H0.EntryIdentity 37 41 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 37 41
    (-135399175439062260) 10668513758199 (-70623365055399)
    (full_gram_row37_query 41) (full_residual_row37_query 41)
    complete_dot_37_41 (by decide +kernel)

theorem complete_dot_37_42 :
    (∑ k, IntegerResidualGenerated.H0.cnum 37 k * IntegerResidualGenerated.H0.cnum 42 k) = (-70623357345500) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 37 42
    fullFactorRow37 fullFactorRow42 full_factor_row37_query full_factor_row42_query).trans
    (by decide +kernel)

theorem full_entry_37_42 :
    IntegerResidualGenerated.H0.EntryIdentity 37 42 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 37 42
    (-135399175439062260) (-4112912314500) (-70623357345500)
    (full_gram_row37_query 42) (full_residual_row37_query 42)
    complete_dot_37_42 (by decide +kernel)

theorem complete_dot_37_43 :
    (∑ k, IntegerResidualGenerated.H0.cnum 37 k * IntegerResidualGenerated.H0.cnum 43 k) = (-70623362747055) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 37 43
    fullFactorRow37 fullFactorRow43 full_factor_row37_query full_factor_row43_query).trans
    (by decide +kernel)

theorem full_entry_37_43 :
    IntegerResidualGenerated.H0.EntryIdentity 37 43 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 37 43
    (-135399175439062260) 6242954333055 (-70623362747055)
    (full_gram_row37_query 43) (full_residual_row37_query 43)
    complete_dot_37_43 (by decide +kernel)

theorem complete_dot_37_44 :
    (∑ k, IntegerResidualGenerated.H0.cnum 37 k * IntegerResidualGenerated.H0.cnum 44 k) = (-70623362933316) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 37 44
    fullFactorRow37 fullFactorRow44 full_factor_row37_query full_factor_row44_query).trans
    (by decide +kernel)

theorem full_entry_37_44 :
    IntegerResidualGenerated.H0.EntryIdentity 37 44 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 37 44
    (-135399175439062260) 6600054108516 (-70623362933316)
    (full_gram_row37_query 44) (full_residual_row37_query 44)
    complete_dot_37_44 (by decide +kernel)

theorem complete_dot_37_45 :
    (∑ k, IntegerResidualGenerated.H0.cnum 37 k * IntegerResidualGenerated.H0.cnum 45 k) = (-70623367281737) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 37 45
    fullFactorRow37 fullFactorRow45 full_factor_row37_query full_factor_row45_query).trans
    (by decide +kernel)

theorem full_entry_37_45 :
    IntegerResidualGenerated.H0.EntryIdentity 37 45 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 37 45
    (-135399175439062260) 14936851198137 (-70623367281737)
    (full_gram_row37_query 45) (full_residual_row37_query 45)
    complete_dot_37_45 (by decide +kernel)

theorem complete_dot_37_46 :
    (∑ k, IntegerResidualGenerated.H0.cnum 37 k * IntegerResidualGenerated.H0.cnum 46 k) = (-70623361167034) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 37 46
    fullFactorRow37 fullFactorRow46 full_factor_row37_query full_factor_row46_query).trans
    (by decide +kernel)

theorem full_entry_37_46 :
    IntegerResidualGenerated.H0.EntryIdentity 37 46 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 37 46
    (-135399175439062260) 3213736491834 (-70623361167034)
    (full_gram_row37_query 46) (full_residual_row37_query 46)
    complete_dot_37_46 (by decide +kernel)

theorem complete_dot_37_47 :
    (∑ k, IntegerResidualGenerated.H0.cnum 37 k * IntegerResidualGenerated.H0.cnum 47 k) = 108242466942983 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 37 47
    fullFactorRow37 fullFactorRow47 full_factor_row37_query full_factor_row47_query).trans
    (by decide +kernel)

theorem full_entry_37_47 :
    IntegerResidualGenerated.H0.EntryIdentity 37 47 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 37 47
    207522555943481460 (-9922072490583) 108242466942983
    (full_gram_row37_query 47) (full_residual_row37_query 47)
    complete_dot_37_47 (by decide +kernel)

theorem complete_dot_37_48 :
    (∑ k, IntegerResidualGenerated.H0.cnum 37 k * IntegerResidualGenerated.H0.cnum 48 k) = 18031321816613 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 37 48
    fullFactorRow37 fullFactorRow48 full_factor_row37_query full_factor_row48_query).trans
    (by decide +kernel)

theorem full_entry_37_48 :
    IntegerResidualGenerated.H0.EntryIdentity 37 48 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 37 48
    34569671460686817 3242554556787 18031321816613
    (full_gram_row37_query 48) (full_residual_row37_query 48)
    complete_dot_37_48 (by decide +kernel)

theorem complete_dot_37_49 :
    (∑ k, IntegerResidualGenerated.H0.cnum 37 k * IntegerResidualGenerated.H0.cnum 49 k) = 18031321311379 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 37 49
    fullFactorRow37 fullFactorRow49 full_factor_row37_query full_factor_row49_query).trans
    (by decide +kernel)

theorem full_entry_37_49 :
    IntegerResidualGenerated.H0.EntryIdentity 37 49 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 37 49
    34569671460686817 4211189686821 18031321311379
    (full_gram_row37_query 49) (full_residual_row37_query 49)
    complete_dot_37_49 (by decide +kernel)

theorem complete_dot_37_50 :
    (∑ k, IntegerResidualGenerated.H0.cnum 37 k * IntegerResidualGenerated.H0.cnum 50 k) = 18031322136640 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 37 50
    fullFactorRow37 fullFactorRow50 full_factor_row37_query full_factor_row50_query).trans
    (by decide +kernel)

theorem full_entry_37_50 :
    IntegerResidualGenerated.H0.EntryIdentity 37 50 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 37 50
    34569671460686817 2628998472360 18031322136640
    (full_gram_row37_query 50) (full_residual_row37_query 50)
    complete_dot_37_50 (by decide +kernel)

theorem complete_dot_37_51 :
    (∑ k, IntegerResidualGenerated.H0.cnum 37 k * IntegerResidualGenerated.H0.cnum 51 k) = 18031320964880 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 37 51
    fullFactorRow37 fullFactorRow51 full_factor_row37_query full_factor_row51_query).trans
    (by decide +kernel)

theorem full_entry_37_51 :
    IntegerResidualGenerated.H0.EntryIdentity 37 51 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 37 51
    34569671460686817 4875497916120 18031320964880
    (full_gram_row37_query 51) (full_residual_row37_query 51)
    complete_dot_37_51 (by decide +kernel)

theorem complete_dot_37_52 :
    (∑ k, IntegerResidualGenerated.H0.cnum 37 k * IntegerResidualGenerated.H0.cnum 52 k) = 18031328674779 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 37 52
    fullFactorRow37 fullFactorRow52 full_factor_row37_query full_factor_row52_query).trans
    (by decide +kernel)

theorem full_entry_37_52 :
    IntegerResidualGenerated.H0.EntryIdentity 37 52 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 37 52
    34569671460686817 (-9905928156579) 18031328674779
    (full_gram_row37_query 52) (full_residual_row37_query 52)
    complete_dot_37_52 (by decide +kernel)

theorem complete_dot_37_53 :
    (∑ k, IntegerResidualGenerated.H0.cnum 37 k * IntegerResidualGenerated.H0.cnum 53 k) = 18031323273224 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 37 53
    fullFactorRow37 fullFactorRow53 full_factor_row37_query full_factor_row53_query).trans
    (by decide +kernel)

theorem full_entry_37_53 :
    IntegerResidualGenerated.H0.EntryIdentity 37 53 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 37 53
    34569671460686817 449938490976 18031323273224
    (full_gram_row37_query 53) (full_residual_row37_query 53)
    complete_dot_37_53 (by decide +kernel)

theorem complete_dot_37_54 :
    (∑ k, IntegerResidualGenerated.H0.cnum 37 k * IntegerResidualGenerated.H0.cnum 54 k) = 18031323086963 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 37 54
    fullFactorRow37 fullFactorRow54 full_factor_row37_query full_factor_row54_query).trans
    (by decide +kernel)

theorem full_entry_37_54 :
    IntegerResidualGenerated.H0.EntryIdentity 37 54 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 37 54
    34569671460686817 807038266437 18031323086963
    (full_gram_row37_query 54) (full_residual_row37_query 54)
    complete_dot_37_54 (by decide +kernel)

theorem complete_dot_37_55 :
    (∑ k, IntegerResidualGenerated.H0.cnum 37 k * IntegerResidualGenerated.H0.cnum 55 k) = 18031318738542 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 37 55
    fullFactorRow37 fullFactorRow55 full_factor_row37_query full_factor_row55_query).trans
    (by decide +kernel)

theorem full_entry_37_55 :
    IntegerResidualGenerated.H0.EntryIdentity 37 55 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 37 55
    34569671460686817 9143835356058 18031318738542
    (full_gram_row37_query 55) (full_residual_row37_query 55)
    complete_dot_37_55 (by decide +kernel)

theorem complete_dot_37_56 :
    (∑ k, IntegerResidualGenerated.H0.cnum 37 k * IntegerResidualGenerated.H0.cnum 56 k) = 18031324853245 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 37 56
    fullFactorRow37 fullFactorRow56 full_factor_row37_query full_factor_row56_query).trans
    (by decide +kernel)

theorem full_entry_37_56 :
    IntegerResidualGenerated.H0.EntryIdentity 37 56 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 37 56
    34569671460686817 (-2579279350245) 18031324853245
    (full_gram_row37_query 56) (full_residual_row37_query 56)
    complete_dot_37_56 (by decide +kernel)

theorem complete_dot_37_57 :
    (∑ k, IntegerResidualGenerated.H0.cnum 37 k * IntegerResidualGenerated.H0.cnum 57 k) = 108242466942983 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 37 57
    fullFactorRow37 fullFactorRow57 full_factor_row37_query full_factor_row57_query).trans
    (by decide +kernel)

theorem full_entry_37_57 :
    IntegerResidualGenerated.H0.EntryIdentity 37 57 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 37 57
    207522555943481460 (-9922072490583) 108242466942983
    (full_gram_row37_query 57) (full_residual_row37_query 57)
    complete_dot_37_57 (by decide +kernel)

theorem complete_dot_37_58 :
    (∑ k, IntegerResidualGenerated.H0.cnum 37 k * IntegerResidualGenerated.H0.cnum 58 k) = 18031321816613 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 37 58
    fullFactorRow37 fullFactorRow58 full_factor_row37_query full_factor_row58_query).trans
    (by decide +kernel)

theorem full_entry_37_58 :
    IntegerResidualGenerated.H0.EntryIdentity 37 58 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 37 58
    34569671460686817 3242554556787 18031321816613
    (full_gram_row37_query 58) (full_residual_row37_query 58)
    complete_dot_37_58 (by decide +kernel)

theorem complete_dot_37_59 :
    (∑ k, IntegerResidualGenerated.H0.cnum 37 k * IntegerResidualGenerated.H0.cnum 59 k) = 18031321311379 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 37 59
    fullFactorRow37 fullFactorRow59 full_factor_row37_query full_factor_row59_query).trans
    (by decide +kernel)

theorem full_entry_37_59 :
    IntegerResidualGenerated.H0.EntryIdentity 37 59 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 37 59
    34569671460686817 4211189686821 18031321311379
    (full_gram_row37_query 59) (full_residual_row37_query 59)
    complete_dot_37_59 (by decide +kernel)

theorem complete_dot_37_60 :
    (∑ k, IntegerResidualGenerated.H0.cnum 37 k * IntegerResidualGenerated.H0.cnum 60 k) = 18031322136640 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 37 60
    fullFactorRow37 fullFactorRow60 full_factor_row37_query full_factor_row60_query).trans
    (by decide +kernel)

theorem full_entry_37_60 :
    IntegerResidualGenerated.H0.EntryIdentity 37 60 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 37 60
    34569671460686817 2628998472360 18031322136640
    (full_gram_row37_query 60) (full_residual_row37_query 60)
    complete_dot_37_60 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_37_37 :
    (∑ k, IntegerResidualGenerated.K0.cnum 37 k * IntegerResidualGenerated.K0.cnum 37 k) = 313169550890928 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 37 37
    fullFactorRow37 fullFactorRow37 full_factor_row37_query full_factor_row37_query).trans
    (by decide +kernel)

theorem full_entry_37_37 :
    IntegerResidualGenerated.K0.EntryIdentity 37 37 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 37 37
    2268232945443962145 7219877499514225656 313169550890928
    (full_gram_row37_query 37) (full_residual_row37_query 37)
    complete_dot_37_37 (by decide +kernel)

theorem complete_dot_37_38 :
    (∑ k, IntegerResidualGenerated.K0.cnum 37 k * IntegerResidualGenerated.K0.cnum 38 k) = (-112905098163410) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 37 38
    fullFactorRow37 fullFactorRow38 full_factor_row37_query full_factor_row38_query).trans
    (by decide +kernel)

theorem full_entry_37_38 :
    IntegerResidualGenerated.K0.EntryIdentity 37 38 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 37 38
    (-815149241816210840) (-62533673734070) (-112905098163410)
    (full_gram_row37_query 38) (full_residual_row37_query 38)
    complete_dot_37_38 (by decide +kernel)

theorem complete_dot_37_39 :
    (∑ k, IntegerResidualGenerated.K0.cnum 37 k * IntegerResidualGenerated.K0.cnum 39 k) = (-112905104149027) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 37 39
    fullFactorRow37 fullFactorRow39 full_factor_row37_query full_factor_row39_query).trans
    (by decide +kernel)

theorem full_entry_37_39 :
    IntegerResidualGenerated.K0.EntryIdentity 37 39 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 37 39
    (-815149241816210840) (-19318877729129) (-112905104149027)
    (full_gram_row37_query 39) (full_residual_row37_query 39)
    complete_dot_37_39 (by decide +kernel)

theorem complete_dot_37_40 :
    (∑ k, IntegerResidualGenerated.K0.cnum 37 k * IntegerResidualGenerated.K0.cnum 40 k) = (-112905103514721) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 37 40
    fullFactorRow37 fullFactorRow40 full_factor_row37_query full_factor_row40_query).trans
    (by decide +kernel)

theorem full_entry_37_40 :
    IntegerResidualGenerated.K0.EntryIdentity 37 40 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 37 40
    (-815149241816210840) (-23898423061667) (-112905103514721)
    (full_gram_row37_query 40) (full_residual_row37_query 40)
    complete_dot_37_40 (by decide +kernel)

theorem complete_dot_37_41 :
    (∑ k, IntegerResidualGenerated.K0.cnum 37 k * IntegerResidualGenerated.K0.cnum 41 k) = (-112905107172571) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 37 41
    fullFactorRow37 fullFactorRow41 full_factor_row37_query full_factor_row41_query).trans
    (by decide +kernel)

theorem full_entry_37_41 :
    IntegerResidualGenerated.K0.EntryIdentity 37 41 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 37 41
    (-815149241816210840) 2510423606383 (-112905107172571)
    (full_gram_row37_query 41) (full_residual_row37_query 41)
    complete_dot_37_41 (by decide +kernel)

theorem complete_dot_37_42 :
    (∑ k, IntegerResidualGenerated.K0.cnum 37 k * IntegerResidualGenerated.K0.cnum 42 k) = (-112905105196826) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 37 42
    fullFactorRow37 fullFactorRow42 full_factor_row37_query full_factor_row42_query).trans
    (by decide +kernel)

theorem full_entry_37_42 :
    IntegerResidualGenerated.K0.EntryIdentity 37 42 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 37 42
    (-815149241816210840) (-11754006799502) (-112905105196826)
    (full_gram_row37_query 42) (full_residual_row37_query 42)
    complete_dot_37_42 (by decide +kernel)

theorem complete_dot_37_43 :
    (∑ k, IntegerResidualGenerated.K0.cnum 37 k * IntegerResidualGenerated.K0.cnum 43 k) = (-112905105581051) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 37 43
    fullFactorRow37 fullFactorRow43 full_factor_row37_query full_factor_row43_query).trans
    (by decide +kernel)

theorem full_entry_37_43 :
    IntegerResidualGenerated.K0.EntryIdentity 37 43 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 37 43
    (-815149241816210840) (-8979989518577) (-112905105581051)
    (full_gram_row37_query 43) (full_residual_row37_query 43)
    complete_dot_37_43 (by decide +kernel)

theorem complete_dot_37_44 :
    (∑ k, IntegerResidualGenerated.K0.cnum 37 k * IntegerResidualGenerated.K0.cnum 44 k) = (-112905102432497) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 37 44
    fullFactorRow37 fullFactorRow44 full_factor_row37_query full_factor_row44_query).trans
    (by decide +kernel)

theorem full_entry_37_44 :
    IntegerResidualGenerated.K0.EntryIdentity 37 44 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 37 44
    (-815149241816210840) (-31711834676819) (-112905102432497)
    (full_gram_row37_query 44) (full_residual_row37_query 44)
    complete_dot_37_44 (by decide +kernel)

theorem complete_dot_37_45 :
    (∑ k, IntegerResidualGenerated.K0.cnum 37 k * IntegerResidualGenerated.K0.cnum 45 k) = (-112905103310736) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 37 45
    fullFactorRow37 fullFactorRow45 full_factor_row37_query full_factor_row45_query).trans
    (by decide +kernel)

theorem full_entry_37_45 :
    IntegerResidualGenerated.K0.EntryIdentity 37 45 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 37 45
    (-815149241816210840) (-25371148457072) (-112905103310736)
    (full_gram_row37_query 45) (full_residual_row37_query 45)
    complete_dot_37_45 (by decide +kernel)

theorem complete_dot_37_46 :
    (∑ k, IntegerResidualGenerated.K0.cnum 37 k * IntegerResidualGenerated.K0.cnum 46 k) = (-112905104330361) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 37 46
    fullFactorRow37 fullFactorRow46 full_factor_row37_query full_factor_row46_query).trans
    (by decide +kernel)

theorem full_entry_37_46 :
    IntegerResidualGenerated.K0.EntryIdentity 37 46 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 37 46
    (-815149241816210840) (-18009687411947) (-112905104330361)
    (full_gram_row37_query 46) (full_residual_row37_query 46)
    complete_dot_37_46 (by decide +kernel)

theorem complete_dot_37_47 :
    (∑ k, IntegerResidualGenerated.K0.cnum 37 k * IntegerResidualGenerated.K0.cnum 47 k) = 160840456982352 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 37 47
    fullFactorRow37 fullFactorRow47 full_factor_row37_query full_factor_row47_query).trans
    (by decide +kernel)

theorem full_entry_37_47 :
    IntegerResidualGenerated.K0.EntryIdentity 37 47 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 37 47
    1161231628368748860 39739902413904 160840456982352
    (full_gram_row37_query 47) (full_residual_row37_query 47)
    complete_dot_37_47 (by decide +kernel)

theorem complete_dot_37_48 :
    (∑ k, IntegerResidualGenerated.K0.cnum 37 k * IntegerResidualGenerated.K0.cnum 48 k) = (-65128767838427) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 37 48
    fullFactorRow37 fullFactorRow48 full_factor_row37_query full_factor_row48_query).trans
    (by decide +kernel)

theorem full_entry_37_48 :
    IntegerResidualGenerated.K0.EntryIdentity 37 48 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 37 48
    (-470215009082123910) (-89518980292929) (-65128767838427)
    (full_gram_row37_query 48) (full_residual_row37_query 48)
    complete_dot_37_48 (by decide +kernel)

theorem complete_dot_37_49 :
    (∑ k, IntegerResidualGenerated.K0.cnum 37 k * IntegerResidualGenerated.K0.cnum 49 k) = (-65128773824044) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 37 49
    fullFactorRow37 fullFactorRow49 full_factor_row37_query full_factor_row49_query).trans
    (by decide +kernel)

theorem full_entry_37_49 :
    IntegerResidualGenerated.K0.EntryIdentity 37 49 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 37 49
    (-470215009082123910) (-46304184287988) (-65128773824044)
    (full_gram_row37_query 49) (full_residual_row37_query 49)
    complete_dot_37_49 (by decide +kernel)

theorem complete_dot_37_50 :
    (∑ k, IntegerResidualGenerated.K0.cnum 37 k * IntegerResidualGenerated.K0.cnum 50 k) = (-65128773189738) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 37 50
    fullFactorRow37 fullFactorRow50 full_factor_row37_query full_factor_row50_query).trans
    (by decide +kernel)

theorem full_entry_37_50 :
    IntegerResidualGenerated.K0.EntryIdentity 37 50 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 37 50
    (-470215009082123910) (-50883729620526) (-65128773189738)
    (full_gram_row37_query 50) (full_residual_row37_query 50)
    complete_dot_37_50 (by decide +kernel)

theorem complete_dot_37_51 :
    (∑ k, IntegerResidualGenerated.K0.cnum 37 k * IntegerResidualGenerated.K0.cnum 51 k) = (-65128776847588) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 37 51
    fullFactorRow37 fullFactorRow51 full_factor_row37_query full_factor_row51_query).trans
    (by decide +kernel)

theorem full_entry_37_51 :
    IntegerResidualGenerated.K0.EntryIdentity 37 51 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 37 51
    (-470215009082123910) (-24474882952476) (-65128776847588)
    (full_gram_row37_query 51) (full_residual_row37_query 51)
    complete_dot_37_51 (by decide +kernel)

theorem complete_dot_37_52 :
    (∑ k, IntegerResidualGenerated.K0.cnum 37 k * IntegerResidualGenerated.K0.cnum 52 k) = (-65128774871843) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 37 52
    fullFactorRow37 fullFactorRow52 full_factor_row37_query full_factor_row52_query).trans
    (by decide +kernel)

theorem full_entry_37_52 :
    IntegerResidualGenerated.K0.EntryIdentity 37 52 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 37 52
    (-470215009082123910) (-38739313358361) (-65128774871843)
    (full_gram_row37_query 52) (full_residual_row37_query 52)
    complete_dot_37_52 (by decide +kernel)

theorem complete_dot_37_53 :
    (∑ k, IntegerResidualGenerated.K0.cnum 37 k * IntegerResidualGenerated.K0.cnum 53 k) = (-65128775256068) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 37 53
    fullFactorRow37 fullFactorRow53 full_factor_row37_query full_factor_row53_query).trans
    (by decide +kernel)

theorem full_entry_37_53 :
    IntegerResidualGenerated.K0.EntryIdentity 37 53 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 37 53
    (-470215009082123910) (-35965296077436) (-65128775256068)
    (full_gram_row37_query 53) (full_residual_row37_query 53)
    complete_dot_37_53 (by decide +kernel)

theorem complete_dot_37_54 :
    (∑ k, IntegerResidualGenerated.K0.cnum 37 k * IntegerResidualGenerated.K0.cnum 54 k) = (-65128772107514) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 37 54
    fullFactorRow37 fullFactorRow54 full_factor_row37_query full_factor_row54_query).trans
    (by decide +kernel)

theorem full_entry_37_54 :
    IntegerResidualGenerated.K0.EntryIdentity 37 54 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 37 54
    (-470215009082123910) (-58697141235678) (-65128772107514)
    (full_gram_row37_query 54) (full_residual_row37_query 54)
    complete_dot_37_54 (by decide +kernel)

theorem complete_dot_37_55 :
    (∑ k, IntegerResidualGenerated.K0.cnum 37 k * IntegerResidualGenerated.K0.cnum 55 k) = (-65128772985753) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 37 55
    fullFactorRow37 fullFactorRow55 full_factor_row37_query full_factor_row55_query).trans
    (by decide +kernel)

theorem full_entry_37_55 :
    IntegerResidualGenerated.K0.EntryIdentity 37 55 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 37 55
    (-470215009082123910) (-52356455015931) (-65128772985753)
    (full_gram_row37_query 55) (full_residual_row37_query 55)
    complete_dot_37_55 (by decide +kernel)

theorem complete_dot_37_56 :
    (∑ k, IntegerResidualGenerated.K0.cnum 37 k * IntegerResidualGenerated.K0.cnum 56 k) = (-65128774005378) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 37 56
    fullFactorRow37 fullFactorRow56 full_factor_row37_query full_factor_row56_query).trans
    (by decide +kernel)

theorem full_entry_37_56 :
    IntegerResidualGenerated.K0.EntryIdentity 37 56 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 37 56
    (-470215009082123910) (-44994993970806) (-65128774005378)
    (full_gram_row37_query 56) (full_residual_row37_query 56)
    complete_dot_37_56 (by decide +kernel)

theorem complete_dot_37_57 :
    (∑ k, IntegerResidualGenerated.K0.cnum 37 k * IntegerResidualGenerated.K0.cnum 57 k) = 160840456982352 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 37 57
    fullFactorRow37 fullFactorRow57 full_factor_row37_query full_factor_row57_query).trans
    (by decide +kernel)

theorem full_entry_37_57 :
    IntegerResidualGenerated.K0.EntryIdentity 37 57 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 37 57
    1161231628368748860 39739902413904 160840456982352
    (full_gram_row37_query 57) (full_residual_row37_query 57)
    complete_dot_37_57 (by decide +kernel)

theorem complete_dot_37_58 :
    (∑ k, IntegerResidualGenerated.K0.cnum 37 k * IntegerResidualGenerated.K0.cnum 58 k) = (-65128767838427) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 37 58
    fullFactorRow37 fullFactorRow58 full_factor_row37_query full_factor_row58_query).trans
    (by decide +kernel)

theorem full_entry_37_58 :
    IntegerResidualGenerated.K0.EntryIdentity 37 58 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 37 58
    (-470215009082123910) (-89518980292929) (-65128767838427)
    (full_gram_row37_query 58) (full_residual_row37_query 58)
    complete_dot_37_58 (by decide +kernel)

theorem complete_dot_37_59 :
    (∑ k, IntegerResidualGenerated.K0.cnum 37 k * IntegerResidualGenerated.K0.cnum 59 k) = (-65128773824044) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 37 59
    fullFactorRow37 fullFactorRow59 full_factor_row37_query full_factor_row59_query).trans
    (by decide +kernel)

theorem full_entry_37_59 :
    IntegerResidualGenerated.K0.EntryIdentity 37 59 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 37 59
    (-470215009082123910) (-46304184287988) (-65128773824044)
    (full_gram_row37_query 59) (full_residual_row37_query 59)
    complete_dot_37_59 (by decide +kernel)

theorem complete_dot_37_60 :
    (∑ k, IntegerResidualGenerated.K0.cnum 37 k * IntegerResidualGenerated.K0.cnum 60 k) = (-65128773189738) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 37 60
    fullFactorRow37 fullFactorRow60 full_factor_row37_query full_factor_row60_query).trans
    (by decide +kernel)

theorem full_entry_37_60 :
    IntegerResidualGenerated.K0.EntryIdentity 37 60 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 37 60
    (-470215009082123910) (-50883729620526) (-65128773189738)
    (full_gram_row37_query 60) (full_residual_row37_query 60)
    complete_dot_37_60 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
