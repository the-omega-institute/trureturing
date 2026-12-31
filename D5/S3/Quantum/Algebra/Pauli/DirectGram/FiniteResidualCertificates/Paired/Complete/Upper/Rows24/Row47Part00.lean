/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows24/Row47Part00
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows24/Row47Part00.PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.complete_dot_47_47
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row61
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row62
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row63
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row64
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Gram.Row47
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Residual.Row47
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow66
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Pilot
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row66

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_dot_47_47 :
    (∑ k, IntegerResidualGenerated.H0.cnum 47 k * IntegerResidualGenerated.H0.cnum 47 k) = 384830453380513 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 47 47
    fullFactorRow47 fullFactorRow47 full_factor_row47_query full_factor_row47_query).trans
    (by decide +kernel)

theorem full_entry_47_47 :
    IntegerResidualGenerated.H0.EntryIdentity 47 47 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 47 47
    739714495112656635 1917165061083730887 384830453380513
    (full_gram_row47_query 47) (full_residual_row47_query 47)
    complete_dot_47_47 (by decide +kernel)

theorem complete_dot_47_48 :
    (∑ k, IntegerResidualGenerated.H0.cnum 47 k * IntegerResidualGenerated.H0.cnum 48 k) = (-70623357501097) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 47 48
    fullFactorRow47 fullFactorRow48 full_factor_row47_query full_factor_row48_query).trans
    (by decide +kernel)

theorem full_entry_47_48 :
    IntegerResidualGenerated.H0.EntryIdentity 47 48 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 47 48
    (-135399175439062260) (-3814601590503) (-70623357501097)
    (full_gram_row47_query 48) (full_residual_row47_query 48)
    complete_dot_47_48 (by decide +kernel)

theorem complete_dot_47_49 :
    (∑ k, IntegerResidualGenerated.H0.cnum 47 k * IntegerResidualGenerated.H0.cnum 49 k) = (-70623359381825) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 47 49
    fullFactorRow47 fullFactorRow49 full_factor_row47_query full_factor_row49_query).trans
    (by decide +kernel)

theorem full_entry_47_49 :
    IntegerResidualGenerated.H0.EntryIdentity 47 49 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 47 49
    (-135399175439062260) (-208867988175) (-70623359381825)
    (full_gram_row47_query 49) (full_residual_row47_query 49)
    complete_dot_47_49 (by decide +kernel)

theorem complete_dot_47_50 :
    (∑ k, IntegerResidualGenerated.H0.cnum 47 k * IntegerResidualGenerated.H0.cnum 50 k) = (-70623359520567) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 47 50
    fullFactorRow47 fullFactorRow50 full_factor_row47_query full_factor_row50_query).trans
    (by decide +kernel)

theorem full_entry_47_50 :
    IntegerResidualGenerated.H0.EntryIdentity 47 50 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 47 50
    (-135399175439062260) 57128312967 (-70623359520567)
    (full_gram_row47_query 50) (full_residual_row47_query 50)
    complete_dot_47_50 (by decide +kernel)

theorem complete_dot_47_51 :
    (∑ k, IntegerResidualGenerated.H0.cnum 47 k * IntegerResidualGenerated.H0.cnum 51 k) = (-70623363004265) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 47 51
    fullFactorRow47 fullFactorRow51 full_factor_row47_query full_factor_row51_query).trans
    (by decide +kernel)

theorem full_entry_47_51 :
    IntegerResidualGenerated.H0.EntryIdentity 47 51 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 47 51
    (-135399175439062260) 6736077602265 (-70623363004265)
    (full_gram_row47_query 51) (full_residual_row47_query 51)
    complete_dot_47_51 (by decide +kernel)

theorem complete_dot_47_52 :
    (∑ k, IntegerResidualGenerated.H0.cnum 47 k * IntegerResidualGenerated.H0.cnum 52 k) = (-70623356777938) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 47 52
    fullFactorRow47 fullFactorRow52 full_factor_row47_query full_factor_row52_query).trans
    (by decide +kernel)

theorem full_entry_47_52 :
    IntegerResidualGenerated.H0.EntryIdentity 47 52 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 47 52
    (-135399175439062260) (-5201042748462) (-70623356777938)
    (full_gram_row47_query 52) (full_residual_row47_query 52)
    complete_dot_47_52 (by decide +kernel)

theorem complete_dot_47_53 :
    (∑ k, IntegerResidualGenerated.H0.cnum 47 k * IntegerResidualGenerated.H0.cnum 53 k) = (-70623362294894) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 47 53
    fullFactorRow47 fullFactorRow53 full_factor_row47_query full_factor_row53_query).trans
    (by decide +kernel)

theorem full_entry_47_53 :
    IntegerResidualGenerated.H0.EntryIdentity 47 53 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 47 53
    (-135399175439062260) 5376070811694 (-70623362294894)
    (full_gram_row47_query 53) (full_residual_row47_query 53)
    complete_dot_47_53 (by decide +kernel)

theorem complete_dot_47_54 :
    (∑ k, IntegerResidualGenerated.H0.cnum 47 k * IntegerResidualGenerated.H0.cnum 54 k) = (-70623357346513) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 47 54
    fullFactorRow47 fullFactorRow54 full_factor_row47_query full_factor_row54_query).trans
    (by decide +kernel)

theorem full_entry_47_54 :
    IntegerResidualGenerated.H0.EntryIdentity 47 54 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 47 54
    (-135399175439062260) (-4110970189887) (-70623357346513)
    (full_gram_row47_query 54) (full_residual_row47_query 54)
    complete_dot_47_54 (by decide +kernel)

theorem complete_dot_47_55 :
    (∑ k, IntegerResidualGenerated.H0.cnum 47 k * IntegerResidualGenerated.H0.cnum 55 k) = (-70623362533905) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 47 55
    fullFactorRow47 fullFactorRow55 full_factor_row47_query full_factor_row55_query).trans
    (by decide +kernel)

theorem full_entry_47_55 :
    IntegerResidualGenerated.H0.EntryIdentity 47 55 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 47 55
    (-135399175439062260) 5834302939905 (-70623362533905)
    (full_gram_row47_query 55) (full_residual_row47_query 55)
    complete_dot_47_55 (by decide +kernel)

theorem complete_dot_47_56 :
    (∑ k, IntegerResidualGenerated.H0.cnum 47 k * IntegerResidualGenerated.H0.cnum 56 k) = (-70623357504040) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 47 56
    fullFactorRow47 fullFactorRow56 full_factor_row47_query full_factor_row56_query).trans
    (by decide +kernel)

theorem full_entry_47_56 :
    IntegerResidualGenerated.H0.EntryIdentity 47 56 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 47 56
    (-135399175439062260) (-3808959267960) (-70623357504040)
    (full_gram_row47_query 56) (full_residual_row47_query 56)
    complete_dot_47_56 (by decide +kernel)

theorem complete_dot_47_57 :
    (∑ k, IntegerResidualGenerated.H0.cnum 47 k * IntegerResidualGenerated.H0.cnum 57 k) = 108242471177011 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 47 57
    fullFactorRow47 fullFactorRow57 full_factor_row47_query full_factor_row57_query).trans
    (by decide +kernel)

theorem full_entry_47_57 :
    IntegerResidualGenerated.H0.EntryIdentity 47 57 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 47 57
    207522555943481460 (-18039555206211) 108242471177011
    (full_gram_row47_query 57) (full_residual_row47_query 57)
    complete_dot_47_57 (by decide +kernel)

theorem complete_dot_47_58 :
    (∑ k, IntegerResidualGenerated.H0.cnum 47 k * IntegerResidualGenerated.H0.cnum 58 k) = 18031322081561 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 47 58
    fullFactorRow47 fullFactorRow58 full_factor_row47_query full_factor_row58_query).trans
    (by decide +kernel)

theorem full_entry_47_58 :
    IntegerResidualGenerated.H0.EntryIdentity 47 58 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 47 58
    34569671460686817 2734595986239 18031322081561
    (full_gram_row47_query 58) (full_residual_row47_query 58)
    complete_dot_47_58 (by decide +kernel)

theorem complete_dot_47_59 :
    (∑ k, IntegerResidualGenerated.H0.cnum 47 k * IntegerResidualGenerated.H0.cnum 59 k) = 18031320200833 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 47 59
    fullFactorRow47 fullFactorRow59 full_factor_row47_query full_factor_row59_query).trans
    (by decide +kernel)

theorem full_entry_47_59 :
    IntegerResidualGenerated.H0.EntryIdentity 47 59 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 47 59
    34569671460686817 6340329588567 18031320200833
    (full_gram_row47_query 59) (full_residual_row47_query 59)
    complete_dot_47_59 (by decide +kernel)

theorem complete_dot_47_60 :
    (∑ k, IntegerResidualGenerated.H0.cnum 47 k * IntegerResidualGenerated.H0.cnum 60 k) = 18031320062091 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 47 60
    fullFactorRow47 fullFactorRow60 full_factor_row47_query full_factor_row60_query).trans
    (by decide +kernel)

theorem full_entry_47_60 :
    IntegerResidualGenerated.H0.EntryIdentity 47 60 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 47 60
    34569671460686817 6606325889709 18031320062091
    (full_gram_row47_query 60) (full_residual_row47_query 60)
    complete_dot_47_60 (by decide +kernel)

theorem complete_dot_47_61 :
    (∑ k, IntegerResidualGenerated.H0.cnum 47 k * IntegerResidualGenerated.H0.cnum 61 k) = 18031316578393 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 47 61
    fullFactorRow47 fullFactorRow61 full_factor_row47_query full_factor_row61_query).trans
    (by decide +kernel)

theorem full_entry_47_61 :
    IntegerResidualGenerated.H0.EntryIdentity 47 61 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 47 61
    34569671460686817 13285275179007 18031316578393
    (full_gram_row47_query 61) (full_residual_row47_query 61)
    complete_dot_47_61 (by decide +kernel)

theorem complete_dot_47_62 :
    (∑ k, IntegerResidualGenerated.H0.cnum 47 k * IntegerResidualGenerated.H0.cnum 62 k) = 18031322804720 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 47 62
    fullFactorRow47 fullFactorRow62 full_factor_row47_query full_factor_row62_query).trans
    (by decide +kernel)

theorem full_entry_47_62 :
    IntegerResidualGenerated.H0.EntryIdentity 47 62 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 47 62
    34569671460686817 1348154828280 18031322804720
    (full_gram_row47_query 62) (full_residual_row47_query 62)
    complete_dot_47_62 (by decide +kernel)

theorem complete_dot_47_63 :
    (∑ k, IntegerResidualGenerated.H0.cnum 47 k * IntegerResidualGenerated.H0.cnum 63 k) = 18031317287764 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 47 63
    fullFactorRow47 fullFactorRow63 full_factor_row47_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_47_63 :
    IntegerResidualGenerated.H0.EntryIdentity 47 63 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 47 63
    34569671460686817 11925268388436 18031317287764
    (full_gram_row47_query 63) (full_residual_row47_query 63)
    complete_dot_47_63 (by decide +kernel)

theorem complete_dot_47_64 :
    (∑ k, IntegerResidualGenerated.H0.cnum 47 k * IntegerResidualGenerated.H0.cnum 64 k) = 18031322236145 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 47 64
    fullFactorRow47 fullFactorRow64 full_factor_row47_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_47_64 :
    IntegerResidualGenerated.H0.EntryIdentity 47 64 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 47 64
    34569671460686817 2438227386855 18031322236145
    (full_gram_row47_query 64) (full_residual_row47_query 64)
    complete_dot_47_64 (by decide +kernel)

theorem complete_dot_47_65 :
    (∑ k, IntegerResidualGenerated.H0.cnum 47 k * IntegerResidualGenerated.H0.cnum 65 k) = 18031317048753 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 47 65
    fullFactorRow47 factorRow65 full_factor_row47_query factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_47_65 :
    IntegerResidualGenerated.H0.EntryIdentity 47 65 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 47 65
    34569671460686817 12383500516647 18031317048753
    (full_gram_row47_query 65) (full_residual_row47_query 65)
    complete_dot_47_65 (by decide +kernel)

theorem complete_dot_47_66 :
    (∑ k, IntegerResidualGenerated.H0.cnum 47 k * IntegerResidualGenerated.H0.cnum 66 k) = 18031322078618 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 47 66
    fullFactorRow47 factorRow66 full_factor_row47_query factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_47_66 :
    IntegerResidualGenerated.H0.EntryIdentity 47 66 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 47 66
    34569671460686817 2740238308782 18031322078618
    (full_gram_row47_query 66) (full_residual_row47_query 66)
    complete_dot_47_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_47_47 :
    (∑ k, IntegerResidualGenerated.K0.cnum 47 k * IntegerResidualGenerated.K0.cnum 47 k) = 313169548286610 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 47 47
    fullFactorRow47 fullFactorRow47 full_factor_row47_query full_factor_row47_query).trans
    (by decide +kernel)

theorem full_entry_47_47 :
    IntegerResidualGenerated.K0.EntryIdentity 47 47 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 47 47
    2268232945443962145 7219896302099005470 313169548286610
    (full_gram_row47_query 47) (full_residual_row47_query 47)
    complete_dot_47_47 (by decide +kernel)

theorem complete_dot_47_48 :
    (∑ k, IntegerResidualGenerated.K0.cnum 47 k * IntegerResidualGenerated.K0.cnum 48 k) = (-112905100229478) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 47 48
    fullFactorRow47 fullFactorRow48 full_factor_row47_query full_factor_row48_query).trans
    (by decide +kernel)

theorem full_entry_47_48 :
    IntegerResidualGenerated.K0.EntryIdentity 47 48 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 47 48
    (-815149241816210840) (-47617131771506) (-112905100229478)
    (full_gram_row47_query 48) (full_residual_row47_query 48)
    complete_dot_47_48 (by decide +kernel)

theorem complete_dot_47_49 :
    (∑ k, IntegerResidualGenerated.K0.cnum 47 k * IntegerResidualGenerated.K0.cnum 49 k) = (-112905104409966) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 47 49
    fullFactorRow47 fullFactorRow49 full_factor_row47_query full_factor_row49_query).trans
    (by decide +kernel)

theorem full_entry_47_49 :
    IntegerResidualGenerated.K0.EntryIdentity 47 49 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 47 49
    (-815149241816210840) (-17434957382282) (-112905104409966)
    (full_gram_row47_query 49) (full_residual_row47_query 49)
    complete_dot_47_49 (by decide +kernel)

theorem complete_dot_47_50 :
    (∑ k, IntegerResidualGenerated.K0.cnum 47 k * IntegerResidualGenerated.K0.cnum 50 k) = (-112905105039129) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 47 50
    fullFactorRow47 fullFactorRow50 full_factor_row47_query full_factor_row50_query).trans
    (by decide +kernel)

theorem full_entry_47_50 :
    IntegerResidualGenerated.K0.EntryIdentity 47 50 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 47 50
    (-815149241816210840) (-12892543342283) (-112905105039129)
    (full_gram_row47_query 50) (full_residual_row47_query 50)
    complete_dot_47_50 (by decide +kernel)

theorem complete_dot_47_51 :
    (∑ k, IntegerResidualGenerated.K0.cnum 47 k * IntegerResidualGenerated.K0.cnum 51 k) = (-112905108525797) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 47 51
    fullFactorRow47 fullFactorRow51 full_factor_row47_query full_factor_row51_query).trans
    (by decide +kernel)

theorem full_entry_47_51 :
    IntegerResidualGenerated.K0.EntryIdentity 47 51 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 47 51
    (-815149241816210840) 12280408144081 (-112905108525797)
    (full_gram_row47_query 51) (full_residual_row47_query 51)
    complete_dot_47_51 (by decide +kernel)

theorem complete_dot_47_52 :
    (∑ k, IntegerResidualGenerated.K0.cnum 47 k * IntegerResidualGenerated.K0.cnum 52 k) = (-112905108283217) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 47 52
    fullFactorRow47 fullFactorRow52 full_factor_row47_query full_factor_row52_query).trans
    (by decide +kernel)

theorem full_entry_47_52 :
    IntegerResidualGenerated.K0.EntryIdentity 47 52 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 47 52
    (-815149241816210840) 10529035609741 (-112905108283217)
    (full_gram_row47_query 52) (full_residual_row47_query 52)
    complete_dot_47_52 (by decide +kernel)

theorem complete_dot_47_53 :
    (∑ k, IntegerResidualGenerated.K0.cnum 47 k * IntegerResidualGenerated.K0.cnum 53 k) = (-112905107214040) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 47 53
    fullFactorRow47 fullFactorRow53 full_factor_row47_query full_factor_row53_query).trans
    (by decide +kernel)

theorem full_entry_47_53 :
    IntegerResidualGenerated.K0.EntryIdentity 47 53 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 47 53
    (-815149241816210840) 2809820372920 (-112905107214040)
    (full_gram_row47_query 53) (full_residual_row47_query 53)
    complete_dot_47_53 (by decide +kernel)

theorem complete_dot_47_54 :
    (∑ k, IntegerResidualGenerated.K0.cnum 47 k * IntegerResidualGenerated.K0.cnum 54 k) = (-112905103608699) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 47 54
    fullFactorRow47 fullFactorRow54 full_factor_row47_query full_factor_row54_query).trans
    (by decide +kernel)

theorem full_entry_47_54 :
    IntegerResidualGenerated.K0.EntryIdentity 47 54 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 47 54
    (-815149241816210840) (-23219923234673) (-112905103608699)
    (full_gram_row47_query 54) (full_residual_row47_query 54)
    complete_dot_47_54 (by decide +kernel)

theorem complete_dot_47_55 :
    (∑ k, IntegerResidualGenerated.K0.cnum 47 k * IntegerResidualGenerated.K0.cnum 55 k) = (-112905103799030) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 47 55
    fullFactorRow47 fullFactorRow55 full_factor_row47_query full_factor_row55_query).trans
    (by decide +kernel)

theorem full_entry_47_55 :
    IntegerResidualGenerated.K0.EntryIdentity 47 55 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 47 55
    (-815149241816210840) (-21845776619810) (-112905103799030)
    (full_gram_row47_query 55) (full_residual_row47_query 55)
    complete_dot_47_55 (by decide +kernel)

theorem complete_dot_47_56 :
    (∑ k, IntegerResidualGenerated.K0.cnum 47 k * IntegerResidualGenerated.K0.cnum 56 k) = (-112905107125048) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 47 56
    fullFactorRow47 fullFactorRow56 full_factor_row47_query full_factor_row56_query).trans
    (by decide +kernel)

theorem full_entry_47_56 :
    IntegerResidualGenerated.K0.EntryIdentity 47 56 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 47 56
    (-815149241816210840) 2167318334104 (-112905107125048)
    (full_gram_row47_query 56) (full_residual_row47_query 56)
    complete_dot_47_56 (by decide +kernel)

theorem complete_dot_47_57 :
    (∑ k, IntegerResidualGenerated.K0.cnum 47 k * IntegerResidualGenerated.K0.cnum 57 k) = 160840455517260 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 47 57
    fullFactorRow47 fullFactorRow57 full_factor_row47_query full_factor_row57_query).trans
    (by decide +kernel)

theorem full_entry_47_57 :
    IntegerResidualGenerated.K0.EntryIdentity 47 57 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 47 57
    1161231628368748860 50317534078020 160840455517260
    (full_gram_row47_query 57) (full_residual_row47_query 57)
    complete_dot_47_57 (by decide +kernel)

theorem complete_dot_47_58 :
    (∑ k, IntegerResidualGenerated.K0.cnum 47 k * IntegerResidualGenerated.K0.cnum 58 k) = (-65128769445648) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 47 58
    fullFactorRow47 fullFactorRow58 full_factor_row47_query full_factor_row58_query).trans
    (by decide +kernel)

theorem full_entry_47_58 :
    IntegerResidualGenerated.K0.EntryIdentity 47 58 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 47 58
    (-470215009082123910) (-77915209512096) (-65128769445648)
    (full_gram_row47_query 58) (full_residual_row47_query 58)
    complete_dot_47_58 (by decide +kernel)

theorem complete_dot_47_59 :
    (∑ k, IntegerResidualGenerated.K0.cnum 47 k * IntegerResidualGenerated.K0.cnum 59 k) = (-65128773626136) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 47 59
    fullFactorRow47 fullFactorRow59 full_factor_row47_query full_factor_row59_query).trans
    (by decide +kernel)

theorem full_entry_47_59 :
    IntegerResidualGenerated.K0.EntryIdentity 47 59 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 47 59
    (-470215009082123910) (-47733035122872) (-65128773626136)
    (full_gram_row47_query 59) (full_residual_row47_query 59)
    complete_dot_47_59 (by decide +kernel)

theorem complete_dot_47_60 :
    (∑ k, IntegerResidualGenerated.K0.cnum 47 k * IntegerResidualGenerated.K0.cnum 60 k) = (-65128774255299) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 47 60
    fullFactorRow47 fullFactorRow60 full_factor_row47_query full_factor_row60_query).trans
    (by decide +kernel)

theorem full_entry_47_60 :
    IntegerResidualGenerated.K0.EntryIdentity 47 60 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 47 60
    (-470215009082123910) (-43190621082873) (-65128774255299)
    (full_gram_row47_query 60) (full_residual_row47_query 60)
    complete_dot_47_60 (by decide +kernel)

theorem complete_dot_47_61 :
    (∑ k, IntegerResidualGenerated.K0.cnum 47 k * IntegerResidualGenerated.K0.cnum 61 k) = (-65128777741967) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 47 61
    fullFactorRow47 fullFactorRow61 full_factor_row47_query full_factor_row61_query).trans
    (by decide +kernel)

theorem full_entry_47_61 :
    IntegerResidualGenerated.K0.EntryIdentity 47 61 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 47 61
    (-470215009082123910) (-18017669596509) (-65128777741967)
    (full_gram_row47_query 61) (full_residual_row47_query 61)
    complete_dot_47_61 (by decide +kernel)

theorem complete_dot_47_62 :
    (∑ k, IntegerResidualGenerated.K0.cnum 47 k * IntegerResidualGenerated.K0.cnum 62 k) = (-65128777499387) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 47 62
    fullFactorRow47 fullFactorRow62 full_factor_row47_query full_factor_row62_query).trans
    (by decide +kernel)

theorem full_entry_47_62 :
    IntegerResidualGenerated.K0.EntryIdentity 47 62 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 47 62
    (-470215009082123910) (-19769042130849) (-65128777499387)
    (full_gram_row47_query 62) (full_residual_row47_query 62)
    complete_dot_47_62 (by decide +kernel)

theorem complete_dot_47_63 :
    (∑ k, IntegerResidualGenerated.K0.cnum 47 k * IntegerResidualGenerated.K0.cnum 63 k) = (-65128776430210) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 47 63
    fullFactorRow47 fullFactorRow63 full_factor_row47_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_47_63 :
    IntegerResidualGenerated.K0.EntryIdentity 47 63 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 47 63
    (-470215009082123910) (-27488257367670) (-65128776430210)
    (full_gram_row47_query 63) (full_residual_row47_query 63)
    complete_dot_47_63 (by decide +kernel)

theorem complete_dot_47_64 :
    (∑ k, IntegerResidualGenerated.K0.cnum 47 k * IntegerResidualGenerated.K0.cnum 64 k) = (-65128772824869) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 47 64
    fullFactorRow47 fullFactorRow64 full_factor_row47_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_47_64 :
    IntegerResidualGenerated.K0.EntryIdentity 47 64 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 47 64
    (-470215009082123910) (-53518000975263) (-65128772824869)
    (full_gram_row47_query 64) (full_residual_row47_query 64)
    complete_dot_47_64 (by decide +kernel)

theorem complete_dot_47_65 :
    (∑ k, IntegerResidualGenerated.K0.cnum 47 k * IntegerResidualGenerated.K0.cnum 65 k) = (-65128773015200) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 47 65
    fullFactorRow47 fullFactorRow65 full_factor_row47_query full_factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_47_65 :
    IntegerResidualGenerated.K0.EntryIdentity 47 65 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 47 65
    (-470215009082123910) (-52143854360400) (-65128773015200)
    (full_gram_row47_query 65) (full_residual_row47_query 65)
    complete_dot_47_65 (by decide +kernel)

theorem complete_dot_47_66 :
    (∑ k, IntegerResidualGenerated.K0.cnum 47 k * IntegerResidualGenerated.K0.cnum 66 k) = (-65128776341218) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 47 66
    fullFactorRow47 fullFactorRow66 full_factor_row47_query full_factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_47_66 :
    IntegerResidualGenerated.K0.EntryIdentity 47 66 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 47 66
    (-470215009082123910) (-28130759406486) (-65128776341218)
    (full_gram_row47_query 66) (full_residual_row47_query 66)
    complete_dot_47_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
