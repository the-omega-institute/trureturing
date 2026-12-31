/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows48/Row49Part00
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows48/Row49Part00.PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.complete_dot_49_49
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Gram.Row49
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Residual.Row49
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow66
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Pilot
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row66

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_dot_49_49 :
    (∑ k, IntegerResidualGenerated.H0.cnum 49 k * IntegerResidualGenerated.H0.cnum 49 k) = 538254953903266 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 49 49
    fullFactorRow49 fullFactorRow49 full_factor_row49_query full_factor_row49_query).trans
    (by decide +kernel)

theorem full_entry_49_49 :
    IntegerResidualGenerated.H0.EntryIdentity 49 49 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 49 49
    1033860157683250755 1917221804955276534 538254953903266
    (full_gram_row49_query 49) (full_residual_row49_query 49)
    complete_dot_49_49 (by decide +kernel)

theorem complete_dot_49_50 :
    (∑ k, IntegerResidualGenerated.H0.cnum 49 k * IntegerResidualGenerated.H0.cnum 50 k) = 345935824699061 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 49 50
    fullFactorRow49 fullFactorRow50 full_factor_row49_query full_factor_row50_query).trans
    (by decide +kernel)

theorem full_entry_49_50 :
    IntegerResidualGenerated.H0.EntryIdentity 49 50 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 49 50
    663228514322475860 5273611411739 345935824699061
    (full_gram_row49_query 50) (full_residual_row49_query 50)
    complete_dot_49_50 (by decide +kernel)

theorem complete_dot_49_51 :
    (∑ k, IntegerResidualGenerated.H0.cnum 49 k * IntegerResidualGenerated.H0.cnum 51 k) = (-45535402476023) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 49 51
    fullFactorRow49 fullFactorRow51 full_factor_row49_query full_factor_row51_query).trans
    (by decide +kernel)

theorem full_entry_49_51 :
    IntegerResidualGenerated.H0.EntryIdentity 49 51 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 49 51
    (-87300526805747190) (-7643313418377) (-45535402476023)
    (full_gram_row49_query 51) (full_residual_row49_query 51)
    complete_dot_49_51 (by decide +kernel)

theorem complete_dot_49_52 :
    (∑ k, IntegerResidualGenerated.H0.cnum 49 k * IntegerResidualGenerated.H0.cnum 52 k) = (-45535401894724) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 49 52
    fullFactorRow49 fullFactorRow52 full_factor_row49_query full_factor_row52_query).trans
    (by decide +kernel)

theorem full_entry_49_52 :
    IntegerResidualGenerated.H0.EntryIdentity 49 52 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 49 52
    (-87300526805747190) (-8757780442476) (-45535401894724)
    (full_gram_row49_query 52) (full_residual_row49_query 52)
    complete_dot_49_52 (by decide +kernel)

theorem complete_dot_49_53 :
    (∑ k, IntegerResidualGenerated.H0.cnum 49 k * IntegerResidualGenerated.H0.cnum 53 k) = (-45535403372079) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 49 53
    fullFactorRow49 fullFactorRow53 full_factor_row49_query full_factor_row53_query).trans
    (by decide +kernel)

theorem full_entry_49_53 :
    IntegerResidualGenerated.H0.EntryIdentity 49 53 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 49 53
    (-87300526805747190) (-5925393959121) (-45535403372079)
    (full_gram_row49_query 53) (full_residual_row49_query 53)
    complete_dot_49_53 (by decide +kernel)

theorem complete_dot_49_54 :
    (∑ k, IntegerResidualGenerated.H0.cnum 49 k * IntegerResidualGenerated.H0.cnum 54 k) = (-45535409206606) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 49 54
    fullFactorRow49 fullFactorRow54 full_factor_row49_query full_factor_row54_query).trans
    (by decide +kernel)

theorem full_entry_49_54 :
    IntegerResidualGenerated.H0.EntryIdentity 49 54 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 49 54
    (-87300526805747190) 5260567039806 (-45535409206606)
    (full_gram_row49_query 54) (full_residual_row49_query 54)
    complete_dot_49_54 (by decide +kernel)

theorem complete_dot_49_55 :
    (∑ k, IntegerResidualGenerated.H0.cnum 49 k * IntegerResidualGenerated.H0.cnum 55 k) = (-45535407445184) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 49 55
    fullFactorRow49 fullFactorRow55 full_factor_row49_query full_factor_row55_query).trans
    (by decide +kernel)

theorem full_entry_49_55 :
    IntegerResidualGenerated.H0.EntryIdentity 49 55 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 49 55
    (-87300526805747190) 1883567019984 (-45535407445184)
    (full_gram_row49_query 55) (full_residual_row49_query 55)
    complete_dot_49_55 (by decide +kernel)

theorem complete_dot_49_56 :
    (∑ k, IntegerResidualGenerated.H0.cnum 49 k * IntegerResidualGenerated.H0.cnum 56 k) = (-45535410648849) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 49 56
    fullFactorRow49 fullFactorRow56 full_factor_row49_query full_factor_row56_query).trans
    (by decide +kernel)

theorem full_entry_49_56 :
    IntegerResidualGenerated.H0.EntryIdentity 49 56 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 49 56
    (-87300526805747190) 8025636761649 (-45535410648849)
    (full_gram_row49_query 56) (full_residual_row49_query 56)
    complete_dot_49_56 (by decide +kernel)

theorem complete_dot_49_57 :
    (∑ k, IntegerResidualGenerated.H0.cnum 49 k * IntegerResidualGenerated.H0.cnum 57 k) = 18031322195306 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 49 57
    fullFactorRow49 fullFactorRow57 full_factor_row49_query full_factor_row57_query).trans
    (by decide +kernel)

theorem full_entry_49_57 :
    IntegerResidualGenerated.H0.EntryIdentity 49 57 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 49 57
    34569671460686817 2516523958494 18031322195306
    (full_gram_row49_query 57) (full_residual_row49_query 57)
    complete_dot_49_57 (by decide +kernel)

theorem complete_dot_49_58 :
    (∑ k, IntegerResidualGenerated.H0.cnum 49 k * IntegerResidualGenerated.H0.cnum 58 k) = 164242026840770 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 49 58
    fullFactorRow49 fullFactorRow58 full_factor_row49_query full_factor_row58_query).trans
    (by decide +kernel)

theorem full_entry_49_58 :
    IntegerResidualGenerated.H0.EntryIdentity 49 58 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 49 58
    314885014005015168 35903864083230 164242026840770
    (full_gram_row49_query 58) (full_residual_row49_query 58)
    complete_dot_49_58 (by decide +kernel)

theorem complete_dot_49_59 :
    (∑ k, IntegerResidualGenerated.H0.cnum 49 k * IntegerResidualGenerated.H0.cnum 59 k) = 345935817954645 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 49 59
    fullFactorRow49 fullFactorRow59 full_factor_row49_query full_factor_row59_query).trans
    (by decide +kernel)

theorem full_entry_49_59 :
    IntegerResidualGenerated.H0.EntryIdentity 49 59 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 49 59
    663228514322475860 18204012511355 345935817954645
    (full_gram_row49_query 59) (full_residual_row49_query 59)
    complete_dot_49_59 (by decide +kernel)

theorem complete_dot_49_60 :
    (∑ k, IntegerResidualGenerated.H0.cnum 49 k * IntegerResidualGenerated.H0.cnum 60 k) = 164242045026289 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 49 60
    fullFactorRow49 fullFactorRow60 full_factor_row49_query full_factor_row60_query).trans
    (by decide +kernel)

theorem full_entry_49_60 :
    IntegerResidualGenerated.H0.EntryIdentity 49 60 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 49 60
    314885014005015168 1038568870911 164242045026289
    (full_gram_row49_query 60) (full_residual_row49_query 60)
    complete_dot_49_60 (by decide +kernel)

theorem complete_dot_49_61 :
    (∑ k, IntegerResidualGenerated.H0.cnum 49 k * IntegerResidualGenerated.H0.cnum 61 k) = 984649959381 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 49 61
    fullFactorRow49 fullFactorRow61 full_factor_row49_query full_factor_row61_query).trans
    (by decide +kernel)

theorem full_entry_49_61 :
    IntegerResidualGenerated.H0.EntryIdentity 49 61 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 49 61
    1887770547152490 (-1339622722581) 984649959381
    (full_gram_row49_query 61) (full_residual_row49_query 61)
    complete_dot_49_61 (by decide +kernel)

theorem complete_dot_49_62 :
    (∑ k, IntegerResidualGenerated.H0.cnum 49 k * IntegerResidualGenerated.H0.cnum 62 k) = 984650540680 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 49 62
    fullFactorRow49 fullFactorRow62 full_factor_row49_query full_factor_row62_query).trans
    (by decide +kernel)

theorem full_entry_49_62 :
    IntegerResidualGenerated.H0.EntryIdentity 49 62 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 49 62
    1887770547152490 (-2454089746680) 984650540680
    (full_gram_row49_query 62) (full_residual_row49_query 62)
    complete_dot_49_62 (by decide +kernel)

theorem complete_dot_49_63 :
    (∑ k, IntegerResidualGenerated.H0.cnum 49 k * IntegerResidualGenerated.H0.cnum 63 k) = 984649063325 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 49 63
    fullFactorRow49 fullFactorRow63 full_factor_row49_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_49_63 :
    IntegerResidualGenerated.H0.EntryIdentity 49 63 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 49 63
    1887770547152490 378296736675 984649063325
    (full_gram_row49_query 63) (full_residual_row49_query 63)
    complete_dot_49_63 (by decide +kernel)

theorem complete_dot_49_64 :
    (∑ k, IntegerResidualGenerated.H0.cnum 49 k * IntegerResidualGenerated.H0.cnum 64 k) = 984643228798 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 49 64
    fullFactorRow49 fullFactorRow64 full_factor_row49_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_49_64 :
    IntegerResidualGenerated.H0.EntryIdentity 49 64 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 49 64
    1887770547152490 11564257735602 984643228798
    (full_gram_row49_query 64) (full_residual_row49_query 64)
    complete_dot_49_64 (by decide +kernel)

theorem complete_dot_49_65 :
    (∑ k, IntegerResidualGenerated.H0.cnum 49 k * IntegerResidualGenerated.H0.cnum 65 k) = 984644990220 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 49 65
    fullFactorRow49 factorRow65 full_factor_row49_query factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_49_65 :
    IntegerResidualGenerated.H0.EntryIdentity 49 65 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 49 65
    1887770547152490 8187257715780 984644990220
    (full_gram_row49_query 65) (full_residual_row49_query 65)
    complete_dot_49_65 (by decide +kernel)

theorem complete_dot_49_66 :
    (∑ k, IntegerResidualGenerated.H0.cnum 49 k * IntegerResidualGenerated.H0.cnum 66 k) = 984641786555 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 49 66
    fullFactorRow49 factorRow66 full_factor_row49_query factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_49_66 :
    IntegerResidualGenerated.H0.EntryIdentity 49 66 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 49 66
    1887770547152490 14329327457445 984641786555
    (full_gram_row49_query 66) (full_residual_row49_query 66)
    complete_dot_49_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_49_49 :
    (∑ k, IntegerResidualGenerated.K0.cnum 49 k * IntegerResidualGenerated.K0.cnum 49 k) = 159745036464679 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 49 49
    fullFactorRow49 fullFactorRow49 full_factor_row49_query full_factor_row49_query).trans
    (by decide +kernel)

theorem full_entry_49_49 :
    IntegerResidualGenerated.K0.EntryIdentity 49 49 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 49 49
    1160542665345899385 7219764194194487133 159745036464679
    (full_gram_row49_query 49) (full_residual_row49_query 49)
    complete_dot_49_49 (by decide +kernel)

theorem complete_dot_49_50 :
    (∑ k, IntegerResidualGenerated.K0.cnum 49 k * IntegerResidualGenerated.K0.cnum 50 k) = 90385137348101 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 49 50
    fullFactorRow49 fullFactorRow50 full_factor_row49_query full_factor_row50_query).trans
    (by decide +kernel)

theorem full_entry_49_50 :
    IntegerResidualGenerated.K0.EntryIdentity 49 50 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 49 50
    652560175251144105 1024032903927 90385137348101
    (full_gram_row49_query 50) (full_residual_row49_query 50)
    complete_dot_49_50 (by decide +kernel)

theorem complete_dot_49_51 :
    (∑ k, IntegerResidualGenerated.K0.cnum 49 k * IntegerResidualGenerated.K0.cnum 51 k) = 17551927191145 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 49 51
    fullFactorRow49 fullFactorRow51 full_factor_row49_query full_factor_row51_query).trans
    (by decide +kernel)

theorem full_entry_49_51 :
    IntegerResidualGenerated.K0.EntryIdentity 49 51 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 49 51
    126720950987036340 20954441829915 17551927191145
    (full_gram_row49_query 51) (full_residual_row49_query 51)
    complete_dot_49_51 (by decide +kernel)

theorem complete_dot_49_52 :
    (∑ k, IntegerResidualGenerated.K0.cnum 49 k * IntegerResidualGenerated.K0.cnum 52 k) = 17551930971040 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 49 52
    fullFactorRow49 fullFactorRow52 full_factor_row49_query full_factor_row52_query).trans
    (by decide +kernel)

theorem full_entry_49_52 :
    IntegerResidualGenerated.K0.EntryIdentity 49 52 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 49 52
    126720950987036340 (-6335542033920) 17551930971040
    (full_gram_row49_query 52) (full_residual_row49_query 52)
    complete_dot_49_52 (by decide +kernel)

theorem complete_dot_49_53 :
    (∑ k, IntegerResidualGenerated.K0.cnum 49 k * IntegerResidualGenerated.K0.cnum 53 k) = 17551929771366 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 49 53
    fullFactorRow49 fullFactorRow53 full_factor_row49_query full_factor_row53_query).trans
    (by decide +kernel)

theorem full_entry_49_53 :
    IntegerResidualGenerated.K0.EntryIdentity 49 53 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 49 53
    126720950987036340 2325831920082 17551929771366
    (full_gram_row49_query 53) (full_residual_row49_query 53)
    complete_dot_49_53 (by decide +kernel)

theorem complete_dot_49_54 :
    (∑ k, IntegerResidualGenerated.K0.cnum 49 k * IntegerResidualGenerated.K0.cnum 54 k) = 17551927244081 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 49 54
    fullFactorRow49 fullFactorRow54 full_factor_row49_query full_factor_row54_query).trans
    (by decide +kernel)

theorem full_entry_49_54 :
    IntegerResidualGenerated.K0.EntryIdentity 49 54 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 49 54
    126720950987036340 20572255926387 17551927244081
    (full_gram_row49_query 54) (full_residual_row49_query 54)
    complete_dot_49_54 (by decide +kernel)

theorem complete_dot_49_55 :
    (∑ k, IntegerResidualGenerated.K0.cnum 49 k * IntegerResidualGenerated.K0.cnum 55 k) = 17551922152182 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 49 55
    fullFactorRow49 fullFactorRow55 full_factor_row49_query full_factor_row55_query).trans
    (by decide +kernel)

theorem full_entry_49_55 :
    IntegerResidualGenerated.K0.EntryIdentity 49 55 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 49 55
    126720950987036340 57334610845314 17551922152182
    (full_gram_row49_query 55) (full_residual_row49_query 55)
    complete_dot_49_55 (by decide +kernel)

theorem complete_dot_49_56 :
    (∑ k, IntegerResidualGenerated.K0.cnum 49 k * IntegerResidualGenerated.K0.cnum 56 k) = 17551923407620 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 49 56
    fullFactorRow49 fullFactorRow56 full_factor_row49_query full_factor_row56_query).trans
    (by decide +kernel)

theorem full_entry_49_56 :
    IntegerResidualGenerated.K0.EntryIdentity 49 56 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 49 56
    126720950987036340 48270633469740 17551923407620
    (full_gram_row49_query 56) (full_residual_row49_query 56)
    complete_dot_49_56 (by decide +kernel)

theorem complete_dot_49_57 :
    (∑ k, IntegerResidualGenerated.K0.cnum 49 k * IntegerResidualGenerated.K0.cnum 57 k) = (-65128778783216) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 49 57
    fullFactorRow49 fullFactorRow57 full_factor_row49_query full_factor_row57_query).trans
    (by decide +kernel)

theorem full_entry_49_57 :
    IntegerResidualGenerated.K0.EntryIdentity 49 57 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 49 57
    (-470215009082123910) (-10500088180032) (-65128778783216)
    (full_gram_row49_query 57) (full_residual_row49_query 57)
    complete_dot_49_57 (by decide +kernel)

theorem complete_dot_49_58 :
    (∑ k, IntegerResidualGenerated.K0.cnum 49 k * IntegerResidualGenerated.K0.cnum 58 k) = 30028043454138 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 49 58
    fullFactorRow49 fullFactorRow58 full_factor_row49_query full_factor_row58_query).trans
    (by decide +kernel)

theorem full_entry_49_58 :
    IntegerResidualGenerated.K0.EntryIdentity 49 58 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 49 58
    216795638824744320 (-18548267950674) 30028043454138
    (full_gram_row49_query 58) (full_residual_row49_query 58)
    complete_dot_49_58 (by decide +kernel)

theorem complete_dot_49_59 :
    (∑ k, IntegerResidualGenerated.K0.cnum 49 k * IntegerResidualGenerated.K0.cnum 59 k) = 90385133677431 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 49 59
    fullFactorRow49 fullFactorRow59 full_factor_row49_query full_factor_row59_query).trans
    (by decide +kernel)

theorem full_entry_49_59 :
    IntegerResidualGenerated.K0.EntryIdentity 49 59 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 49 59
    652560175251144105 27525437061837 90385133677431
    (full_gram_row49_query 59) (full_residual_row49_query 59)
    complete_dot_49_59 (by decide +kernel)

theorem complete_dot_49_60 :
    (∑ k, IntegerResidualGenerated.K0.cnum 49 k * IntegerResidualGenerated.K0.cnum 60 k) = 30028037200618 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 49 60
    fullFactorRow49 fullFactorRow60 full_factor_row49_query full_factor_row60_query).trans
    (by decide +kernel)

theorem full_entry_49_60 :
    IntegerResidualGenerated.K0.EntryIdentity 49 60 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 49 60
    216795638824744320 26600726900286 30028037200618
    (full_gram_row49_query 60) (full_residual_row49_query 60)
    complete_dot_49_60 (by decide +kernel)

theorem complete_dot_49_61 :
    (∑ k, IntegerResidualGenerated.K0.cnum 49 k * IntegerResidualGenerated.K0.cnum 61 k) = 23843235028214 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 49 61
    fullFactorRow49 fullFactorRow61 full_factor_row49_query full_factor_row61_query).trans
    (by decide +kernel)

theorem full_entry_49_61 :
    IntegerResidualGenerated.K0.EntryIdentity 49 61 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 49 61
    172142765725633560 21236279884578 23843235028214
    (full_gram_row49_query 61) (full_residual_row49_query 61)
    complete_dot_49_61 (by decide +kernel)

theorem complete_dot_49_62 :
    (∑ k, IntegerResidualGenerated.K0.cnum 49 k * IntegerResidualGenerated.K0.cnum 62 k) = 23843238808109 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 49 62
    fullFactorRow49 fullFactorRow62 full_factor_row49_query full_factor_row62_query).trans
    (by decide +kernel)

theorem full_entry_49_62 :
    IntegerResidualGenerated.K0.EntryIdentity 49 62 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 49 62
    172142765725633560 (-6053703979257) 23843238808109
    (full_gram_row49_query 62) (full_residual_row49_query 62)
    complete_dot_49_62 (by decide +kernel)

theorem complete_dot_49_63 :
    (∑ k, IntegerResidualGenerated.K0.cnum 49 k * IntegerResidualGenerated.K0.cnum 63 k) = 23843237608435 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 49 63
    fullFactorRow49 fullFactorRow63 full_factor_row49_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_49_63 :
    IntegerResidualGenerated.K0.EntryIdentity 49 63 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 49 63
    172142765725633560 2607669974745 23843237608435
    (full_gram_row49_query 63) (full_residual_row49_query 63)
    complete_dot_49_63 (by decide +kernel)

theorem complete_dot_49_64 :
    (∑ k, IntegerResidualGenerated.K0.cnum 49 k * IntegerResidualGenerated.K0.cnum 64 k) = 23843235081150 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 49 64
    fullFactorRow49 fullFactorRow64 full_factor_row49_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_49_64 :
    IntegerResidualGenerated.K0.EntryIdentity 49 64 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 49 64
    172142765725633560 20854093981050 23843235081150
    (full_gram_row49_query 64) (full_residual_row49_query 64)
    complete_dot_49_64 (by decide +kernel)

theorem complete_dot_49_65 :
    (∑ k, IntegerResidualGenerated.K0.cnum 49 k * IntegerResidualGenerated.K0.cnum 65 k) = 23843229989251 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 49 65
    fullFactorRow49 fullFactorRow65 full_factor_row49_query full_factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_49_65 :
    IntegerResidualGenerated.K0.EntryIdentity 49 65 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 49 65
    172142765725633560 57616448899977 23843229989251
    (full_gram_row49_query 65) (full_residual_row49_query 65)
    complete_dot_49_65 (by decide +kernel)

theorem complete_dot_49_66 :
    (∑ k, IntegerResidualGenerated.K0.cnum 49 k * IntegerResidualGenerated.K0.cnum 66 k) = 23843231244689 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 49 66
    fullFactorRow49 fullFactorRow66 full_factor_row49_query full_factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_49_66 :
    IntegerResidualGenerated.K0.EntryIdentity 49 66 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 49 66
    172142765725633560 48552471524403 23843231244689
    (full_gram_row49_query 66) (full_residual_row49_query 66)
    complete_dot_49_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
