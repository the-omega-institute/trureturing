/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows48/Row52Part00
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows48/Row52Part00.PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.complete_dot_52_52
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Gram.Row52
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Residual.Row52
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow66
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Pilot
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row66

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_dot_52_52 :
    (∑ k, IntegerResidualGenerated.H0.cnum 52 k * IntegerResidualGenerated.H0.cnum 52 k) = 538254965136170 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 52 52
    fullFactorRow52 fullFactorRow52 full_factor_row52_query full_factor_row52_query).trans
    (by decide +kernel)

theorem full_entry_52_52 :
    IntegerResidualGenerated.H0.EntryIdentity 52 52 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 52 52
    1033860157683250755 1917200269220494830 538254965136170
    (full_gram_row52_query 52) (full_residual_row52_query 52)
    complete_dot_52_52 (by decide +kernel)

theorem complete_dot_52_53 :
    (∑ k, IntegerResidualGenerated.H0.cnum 52 k * IntegerResidualGenerated.H0.cnum 53 k) = 345935835534336 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 52 53
    fullFactorRow52 fullFactorRow53 full_factor_row52_query full_factor_row53_query).trans
    (by decide +kernel)

theorem full_entry_52_53 :
    IntegerResidualGenerated.H0.EntryIdentity 52 53 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 52 53
    663228514322475860 (-15499788653536) 345935835534336
    (full_gram_row52_query 53) (full_residual_row52_query 53)
    complete_dot_52_53 (by decide +kernel)

theorem complete_dot_52_54 :
    (∑ k, IntegerResidualGenerated.H0.cnum 52 k * IntegerResidualGenerated.H0.cnum 54 k) = (-45535411976831) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 52 54
    fullFactorRow52 fullFactorRow54 full_factor_row52_query full_factor_row54_query).trans
    (by decide +kernel)

theorem full_entry_52_54 :
    IntegerResidualGenerated.H0.EntryIdentity 52 54 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 52 54
    (-87300526805747190) 10571645180031 (-45535411976831)
    (full_gram_row52_query 54) (full_residual_row52_query 54)
    complete_dot_52_54 (by decide +kernel)

theorem complete_dot_52_55 :
    (∑ k, IntegerResidualGenerated.H0.cnum 52 k * IntegerResidualGenerated.H0.cnum 55 k) = (-45535408333223) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 52 55
    fullFactorRow52 fullFactorRow55 full_factor_row52_query full_factor_row55_query).trans
    (by decide +kernel)

theorem full_entry_52_55 :
    IntegerResidualGenerated.H0.EntryIdentity 52 55 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 52 55
    (-87300526805747190) 3586116278823 (-45535408333223)
    (full_gram_row52_query 55) (full_residual_row52_query 55)
    complete_dot_52_55 (by decide +kernel)

theorem complete_dot_52_56 :
    (∑ k, IntegerResidualGenerated.H0.cnum 52 k * IntegerResidualGenerated.H0.cnum 56 k) = (-45535399042203) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 52 56
    fullFactorRow52 fullFactorRow56 full_factor_row52_query full_factor_row56_query).trans
    (by decide +kernel)

theorem full_entry_52_56 :
    IntegerResidualGenerated.H0.EntryIdentity 52 56 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 52 56
    (-87300526805747190) (-14226636556197) (-45535399042203)
    (full_gram_row52_query 56) (full_residual_row52_query 56)
    complete_dot_52_56 (by decide +kernel)

theorem complete_dot_52_57 :
    (∑ k, IntegerResidualGenerated.H0.cnum 52 k * IntegerResidualGenerated.H0.cnum 57 k) = 18031325016317 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 52 57
    fullFactorRow52 fullFactorRow57 full_factor_row52_query full_factor_row57_query).trans
    (by decide +kernel)

theorem full_entry_52_57 :
    IntegerResidualGenerated.H0.EntryIdentity 52 57 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 52 57
    34569671460686817 (-2891921151717) 18031325016317
    (full_gram_row52_query 57) (full_residual_row52_query 57)
    complete_dot_52_57 (by decide +kernel)

theorem complete_dot_52_58 :
    (∑ k, IntegerResidualGenerated.H0.cnum 52 k * IntegerResidualGenerated.H0.cnum 58 k) = 984652408406 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 52 58
    fullFactorRow52 fullFactorRow58 full_factor_row52_query full_factor_row58_query).trans
    (by decide +kernel)

theorem full_entry_52_58 :
    IntegerResidualGenerated.H0.EntryIdentity 52 58 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 52 58
    1887770547152490 (-6034895901606) 984652408406
    (full_gram_row52_query 58) (full_residual_row52_query 58)
    complete_dot_52_58 (by decide +kernel)

theorem complete_dot_52_59 :
    (∑ k, IntegerResidualGenerated.H0.cnum 52 k * IntegerResidualGenerated.H0.cnum 59 k) = 984653716041 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 52 59
    fullFactorRow52 fullFactorRow59 full_factor_row52_query full_factor_row59_query).trans
    (by decide +kernel)

theorem full_entry_52_59 :
    IntegerResidualGenerated.H0.EntryIdentity 52 59 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 52 59
    1887770547152490 (-8541895031241) 984653716041
    (full_gram_row52_query 59) (full_residual_row52_query 59)
    complete_dot_52_59 (by decide +kernel)

theorem complete_dot_52_60 :
    (∑ k, IntegerResidualGenerated.H0.cnum 52 k * IntegerResidualGenerated.H0.cnum 60 k) = 984648894205 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 52 60
    fullFactorRow52 fullFactorRow60 full_factor_row52_query full_factor_row60_query).trans
    (by decide +kernel)

theorem full_entry_52_60 :
    IntegerResidualGenerated.H0.EntryIdentity 52 60 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 52 60
    1887770547152490 702533769795 984648894205
    (full_gram_row52_query 60) (full_residual_row52_query 60)
    complete_dot_52_60 (by decide +kernel)

theorem complete_dot_52_61 :
    (∑ k, IntegerResidualGenerated.H0.cnum 52 k * IntegerResidualGenerated.H0.cnum 61 k) = 164242057677813 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 52 61
    fullFactorRow52 fullFactorRow61 full_factor_row52_query full_factor_row61_query).trans
    (by decide +kernel)

theorem full_entry_52_61 :
    IntegerResidualGenerated.H0.EntryIdentity 52 61 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 52 61
    314885014005015168 (-23216945593413) 164242057677813
    (full_gram_row52_query 61) (full_residual_row52_query 61)
    complete_dot_52_61 (by decide +kernel)

theorem complete_dot_52_62 :
    (∑ k, IntegerResidualGenerated.H0.cnum 52 k * IntegerResidualGenerated.H0.cnum 62 k) = 345935836550774 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 52 62
    fullFactorRow52 fullFactorRow62 full_factor_row52_query full_factor_row62_query).trans
    (by decide +kernel)

theorem full_entry_52_62 :
    IntegerResidualGenerated.H0.EntryIdentity 52 62 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 52 62
    663228514322475860 (-17448504603574) 345935836550774
    (full_gram_row52_query 62) (full_residual_row52_query 62)
    complete_dot_52_62 (by decide +kernel)

theorem complete_dot_52_63 :
    (∑ k, IntegerResidualGenerated.H0.cnum 52 k * IntegerResidualGenerated.H0.cnum 63 k) = 164242061220367 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 52 63
    fullFactorRow52 fullFactorRow63 full_factor_row52_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_52_63 :
    IntegerResidualGenerated.H0.EntryIdentity 52 63 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 52 63
    314885014005015168 (-30008733664767) 164242061220367
    (full_gram_row52_query 63) (full_residual_row52_query 63)
    complete_dot_52_63 (by decide +kernel)

theorem complete_dot_52_64 :
    (∑ k, IntegerResidualGenerated.H0.cnum 52 k * IntegerResidualGenerated.H0.cnum 64 k) = 984644548936 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 52 64
    fullFactorRow52 fullFactorRow64 full_factor_row52_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_52_64 :
    IntegerResidualGenerated.H0.EntryIdentity 52 64 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 52 64
    1887770547152490 9033287841864 984644548936
    (full_gram_row52_query 64) (full_residual_row52_query 64)
    complete_dot_52_64 (by decide +kernel)

theorem complete_dot_52_65 :
    (∑ k, IntegerResidualGenerated.H0.cnum 52 k * IntegerResidualGenerated.H0.cnum 65 k) = 984648192544 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 52 65
    fullFactorRow52 factorRow65 full_factor_row52_query factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_52_65 :
    IntegerResidualGenerated.H0.EntryIdentity 52 65 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 52 65
    1887770547152490 2047758940656 984648192544
    (full_gram_row52_query 65) (full_residual_row52_query 65)
    complete_dot_52_65 (by decide +kernel)

theorem complete_dot_52_66 :
    (∑ k, IntegerResidualGenerated.H0.cnum 52 k * IntegerResidualGenerated.H0.cnum 66 k) = 984657483564 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 52 66
    fullFactorRow52 factorRow66 full_factor_row52_query factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_52_66 :
    IntegerResidualGenerated.H0.EntryIdentity 52 66 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 52 66
    1887770547152490 (-15764993894364) 984657483564
    (full_gram_row52_query 66) (full_residual_row52_query 66)
    complete_dot_52_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_52_52 :
    (∑ k, IntegerResidualGenerated.K0.cnum 52 k * IntegerResidualGenerated.K0.cnum 52 k) = 159745035360947 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 52 52
    fullFactorRow52 fullFactorRow52 full_factor_row52_query full_factor_row52_query).trans
    (by decide +kernel)

theorem full_entry_52_52 :
    IntegerResidualGenerated.K0.EntryIdentity 52 52 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 52 52
    1160542665345899385 7219772162888979969 159745035360947
    (full_gram_row52_query 52) (full_residual_row52_query 52)
    complete_dot_52_52 (by decide +kernel)

theorem complete_dot_52_53 :
    (∑ k, IntegerResidualGenerated.K0.cnum 52 k * IntegerResidualGenerated.K0.cnum 53 k) = 90385143165620 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 52 53
    fullFactorRow52 fullFactorRow53 full_factor_row52_query full_factor_row53_query).trans
    (by decide +kernel)

theorem full_entry_52_53 :
    IntegerResidualGenerated.K0.EntryIdentity 52 53 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 52 53
    652560175251144105 (-40977133699260) 90385143165620
    (full_gram_row52_query 53) (full_residual_row52_query 53)
    complete_dot_52_53 (by decide +kernel)

theorem complete_dot_52_54 :
    (∑ k, IntegerResidualGenerated.K0.cnum 52 k * IntegerResidualGenerated.K0.cnum 54 k) = 17551932639142 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 52 54
    fullFactorRow52 fullFactorRow54 full_factor_row52_query full_factor_row54_query).trans
    (by decide +kernel)

theorem full_entry_52_54 :
    IntegerResidualGenerated.K0.EntryIdentity 52 54 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 52 54
    126720950987036340 (-18378859814766) 17551932639142
    (full_gram_row52_query 54) (full_residual_row52_query 54)
    complete_dot_52_54 (by decide +kernel)

theorem complete_dot_52_55 :
    (∑ k, IntegerResidualGenerated.K0.cnum 52 k * IntegerResidualGenerated.K0.cnum 55 k) = 17551934823803 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 52 55
    fullFactorRow52 fullFactorRow55 full_factor_row52_query full_factor_row55_query).trans
    (by decide +kernel)

theorem full_entry_52_55 :
    IntegerResidualGenerated.K0.EntryIdentity 52 55 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 52 55
    126720950987036340 (-34151616316719) 17551934823803
    (full_gram_row52_query 55) (full_residual_row52_query 55)
    complete_dot_52_55 (by decide +kernel)

theorem complete_dot_52_56 :
    (∑ k, IntegerResidualGenerated.K0.cnum 52 k * IntegerResidualGenerated.K0.cnum 56 k) = 17551928741654 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 52 56
    fullFactorRow52 fullFactorRow56 full_factor_row52_query full_factor_row56_query).trans
    (by decide +kernel)

theorem full_entry_52_56 :
    IntegerResidualGenerated.K0.EntryIdentity 52 56 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 52 56
    126720950987036340 9760118815458 17551928741654
    (full_gram_row52_query 56) (full_residual_row52_query 56)
    complete_dot_52_56 (by decide +kernel)

theorem complete_dot_52_57 :
    (∑ k, IntegerResidualGenerated.K0.cnum 52 k * IntegerResidualGenerated.K0.cnum 57 k) = (-65128777581282) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 52 57
    fullFactorRow52 fullFactorRow57 full_factor_row52_query full_factor_row57_query).trans
    (by decide +kernel)

theorem full_entry_52_57 :
    IntegerResidualGenerated.K0.EntryIdentity 52 57 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 52 57
    (-470215009082123910) (-19177778821014) (-65128777581282)
    (full_gram_row52_query 57) (full_residual_row52_query 57)
    complete_dot_52_57 (by decide +kernel)

theorem complete_dot_52_58 :
    (∑ k, IntegerResidualGenerated.K0.cnum 52 k * IntegerResidualGenerated.K0.cnum 58 k) = 23843235035010 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 52 58
    fullFactorRow52 fullFactorRow58 full_factor_row52_query full_factor_row58_query).trans
    (by decide +kernel)

theorem full_entry_52_58 :
    IntegerResidualGenerated.K0.EntryIdentity 52 58 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 52 58
    172142765725633560 21187214307270 23843235035010
    (full_gram_row52_query 58) (full_residual_row52_query 58)
    complete_dot_52_58 (by decide +kernel)

theorem complete_dot_52_59 :
    (∑ k, IntegerResidualGenerated.K0.cnum 52 k * IntegerResidualGenerated.K0.cnum 59 k) = 23843239203888 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 52 59
    fullFactorRow52 fullFactorRow59 full_factor_row52_query full_factor_row59_query).trans
    (by decide +kernel)

theorem full_entry_52_59 :
    IntegerResidualGenerated.K0.EntryIdentity 52 59 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 52 59
    172142765725633560 (-8911138517424) 23843239203888
    (full_gram_row52_query 59) (full_residual_row52_query 59)
    complete_dot_52_59 (by decide +kernel)

theorem complete_dot_52_60 :
    (∑ k, IntegerResidualGenerated.K0.cnum 52 k * IntegerResidualGenerated.K0.cnum 60 k) = 23843239140329 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 52 60
    fullFactorRow52 fullFactorRow60 full_factor_row52_query full_factor_row60_query).trans
    (by decide +kernel)

theorem full_entry_52_60 :
    IntegerResidualGenerated.K0.EntryIdentity 52 60 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 52 60
    172142765725633560 (-8452256965317) 23843239140329
    (full_gram_row52_query 60) (full_residual_row52_query 60)
    complete_dot_52_60 (by decide +kernel)

theorem complete_dot_52_61 :
    (∑ k, IntegerResidualGenerated.K0.cnum 52 k * IntegerResidualGenerated.K0.cnum 61 k) = 30028044768166 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 52 61
    fullFactorRow52 fullFactorRow61 full_factor_row52_query full_factor_row61_query).trans
    (by decide +kernel)

theorem full_entry_52_61 :
    IntegerResidualGenerated.K0.EntryIdentity 52 61 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 52 61
    216795638824744320 (-28035251826318) 30028044768166
    (full_gram_row52_query 61) (full_residual_row52_query 61)
    complete_dot_52_61 (by decide +kernel)

theorem complete_dot_52_62 :
    (∑ k, IntegerResidualGenerated.K0.cnum 52 k * IntegerResidualGenerated.K0.cnum 62 k) = 90385132846819 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 52 62
    fullFactorRow52 fullFactorRow62 full_factor_row52_query full_factor_row62_query).trans
    (by decide +kernel)

theorem full_entry_52_62 :
    IntegerResidualGenerated.K0.EntryIdentity 52 62 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 52 62
    652560175251144105 33522267152913 90385132846819
    (full_gram_row52_query 62) (full_residual_row52_query 62)
    complete_dot_52_62 (by decide +kernel)

theorem complete_dot_52_63 :
    (∑ k, IntegerResidualGenerated.K0.cnum 52 k * IntegerResidualGenerated.K0.cnum 63 k) = 30028041949232 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 52 63
    fullFactorRow52 fullFactorRow63 full_factor_row52_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_52_63 :
    IntegerResidualGenerated.K0.EntryIdentity 52 63 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 52 63
    216795638824744320 (-7683188244336) 30028041949232
    (full_gram_row52_query 63) (full_residual_row52_query 63)
    complete_dot_52_63 (by decide +kernel)

theorem complete_dot_52_64 :
    (∑ k, IntegerResidualGenerated.K0.cnum 52 k * IntegerResidualGenerated.K0.cnum 64 k) = 23843234538542 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 52 64
    fullFactorRow52 fullFactorRow64 full_factor_row52_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_52_64 :
    IntegerResidualGenerated.K0.EntryIdentity 52 64 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 52 64
    172142765725633560 24771600569034 23843234538542
    (full_gram_row52_query 64) (full_residual_row52_query 64)
    complete_dot_52_64 (by decide +kernel)

theorem complete_dot_52_65 :
    (∑ k, IntegerResidualGenerated.K0.cnum 52 k * IntegerResidualGenerated.K0.cnum 65 k) = 23843236723203 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 52 65
    fullFactorRow52 fullFactorRow65 full_factor_row52_query full_factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_52_65 :
    IntegerResidualGenerated.K0.EntryIdentity 52 65 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 52 65
    172142765725633560 8998844067081 23843236723203
    (full_gram_row52_query 65) (full_residual_row52_query 65)
    complete_dot_52_65 (by decide +kernel)

theorem complete_dot_52_66 :
    (∑ k, IntegerResidualGenerated.K0.cnum 52 k * IntegerResidualGenerated.K0.cnum 66 k) = 23843230641054 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 52 66
    fullFactorRow52 fullFactorRow66 full_factor_row52_query full_factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_52_66 :
    IntegerResidualGenerated.K0.EntryIdentity 52 66 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 52 66
    172142765725633560 52910579199258 23843230641054
    (full_gram_row52_query 66) (full_residual_row52_query 66)
    complete_dot_52_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
