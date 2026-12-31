/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows48/Row51Part00
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows48/Row51Part00.PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.complete_dot_51_51
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Gram.Row51
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Residual.Row51
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow66
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Pilot
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row66

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_dot_51_51 :
    (∑ k, IntegerResidualGenerated.H0.cnum 51 k * IntegerResidualGenerated.H0.cnum 51 k) = 538254944431275 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 51 51
    fullFactorRow51 fullFactorRow51 full_factor_row51_query full_factor_row51_query).trans
    (by decide +kernel)

theorem full_entry_51_51 :
    IntegerResidualGenerated.H0.EntryIdentity 51 51 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 51 51
    1033860157683250755 1917239964665893725 538254944431275
    (full_gram_row51_query 51) (full_residual_row51_query 51)
    complete_dot_51_51 (by decide +kernel)

theorem complete_dot_51_52 :
    (∑ k, IntegerResidualGenerated.H0.cnum 51 k * IntegerResidualGenerated.H0.cnum 52 k) = 345935828472014 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 51 52
    fullFactorRow51 fullFactorRow52 full_factor_row51_query full_factor_row52_query).trans
    (by decide +kernel)

theorem full_entry_51_52 :
    IntegerResidualGenerated.H0.EntryIdentity 51 52 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 51 52
    663228514322475860 (-1959897852814) 345935828472014
    (full_gram_row51_query 52) (full_residual_row51_query 52)
    complete_dot_51_52 (by decide +kernel)

theorem complete_dot_51_53 :
    (∑ k, IntegerResidualGenerated.H0.cnum 51 k * IntegerResidualGenerated.H0.cnum 53 k) = 345935825802131 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 51 53
    fullFactorRow51 fullFactorRow53 full_factor_row51_query full_factor_row53_query).trans
    (by decide +kernel)

theorem full_entry_51_53 :
    IntegerResidualGenerated.H0.EntryIdentity 51 53 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 51 53
    663228514322475860 3158804504669 345935825802131
    (full_gram_row51_query 53) (full_residual_row51_query 53)
    complete_dot_51_53 (by decide +kernel)

theorem complete_dot_51_54 :
    (∑ k, IntegerResidualGenerated.H0.cnum 51 k * IntegerResidualGenerated.H0.cnum 54 k) = (-45535400625926) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 51 54
    fullFactorRow51 fullFactorRow54 full_factor_row51_query full_factor_row54_query).trans
    (by decide +kernel)

theorem full_entry_51_54 :
    IntegerResidualGenerated.H0.EntryIdentity 51 54 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 51 54
    (-87300526805747190) (-11190321236874) (-45535400625926)
    (full_gram_row51_query 54) (full_residual_row51_query 54)
    complete_dot_51_54 (by decide +kernel)

theorem complete_dot_51_55 :
    (∑ k, IntegerResidualGenerated.H0.cnum 51 k * IntegerResidualGenerated.H0.cnum 55 k) = (-45535409009667) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 51 55
    fullFactorRow51 fullFactorRow55 full_factor_row51_query full_factor_row55_query).trans
    (by decide +kernel)

theorem full_entry_51_55 :
    IntegerResidualGenerated.H0.EntryIdentity 51 55 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 51 55
    (-87300526805747190) 4882995392067 (-45535409009667)
    (full_gram_row51_query 55) (full_residual_row51_query 55)
    complete_dot_51_55 (by decide +kernel)

theorem complete_dot_51_56 :
    (∑ k, IntegerResidualGenerated.H0.cnum 51 k * IntegerResidualGenerated.H0.cnum 56 k) = (-45535408462387) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 51 56
    fullFactorRow51 fullFactorRow56 full_factor_row51_query full_factor_row56_query).trans
    (by decide +kernel)

theorem full_entry_51_56 :
    IntegerResidualGenerated.H0.EntryIdentity 51 56 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 51 56
    (-87300526805747190) 3833749628787 (-45535408462387)
    (full_gram_row51_query 56) (full_residual_row51_query 56)
    complete_dot_51_56 (by decide +kernel)

theorem complete_dot_51_57 :
    (∑ k, IntegerResidualGenerated.H0.cnum 51 k * IntegerResidualGenerated.H0.cnum 57 k) = 18031321486754 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 51 57
    fullFactorRow51 fullFactorRow57 full_factor_row51_query full_factor_row57_query).trans
    (by decide +kernel)

theorem full_entry_51_57 :
    IntegerResidualGenerated.H0.EntryIdentity 51 57 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 51 57
    34569671460686817 3874960561446 18031321486754
    (full_gram_row51_query 57) (full_residual_row51_query 57)
    complete_dot_51_57 (by decide +kernel)

theorem complete_dot_51_58 :
    (∑ k, IntegerResidualGenerated.H0.cnum 51 k * IntegerResidualGenerated.H0.cnum 58 k) = 984647853701 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 51 58
    fullFactorRow51 fullFactorRow58 full_factor_row51_query full_factor_row58_query).trans
    (by decide +kernel)

theorem full_entry_51_58 :
    IntegerResidualGenerated.H0.EntryIdentity 51 58 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 51 58
    1887770547152490 2697389079099 984647853701
    (full_gram_row51_query 58) (full_residual_row51_query 58)
    complete_dot_51_58 (by decide +kernel)

theorem complete_dot_51_59 :
    (∑ k, IntegerResidualGenerated.H0.cnum 51 k * IntegerResidualGenerated.H0.cnum 59 k) = 984654477942 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 51 59
    fullFactorRow51 fullFactorRow59 full_factor_row51_query full_factor_row59_query).trans
    (by decide +kernel)

theorem full_entry_51_59 :
    IntegerResidualGenerated.H0.EntryIdentity 51 59 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 51 59
    1887770547152490 (-10002612390342) 984654477942
    (full_gram_row51_query 59) (full_residual_row51_query 59)
    complete_dot_51_59 (by decide +kernel)

theorem complete_dot_51_60 :
    (∑ k, IntegerResidualGenerated.H0.cnum 51 k * IntegerResidualGenerated.H0.cnum 60 k) = 984646394017 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 51 60
    fullFactorRow51 fullFactorRow60 full_factor_row51_query full_factor_row60_query).trans
    (by decide +kernel)

theorem full_entry_51_60 :
    IntegerResidualGenerated.H0.EntryIdentity 51 60 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 51 60
    1887770547152490 5495896703583 984646394017
    (full_gram_row51_query 60) (full_residual_row51_query 60)
    complete_dot_51_60 (by decide +kernel)

theorem complete_dot_51_61 :
    (∑ k, IntegerResidualGenerated.H0.cnum 51 k * IntegerResidualGenerated.H0.cnum 61 k) = 345935827566415 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 51 61
    fullFactorRow51 fullFactorRow61 full_factor_row51_query full_factor_row61_query).trans
    (by decide +kernel)

theorem full_entry_51_61 :
    IntegerResidualGenerated.H0.EntryIdentity 51 61 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 51 61
    663228514322475860 (-223682544415) 345935827566415
    (full_gram_row51_query 61) (full_residual_row51_query 61)
    complete_dot_51_61 (by decide +kernel)

theorem complete_dot_51_62 :
    (∑ k, IntegerResidualGenerated.H0.cnum 51 k * IntegerResidualGenerated.H0.cnum 62 k) = 164242057916898 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 51 62
    fullFactorRow51 fullFactorRow62 full_factor_row51_query full_factor_row62_query).trans
    (by decide +kernel)

theorem full_entry_51_62 :
    IntegerResidualGenerated.H0.EntryIdentity 51 62 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 51 62
    314885014005015168 (-23675319594498) 164242057916898
    (full_gram_row51_query 62) (full_residual_row51_query 62)
    complete_dot_51_62 (by decide +kernel)

theorem complete_dot_51_63 :
    (∑ k, IntegerResidualGenerated.H0.cnum 51 k * IntegerResidualGenerated.H0.cnum 63 k) = 164242055247015 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 51 63
    fullFactorRow51 fullFactorRow63 full_factor_row51_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_51_63 :
    IntegerResidualGenerated.H0.EntryIdentity 51 63 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 51 63
    314885014005015168 (-18556617237015) 164242055247015
    (full_gram_row51_query 63) (full_residual_row51_query 63)
    complete_dot_51_63 (by decide +kernel)

theorem complete_dot_51_64 :
    (∑ k, IntegerResidualGenerated.H0.cnum 51 k * IntegerResidualGenerated.H0.cnum 64 k) = 984652918634 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 51 64
    fullFactorRow51 fullFactorRow64 full_factor_row51_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_51_64 :
    IntegerResidualGenerated.H0.EntryIdentity 51 64 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 51 64
    1887770547152490 (-7013105533434) 984652918634
    (full_gram_row51_query 64) (full_residual_row51_query 64)
    complete_dot_51_64 (by decide +kernel)

theorem complete_dot_51_65 :
    (∑ k, IntegerResidualGenerated.H0.cnum 51 k * IntegerResidualGenerated.H0.cnum 65 k) = 984644534893 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 51 65
    fullFactorRow51 factorRow65 full_factor_row51_query factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_51_65 :
    IntegerResidualGenerated.H0.EntryIdentity 51 65 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 51 65
    1887770547152490 9060211095507 984644534893
    (full_gram_row51_query 65) (full_residual_row51_query 65)
    complete_dot_51_65 (by decide +kernel)

theorem complete_dot_51_66 :
    (∑ k, IntegerResidualGenerated.H0.cnum 51 k * IntegerResidualGenerated.H0.cnum 66 k) = 984645082173 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 51 66
    fullFactorRow51 factorRow66 full_factor_row51_query factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_51_66 :
    IntegerResidualGenerated.H0.EntryIdentity 51 66 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 51 66
    1887770547152490 8010965332227 984645082173
    (full_gram_row51_query 66) (full_residual_row51_query 66)
    complete_dot_51_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_51_51 :
    (∑ k, IntegerResidualGenerated.K0.cnum 51 k * IntegerResidualGenerated.K0.cnum 51 k) = 159745041075915 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 51 51
    fullFactorRow51 fullFactorRow51 full_factor_row51_query full_factor_row51_query).trans
    (by decide +kernel)

theorem full_entry_51_51 :
    IntegerResidualGenerated.K0.EntryIdentity 51 51 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 51 51
    1160542665345899385 7219730902117317705 159745041075915
    (full_gram_row51_query 51) (full_residual_row51_query 51)
    complete_dot_51_51 (by decide +kernel)

theorem complete_dot_51_52 :
    (∑ k, IntegerResidualGenerated.K0.cnum 51 k * IntegerResidualGenerated.K0.cnum 52 k) = 90385141240356 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 51 52
    fullFactorRow51 fullFactorRow52 full_factor_row51_query full_factor_row52_query).trans
    (by decide +kernel)

theorem full_entry_51_52 :
    IntegerResidualGenerated.K0.EntryIdentity 51 52 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 51 52
    652560175251144105 (-27077164654188) 90385141240356
    (full_gram_row51_query 52) (full_residual_row51_query 52)
    complete_dot_51_52 (by decide +kernel)

theorem complete_dot_51_53 :
    (∑ k, IntegerResidualGenerated.K0.cnum 51 k * IntegerResidualGenerated.K0.cnum 53 k) = 90385143200235 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 51 53
    fullFactorRow51 fullFactorRow53 full_factor_row51_query full_factor_row53_query).trans
    (by decide +kernel)

theorem full_entry_51_53 :
    IntegerResidualGenerated.K0.EntryIdentity 51 53 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 51 53
    652560175251144105 (-41227046141655) 90385143200235
    (full_gram_row51_query 53) (full_residual_row51_query 53)
    complete_dot_51_53 (by decide +kernel)

theorem complete_dot_51_54 :
    (∑ k, IntegerResidualGenerated.K0.cnum 51 k * IntegerResidualGenerated.K0.cnum 54 k) = 17551928742163 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 51 54
    fullFactorRow51 fullFactorRow54 full_factor_row51_query full_factor_row54_query).trans
    (by decide +kernel)

theorem full_entry_51_54 :
    IntegerResidualGenerated.K0.EntryIdentity 51 54 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 51 54
    126720950987036340 9756443951001 17551928742163
    (full_gram_row51_query 54) (full_residual_row51_query 54)
    complete_dot_51_54 (by decide +kernel)

theorem complete_dot_51_55 :
    (∑ k, IntegerResidualGenerated.K0.cnum 51 k * IntegerResidualGenerated.K0.cnum 55 k) = 17551931568626 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 51 55
    fullFactorRow51 fullFactorRow55 full_factor_row51_query full_factor_row55_query).trans
    (by decide +kernel)

theorem full_entry_51_55 :
    IntegerResidualGenerated.K0.EntryIdentity 51 55 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 51 55
    126720950987036340 (-10649977301898) 17551931568626
    (full_gram_row51_query 55) (full_residual_row51_query 55)
    complete_dot_51_55 (by decide +kernel)

theorem complete_dot_51_56 :
    (∑ k, IntegerResidualGenerated.K0.cnum 51 k * IntegerResidualGenerated.K0.cnum 56 k) = 17551927771216 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 51 56
    fullFactorRow51 fullFactorRow56 full_factor_row51_query full_factor_row56_query).trans
    (by decide +kernel)

theorem full_entry_51_56 :
    IntegerResidualGenerated.K0.EntryIdentity 51 56 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 51 56
    126720950987036340 16766460886032 17551927771216
    (full_gram_row51_query 56) (full_residual_row51_query 56)
    complete_dot_51_56 (by decide +kernel)

theorem complete_dot_51_57 :
    (∑ k, IntegerResidualGenerated.K0.cnum 51 k * IntegerResidualGenerated.K0.cnum 57 k) = (-65128776883348) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 51 57
    fullFactorRow51 fullFactorRow57 full_factor_row51_query full_factor_row57_query).trans
    (by decide +kernel)

theorem full_entry_51_57 :
    IntegerResidualGenerated.K0.EntryIdentity 51 57 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 51 57
    (-470215009082123910) (-24216703869996) (-65128776883348)
    (full_gram_row51_query 57) (full_residual_row51_query 57)
    complete_dot_51_57 (by decide +kernel)

theorem complete_dot_51_58 :
    (∑ k, IntegerResidualGenerated.K0.cnum 51 k * IntegerResidualGenerated.K0.cnum 58 k) = 23843236311191 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 51 58
    fullFactorRow51 fullFactorRow58 full_factor_row51_query full_factor_row58_query).trans
    (by decide +kernel)

theorem full_entry_51_58 :
    IntegerResidualGenerated.K0.EntryIdentity 51 58 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 51 58
    172142765725633560 11973477180357 23843236311191
    (full_gram_row51_query 58) (full_residual_row51_query 58)
    complete_dot_51_58 (by decide +kernel)

theorem complete_dot_51_59 :
    (∑ k, IntegerResidualGenerated.K0.cnum 51 k * IntegerResidualGenerated.K0.cnum 59 k) = 23843237641686 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 51 59
    fullFactorRow51 fullFactorRow59 full_factor_row51_query full_factor_row59_query).trans
    (by decide +kernel)

theorem full_entry_51_59 :
    IntegerResidualGenerated.K0.EntryIdentity 51 59 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 51 59
    172142765725633560 2367605302722 23843237641686
    (full_gram_row51_query 59) (full_residual_row51_query 59)
    complete_dot_51_59 (by decide +kernel)

theorem complete_dot_51_60 :
    (∑ k, IntegerResidualGenerated.K0.cnum 51 k * IntegerResidualGenerated.K0.cnum 60 k) = 23843238378448 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 51 60
    fullFactorRow51 fullFactorRow60 full_factor_row51_query full_factor_row60_query).trans
    (by decide +kernel)

theorem full_entry_51_60 :
    IntegerResidualGenerated.K0.EntryIdentity 51 60 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 51 60
    172142765725633560 (-2951649092304) 23843238378448
    (full_gram_row51_query 60) (full_residual_row51_query 60)
    complete_dot_51_60 (by decide +kernel)

theorem complete_dot_51_61 :
    (∑ k, IntegerResidualGenerated.K0.cnum 51 k * IntegerResidualGenerated.K0.cnum 61 k) = 90385143392174 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 51 61
    fullFactorRow51 fullFactorRow61 full_factor_row51_query full_factor_row61_query).trans
    (by decide +kernel)

theorem full_entry_51_61 :
    IntegerResidualGenerated.K0.EntryIdentity 51 61 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 51 61
    652560175251144105 (-42612802151502) 90385143392174
    (full_gram_row51_query 61) (full_residual_row51_query 61)
    complete_dot_51_61 (by decide +kernel)

theorem complete_dot_51_62 :
    (∑ k, IntegerResidualGenerated.K0.cnum 51 k * IntegerResidualGenerated.K0.cnum 62 k) = 30028041342837 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 51 62
    fullFactorRow51 fullFactorRow62 full_factor_row51_query full_factor_row62_query).trans
    (by decide +kernel)

theorem full_entry_51_62 :
    IntegerResidualGenerated.K0.EntryIdentity 51 62 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 51 62
    216795638824744320 (-3305153996001) 30028041342837
    (full_gram_row51_query 62) (full_residual_row51_query 62)
    complete_dot_51_62 (by decide +kernel)

theorem complete_dot_51_63 :
    (∑ k, IntegerResidualGenerated.K0.cnum 51 k * IntegerResidualGenerated.K0.cnum 63 k) = 30028043302716 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 51 63
    fullFactorRow51 fullFactorRow63 full_factor_row51_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_51_63 :
    IntegerResidualGenerated.K0.EntryIdentity 51 63 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 51 63
    216795638824744320 (-17455035483468) 30028043302716
    (full_gram_row51_query 63) (full_residual_row51_query 63)
    complete_dot_51_63 (by decide +kernel)

theorem complete_dot_51_64 :
    (∑ k, IntegerResidualGenerated.K0.cnum 51 k * IntegerResidualGenerated.K0.cnum 64 k) = 23843229749138 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 51 64
    fullFactorRow51 fullFactorRow64 full_factor_row51_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_51_64 :
    IntegerResidualGenerated.K0.EntryIdentity 51 64 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 51 64
    172142765725633560 59350010254326 23843229749138
    (full_gram_row51_query 64) (full_residual_row51_query 64)
    complete_dot_51_64 (by decide +kernel)

theorem complete_dot_51_65 :
    (∑ k, IntegerResidualGenerated.K0.cnum 51 k * IntegerResidualGenerated.K0.cnum 65 k) = 23843232575601 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 51 65
    fullFactorRow51 fullFactorRow65 full_factor_row51_query full_factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_51_65 :
    IntegerResidualGenerated.K0.EntryIdentity 51 65 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 51 65
    172142765725633560 38943589001427 23843232575601
    (full_gram_row51_query 65) (full_residual_row51_query 65)
    complete_dot_51_65 (by decide +kernel)

theorem complete_dot_51_66 :
    (∑ k, IntegerResidualGenerated.K0.cnum 51 k * IntegerResidualGenerated.K0.cnum 66 k) = 23843228778191 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 51 66
    fullFactorRow51 fullFactorRow66 full_factor_row51_query full_factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_51_66 :
    IntegerResidualGenerated.K0.EntryIdentity 51 66 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 51 66
    172142765725633560 66360027189357 23843228778191
    (full_gram_row51_query 66) (full_residual_row51_query 66)
    complete_dot_51_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
