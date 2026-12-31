/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows24/Row24Part01
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows24/Row24Part01.PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.complete_dot_24_48
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row24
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Gram.Row24
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Residual.Row24
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow66
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Pilot
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row66

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_dot_24_48 :
    (∑ k, IntegerResidualGenerated.H0.cnum 24 k * IntegerResidualGenerated.H0.cnum 48 k) = (-45535401481756) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 24 48
    fullFactorRow24 fullFactorRow48 full_factor_row24_query full_factor_row48_query).trans
    (by decide +kernel)

theorem full_entry_24_48 :
    IntegerResidualGenerated.H0.EntryIdentity 24 48 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 24 48
    (-87300526805747190) (-9549523105044) (-45535401481756)
    (full_gram_row24_query 48) (full_residual_row24_query 48)
    complete_dot_24_48 (by decide +kernel)

theorem complete_dot_24_49 :
    (∑ k, IntegerResidualGenerated.H0.cnum 24 k * IntegerResidualGenerated.H0.cnum 49 k) = 984653710897 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 24 49
    fullFactorRow24 fullFactorRow49 full_factor_row24_query full_factor_row49_query).trans
    (by decide +kernel)

theorem full_entry_24_49 :
    IntegerResidualGenerated.H0.EntryIdentity 24 49 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 24 49
    1887770547152490 (-8532032949297) 984653710897
    (full_gram_row24_query 49) (full_residual_row24_query 49)
    complete_dot_24_49 (by decide +kernel)

theorem complete_dot_24_50 :
    (∑ k, IntegerResidualGenerated.H0.cnum 24 k * IntegerResidualGenerated.H0.cnum 50 k) = 984659886759 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 24 50
    fullFactorRow24 fullFactorRow50 full_factor_row24_query full_factor_row50_query).trans
    (by decide +kernel)

theorem full_entry_24_50 :
    IntegerResidualGenerated.H0.EntryIdentity 24 50 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 24 50
    1887770547152490 (-20372401751559) 984659886759
    (full_gram_row24_query 50) (full_residual_row24_query 50)
    complete_dot_24_50 (by decide +kernel)

theorem complete_dot_24_51 :
    (∑ k, IntegerResidualGenerated.H0.cnum 24 k * IntegerResidualGenerated.H0.cnum 51 k) = (-78723909331437) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 24 51
    fullFactorRow24 fullFactorRow51 full_factor_row24_query full_factor_row51_query).trans
    (by decide +kernel)

theorem full_entry_24_51 :
    IntegerResidualGenerated.H0.EntryIdentity 24 51 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 24 51
    (-150929568841545780) (-11147405432163) (-78723909331437)
    (full_gram_row24_query 51) (full_residual_row24_query 51)
    complete_dot_24_51 (by decide +kernel)

theorem complete_dot_24_52 :
    (∑ k, IntegerResidualGenerated.H0.cnum 24 k * IntegerResidualGenerated.H0.cnum 52 k) = (-78723907628536) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 24 52
    fullFactorRow24 fullFactorRow52 full_factor_row24_query full_factor_row52_query).trans
    (by decide +kernel)

theorem full_entry_24_52 :
    IntegerResidualGenerated.H0.EntryIdentity 24 52 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 24 52
    (-150929568841545780) (-14412208932264) (-78723907628536)
    (full_gram_row24_query 52) (full_residual_row24_query 52)
    complete_dot_24_52 (by decide +kernel)

theorem complete_dot_24_53 :
    (∑ k, IntegerResidualGenerated.H0.cnum 24 k * IntegerResidualGenerated.H0.cnum 53 k) = (-78723908149125) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 24 53
    fullFactorRow24 fullFactorRow53 full_factor_row24_query full_factor_row53_query).trans
    (by decide +kernel)

theorem full_entry_24_53 :
    IntegerResidualGenerated.H0.EntryIdentity 24 53 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 24 53
    (-150929568841545780) (-13414135180875) (-78723908149125)
    (full_gram_row24_query 53) (full_residual_row24_query 53)
    complete_dot_24_53 (by decide +kernel)

theorem complete_dot_24_54 :
    (∑ k, IntegerResidualGenerated.H0.cnum 24 k * IntegerResidualGenerated.H0.cnum 54 k) = 984645452466 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 24 54
    fullFactorRow24 fullFactorRow54 full_factor_row24_query full_factor_row54_query).trans
    (by decide +kernel)

theorem full_entry_24_54 :
    IntegerResidualGenerated.H0.EntryIdentity 24 54 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 24 54
    1887770547152490 7301039222334 984645452466
    (full_gram_row24_query 54) (full_residual_row24_query 54)
    complete_dot_24_54 (by decide +kernel)

theorem complete_dot_24_55 :
    (∑ k, IntegerResidualGenerated.H0.cnum 24 k * IntegerResidualGenerated.H0.cnum 55 k) = (-45535393376138) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 24 55
    fullFactorRow24 fullFactorRow55 full_factor_row24_query full_factor_row55_query).trans
    (by decide +kernel)

theorem full_entry_24_55 :
    IntegerResidualGenerated.H0.EntryIdentity 24 55 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 24 55
    (-87300526805747190) (-25089622040262) (-45535393376138)
    (full_gram_row24_query 55) (full_residual_row24_query 55)
    complete_dot_24_55 (by decide +kernel)

theorem complete_dot_24_56 :
    (∑ k, IntegerResidualGenerated.H0.cnum 24 k * IntegerResidualGenerated.H0.cnum 56 k) = 984653388214 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 24 56
    fullFactorRow24 fullFactorRow56 full_factor_row24_query full_factor_row56_query).trans
    (by decide +kernel)

theorem full_entry_24_56 :
    IntegerResidualGenerated.H0.EntryIdentity 24 56 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 24 56
    1887770547152490 (-7913384779014) 984653388214
    (full_gram_row24_query 56) (full_residual_row24_query 56)
    complete_dot_24_56 (by decide +kernel)

theorem complete_dot_24_57 :
    (∑ k, IntegerResidualGenerated.H0.cnum 24 k * IntegerResidualGenerated.H0.cnum 57 k) = (-94683518695096) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 24 57
    fullFactorRow24 fullFactorRow57 full_factor_row24_query full_factor_row57_query).trans
    (by decide +kernel)

theorem full_entry_24_57 :
    IntegerResidualGenerated.H0.EntryIdentity 24 57 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 24 57
    (-181527332438635040) 4287121706296 (-94683518695096)
    (full_gram_row24_query 57) (full_residual_row24_query 57)
    complete_dot_24_57 (by decide +kernel)

theorem complete_dot_24_58 :
    (∑ k, IntegerResidualGenerated.H0.cnum 24 k * IntegerResidualGenerated.H0.cnum 58 k) = (-45535401481756) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 24 58
    fullFactorRow24 fullFactorRow58 full_factor_row24_query full_factor_row58_query).trans
    (by decide +kernel)

theorem full_entry_24_58 :
    IntegerResidualGenerated.H0.EntryIdentity 24 58 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 24 58
    (-87300526805747190) (-9549523105044) (-45535401481756)
    (full_gram_row24_query 58) (full_residual_row24_query 58)
    complete_dot_24_58 (by decide +kernel)

theorem complete_dot_24_59 :
    (∑ k, IntegerResidualGenerated.H0.cnum 24 k * IntegerResidualGenerated.H0.cnum 59 k) = 984653710897 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 24 59
    fullFactorRow24 fullFactorRow59 full_factor_row24_query full_factor_row59_query).trans
    (by decide +kernel)

theorem full_entry_24_59 :
    IntegerResidualGenerated.H0.EntryIdentity 24 59 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 24 59
    1887770547152490 (-8532032949297) 984653710897
    (full_gram_row24_query 59) (full_residual_row24_query 59)
    complete_dot_24_59 (by decide +kernel)

theorem complete_dot_24_60 :
    (∑ k, IntegerResidualGenerated.H0.cnum 24 k * IntegerResidualGenerated.H0.cnum 60 k) = 984659886759 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 24 60
    fullFactorRow24 fullFactorRow60 full_factor_row24_query full_factor_row60_query).trans
    (by decide +kernel)

theorem full_entry_24_60 :
    IntegerResidualGenerated.H0.EntryIdentity 24 60 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 24 60
    1887770547152490 (-20372401751559) 984659886759
    (full_gram_row24_query 60) (full_residual_row24_query 60)
    complete_dot_24_60 (by decide +kernel)

theorem complete_dot_24_61 :
    (∑ k, IntegerResidualGenerated.H0.cnum 24 k * IntegerResidualGenerated.H0.cnum 61 k) = (-78723909331437) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 24 61
    fullFactorRow24 fullFactorRow61 full_factor_row24_query full_factor_row61_query).trans
    (by decide +kernel)

theorem full_entry_24_61 :
    IntegerResidualGenerated.H0.EntryIdentity 24 61 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 24 61
    (-150929568841545780) (-11147405432163) (-78723909331437)
    (full_gram_row24_query 61) (full_residual_row24_query 61)
    complete_dot_24_61 (by decide +kernel)

theorem complete_dot_24_62 :
    (∑ k, IntegerResidualGenerated.H0.cnum 24 k * IntegerResidualGenerated.H0.cnum 62 k) = (-78723907628536) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 24 62
    fullFactorRow24 fullFactorRow62 full_factor_row24_query full_factor_row62_query).trans
    (by decide +kernel)

theorem full_entry_24_62 :
    IntegerResidualGenerated.H0.EntryIdentity 24 62 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 24 62
    (-150929568841545780) (-14412208932264) (-78723907628536)
    (full_gram_row24_query 62) (full_residual_row24_query 62)
    complete_dot_24_62 (by decide +kernel)

theorem complete_dot_24_63 :
    (∑ k, IntegerResidualGenerated.H0.cnum 24 k * IntegerResidualGenerated.H0.cnum 63 k) = (-78723908149125) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 24 63
    fullFactorRow24 fullFactorRow63 full_factor_row24_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_24_63 :
    IntegerResidualGenerated.H0.EntryIdentity 24 63 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 24 63
    (-150929568841545780) (-13414135180875) (-78723908149125)
    (full_gram_row24_query 63) (full_residual_row24_query 63)
    complete_dot_24_63 (by decide +kernel)

theorem complete_dot_24_64 :
    (∑ k, IntegerResidualGenerated.H0.cnum 24 k * IntegerResidualGenerated.H0.cnum 64 k) = 984645452466 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 24 64
    fullFactorRow24 fullFactorRow64 full_factor_row24_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_24_64 :
    IntegerResidualGenerated.H0.EntryIdentity 24 64 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 24 64
    1887770547152490 7301039222334 984645452466
    (full_gram_row24_query 64) (full_residual_row24_query 64)
    complete_dot_24_64 (by decide +kernel)

theorem complete_dot_24_65 :
    (∑ k, IntegerResidualGenerated.H0.cnum 24 k * IntegerResidualGenerated.H0.cnum 65 k) = (-45535393376138) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 24 65
    fullFactorRow24 factorRow65 full_factor_row24_query factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_24_65 :
    IntegerResidualGenerated.H0.EntryIdentity 24 65 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 24 65
    (-87300526805747190) (-25089622040262) (-45535393376138)
    (full_gram_row24_query 65) (full_residual_row24_query 65)
    complete_dot_24_65 (by decide +kernel)

theorem complete_dot_24_66 :
    (∑ k, IntegerResidualGenerated.H0.cnum 24 k * IntegerResidualGenerated.H0.cnum 66 k) = 984653388214 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 24 66
    fullFactorRow24 factorRow66 full_factor_row24_query factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_24_66 :
    IntegerResidualGenerated.H0.EntryIdentity 24 66 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 24 66
    1887770547152490 (-7913384779014) 984653388214
    (full_gram_row24_query 66) (full_residual_row24_query 66)
    complete_dot_24_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_24_48 :
    (∑ k, IntegerResidualGenerated.K0.cnum 24 k * IntegerResidualGenerated.K0.cnum 48 k) = 17551928433116 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 24 48
    fullFactorRow24 fullFactorRow48 full_factor_row24_query full_factor_row48_query).trans
    (by decide +kernel)

theorem full_entry_24_48 :
    IntegerResidualGenerated.K0.EntryIdentity 24 48 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 24 48
    126720950987036340 11987693137332 17551928433116
    (full_gram_row24_query 48) (full_residual_row24_query 48)
    complete_dot_24_48 (by decide +kernel)

theorem complete_dot_24_49 :
    (∑ k, IntegerResidualGenerated.K0.cnum 24 k * IntegerResidualGenerated.K0.cnum 49 k) = 23843244487442 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 24 49
    fullFactorRow24 fullFactorRow49 full_factor_row24_query full_factor_row49_query).trans
    (by decide +kernel)

theorem full_entry_24_49 :
    IntegerResidualGenerated.K0.EntryIdentity 24 49 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 24 49
    172142765725633560 (-47057199030666) 23843244487442
    (full_gram_row24_query 49) (full_residual_row24_query 49)
    complete_dot_24_49 (by decide +kernel)

theorem complete_dot_24_50 :
    (∑ k, IntegerResidualGenerated.K0.cnum 24 k * IntegerResidualGenerated.K0.cnum 50 k) = 23843246014566 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 24 50
    fullFactorRow24 fullFactorRow50 full_factor_row24_query full_factor_row50_query).trans
    (by decide +kernel)

theorem full_entry_24_50 :
    IntegerResidualGenerated.K0.EntryIdentity 24 50 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 24 50
    172142765725633560 (-58082687653518) 23843246014566
    (full_gram_row24_query 50) (full_residual_row24_query 50)
    complete_dot_24_50 (by decide +kernel)

theorem complete_dot_24_51 :
    (∑ k, IntegerResidualGenerated.K0.cnum 24 k * IntegerResidualGenerated.K0.cnum 51 k) = 57589060549171 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 24 51
    fullFactorRow24 fullFactorRow51 full_factor_row24_query full_factor_row51_query).trans
    (by decide +kernel)

theorem full_entry_24_51 :
    IntegerResidualGenerated.K0.EntryIdentity 24 51 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 24 51
    415779953383582884 8935312925817 57589060549171
    (full_gram_row24_query 51) (full_residual_row24_query 51)
    complete_dot_24_51 (by decide +kernel)

theorem complete_dot_24_52 :
    (∑ k, IntegerResidualGenerated.K0.cnum 24 k * IntegerResidualGenerated.K0.cnum 52 k) = 57589062805070 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 24 52
    fullFactorRow24 fullFactorRow52 full_factor_row24_query full_factor_row52_query).trans
    (by decide +kernel)

theorem full_entry_24_52 :
    IntegerResidualGenerated.K0.EntryIdentity 24 52 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 24 52
    415779953383582884 (-7351765765110) 57589062805070
    (full_gram_row24_query 52) (full_residual_row24_query 52)
    complete_dot_24_52 (by decide +kernel)

theorem complete_dot_24_53 :
    (∑ k, IntegerResidualGenerated.K0.cnum 24 k * IntegerResidualGenerated.K0.cnum 53 k) = 57589064454522 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 24 53
    fullFactorRow24 fullFactorRow53 full_factor_row24_query full_factor_row53_query).trans
    (by decide +kernel)

theorem full_entry_24_53 :
    IntegerResidualGenerated.K0.EntryIdentity 24 53 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 24 53
    415779953383582884 (-19260434779506) 57589064454522
    (full_gram_row24_query 53) (full_residual_row24_query 53)
    complete_dot_24_53 (by decide +kernel)

theorem complete_dot_24_54 :
    (∑ k, IntegerResidualGenerated.K0.cnum 24 k * IntegerResidualGenerated.K0.cnum 54 k) = 23843236274197 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 24 54
    fullFactorRow24 fullFactorRow54 full_factor_row24_query full_factor_row54_query).trans
    (by decide +kernel)

theorem full_entry_24_54 :
    IntegerResidualGenerated.K0.EntryIdentity 24 54 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 24 54
    172142765725633560 12240565462719 23843236274197
    (full_gram_row24_query 54) (full_residual_row24_query 54)
    complete_dot_24_54 (by decide +kernel)

theorem complete_dot_24_55 :
    (∑ k, IntegerResidualGenerated.K0.cnum 24 k * IntegerResidualGenerated.K0.cnum 55 k) = 17551931219771 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 24 55
    fullFactorRow24 fullFactorRow55 full_factor_row24_query full_factor_row55_query).trans
    (by decide +kernel)

theorem full_entry_24_55 :
    IntegerResidualGenerated.K0.EntryIdentity 24 55 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 24 55
    126720950987036340 (-8131323391983) 17551931219771
    (full_gram_row24_query 55) (full_residual_row24_query 55)
    complete_dot_24_55 (by decide +kernel)

theorem complete_dot_24_56 :
    (∑ k, IntegerResidualGenerated.K0.cnum 24 k * IntegerResidualGenerated.K0.cnum 56 k) = 23843234787432 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 24 56
    fullFactorRow24 fullFactorRow56 full_factor_row24_query full_factor_row56_query).trans
    (by decide +kernel)

theorem full_entry_24_56 :
    IntegerResidualGenerated.K0.EntryIdentity 24 56 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 24 56
    172142765725633560 22974671267064 23843234787432
    (full_gram_row24_query 56) (full_residual_row24_query 56)
    complete_dot_24_56 (by decide +kernel)

theorem complete_dot_24_57 :
    (∑ k, IntegerResidualGenerated.K0.cnum 24 k * IntegerResidualGenerated.K0.cnum 57 k) = (-88279391708498) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 24 57
    fullFactorRow24 fullFactorRow57 full_factor_row24_query full_factor_row57_query).trans
    (by decide +kernel)

theorem full_entry_24_57 :
    IntegerResidualGenerated.K0.EntryIdentity 24 57 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 24 57
    (-637357154710120020) 14003317710954 (-88279391708498)
    (full_gram_row24_query 57) (full_residual_row24_query 57)
    complete_dot_24_57 (by decide +kernel)

theorem complete_dot_24_58 :
    (∑ k, IntegerResidualGenerated.K0.cnum 24 k * IntegerResidualGenerated.K0.cnum 58 k) = 17551928433116 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 24 58
    fullFactorRow24 fullFactorRow58 full_factor_row24_query full_factor_row58_query).trans
    (by decide +kernel)

theorem full_entry_24_58 :
    IntegerResidualGenerated.K0.EntryIdentity 24 58 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 24 58
    126720950987036340 11987693137332 17551928433116
    (full_gram_row24_query 58) (full_residual_row24_query 58)
    complete_dot_24_58 (by decide +kernel)

theorem complete_dot_24_59 :
    (∑ k, IntegerResidualGenerated.K0.cnum 24 k * IntegerResidualGenerated.K0.cnum 59 k) = 23843244487442 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 24 59
    fullFactorRow24 fullFactorRow59 full_factor_row24_query full_factor_row59_query).trans
    (by decide +kernel)

theorem full_entry_24_59 :
    IntegerResidualGenerated.K0.EntryIdentity 24 59 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 24 59
    172142765725633560 (-47057199030666) 23843244487442
    (full_gram_row24_query 59) (full_residual_row24_query 59)
    complete_dot_24_59 (by decide +kernel)

theorem complete_dot_24_60 :
    (∑ k, IntegerResidualGenerated.K0.cnum 24 k * IntegerResidualGenerated.K0.cnum 60 k) = 23843246014566 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 24 60
    fullFactorRow24 fullFactorRow60 full_factor_row24_query full_factor_row60_query).trans
    (by decide +kernel)

theorem full_entry_24_60 :
    IntegerResidualGenerated.K0.EntryIdentity 24 60 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 24 60
    172142765725633560 (-58082687653518) 23843246014566
    (full_gram_row24_query 60) (full_residual_row24_query 60)
    complete_dot_24_60 (by decide +kernel)

theorem complete_dot_24_61 :
    (∑ k, IntegerResidualGenerated.K0.cnum 24 k * IntegerResidualGenerated.K0.cnum 61 k) = 57589060549171 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 24 61
    fullFactorRow24 fullFactorRow61 full_factor_row24_query full_factor_row61_query).trans
    (by decide +kernel)

theorem full_entry_24_61 :
    IntegerResidualGenerated.K0.EntryIdentity 24 61 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 24 61
    415779953383582884 8935312925817 57589060549171
    (full_gram_row24_query 61) (full_residual_row24_query 61)
    complete_dot_24_61 (by decide +kernel)

theorem complete_dot_24_62 :
    (∑ k, IntegerResidualGenerated.K0.cnum 24 k * IntegerResidualGenerated.K0.cnum 62 k) = 57589062805070 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 24 62
    fullFactorRow24 fullFactorRow62 full_factor_row24_query full_factor_row62_query).trans
    (by decide +kernel)

theorem full_entry_24_62 :
    IntegerResidualGenerated.K0.EntryIdentity 24 62 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 24 62
    415779953383582884 (-7351765765110) 57589062805070
    (full_gram_row24_query 62) (full_residual_row24_query 62)
    complete_dot_24_62 (by decide +kernel)

theorem complete_dot_24_63 :
    (∑ k, IntegerResidualGenerated.K0.cnum 24 k * IntegerResidualGenerated.K0.cnum 63 k) = 57589064454522 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 24 63
    fullFactorRow24 fullFactorRow63 full_factor_row24_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_24_63 :
    IntegerResidualGenerated.K0.EntryIdentity 24 63 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 24 63
    415779953383582884 (-19260434779506) 57589064454522
    (full_gram_row24_query 63) (full_residual_row24_query 63)
    complete_dot_24_63 (by decide +kernel)

theorem complete_dot_24_64 :
    (∑ k, IntegerResidualGenerated.K0.cnum 24 k * IntegerResidualGenerated.K0.cnum 64 k) = 23843236274197 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 24 64
    fullFactorRow24 fullFactorRow64 full_factor_row24_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_24_64 :
    IntegerResidualGenerated.K0.EntryIdentity 24 64 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 24 64
    172142765725633560 12240565462719 23843236274197
    (full_gram_row24_query 64) (full_residual_row24_query 64)
    complete_dot_24_64 (by decide +kernel)

theorem complete_dot_24_65 :
    (∑ k, IntegerResidualGenerated.K0.cnum 24 k * IntegerResidualGenerated.K0.cnum 65 k) = 17551931219771 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 24 65
    fullFactorRow24 fullFactorRow65 full_factor_row24_query full_factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_24_65 :
    IntegerResidualGenerated.K0.EntryIdentity 24 65 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 24 65
    126720950987036340 (-8131323391983) 17551931219771
    (full_gram_row24_query 65) (full_residual_row24_query 65)
    complete_dot_24_65 (by decide +kernel)

theorem complete_dot_24_66 :
    (∑ k, IntegerResidualGenerated.K0.cnum 24 k * IntegerResidualGenerated.K0.cnum 66 k) = 23843234787432 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 24 66
    fullFactorRow24 fullFactorRow66 full_factor_row24_query full_factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_24_66 :
    IntegerResidualGenerated.K0.EntryIdentity 24 66 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 24 66
    172142765725633560 22974671267064 23843234787432
    (full_gram_row24_query 66) (full_residual_row24_query 66)
    complete_dot_24_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
