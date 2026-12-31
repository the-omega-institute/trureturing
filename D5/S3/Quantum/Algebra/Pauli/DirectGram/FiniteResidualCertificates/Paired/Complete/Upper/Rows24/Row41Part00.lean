/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows24/Row41Part00
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows24/Row41Part00.PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.complete_dot_41_41
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row61
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row62
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row63
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row64
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Gram.Row41
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Residual.Row41
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Pilot

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_dot_41_41 :
    (∑ k, IntegerResidualGenerated.H0.cnum 41 k * IntegerResidualGenerated.H0.cnum 41 k) = 538254957764141 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 41 41
    fullFactorRow41 fullFactorRow41 full_factor_row41_query full_factor_row41_query).trans
    (by decide +kernel)

theorem full_entry_41_41 :
    IntegerResidualGenerated.H0.EntryIdentity 41 41 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 41 41
    1033860157683250755 1917214402881865659 538254957764141
    (full_gram_row41_query 41) (full_residual_row41_query 41)
    complete_dot_41_41 (by decide +kernel)

theorem complete_dot_41_42 :
    (∑ k, IntegerResidualGenerated.H0.cnum 41 k * IntegerResidualGenerated.H0.cnum 42 k) = 345935834255974 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 41 42
    fullFactorRow41 fullFactorRow42 full_factor_row41_query full_factor_row42_query).trans
    (by decide +kernel)

theorem full_entry_41_42 :
    IntegerResidualGenerated.H0.EntryIdentity 41 42 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 41 42
    663228514322475860 (-13048911748774) 345935834255974
    (full_gram_row41_query 42) (full_residual_row41_query 42)
    complete_dot_41_42 (by decide +kernel)

theorem complete_dot_41_43 :
    (∑ k, IntegerResidualGenerated.H0.cnum 41 k * IntegerResidualGenerated.H0.cnum 43 k) = 345935831400573 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 41 43
    fullFactorRow41 fullFactorRow43 full_factor_row41_query full_factor_row43_query).trans
    (by decide +kernel)

theorem full_entry_41_43 :
    IntegerResidualGenerated.H0.EntryIdentity 41 43 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 41 43
    663228514322475860 (-7574534096173) 345935831400573
    (full_gram_row41_query 43) (full_residual_row41_query 43)
    complete_dot_41_43 (by decide +kernel)

theorem complete_dot_41_44 :
    (∑ k, IntegerResidualGenerated.H0.cnum 41 k * IntegerResidualGenerated.H0.cnum 44 k) = (-45535391129980) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 41 44
    fullFactorRow41 fullFactorRow44 full_factor_row41_query full_factor_row44_query).trans
    (by decide +kernel)

theorem full_entry_41_44 :
    IntegerResidualGenerated.H0.EntryIdentity 41 44 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 41 44
    (-87300526805747190) (-29395958404020) (-45535391129980)
    (full_gram_row41_query 44) (full_residual_row41_query 44)
    complete_dot_41_44 (by decide +kernel)

theorem complete_dot_41_45 :
    (∑ k, IntegerResidualGenerated.H0.cnum 41 k * IntegerResidualGenerated.H0.cnum 45 k) = (-45535401877703) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 41 45
    fullFactorRow41 fullFactorRow45 full_factor_row41_query full_factor_row45_query).trans
    (by decide +kernel)

theorem full_entry_41_45 :
    IntegerResidualGenerated.H0.EntryIdentity 41 45 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 41 45
    (-87300526805747190) (-8790413120697) (-45535401877703)
    (full_gram_row41_query 45) (full_residual_row41_query 45)
    complete_dot_41_45 (by decide +kernel)

theorem complete_dot_41_46 :
    (∑ k, IntegerResidualGenerated.H0.cnum 41 k * IntegerResidualGenerated.H0.cnum 46 k) = (-45535401703301) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 41 46
    fullFactorRow41 fullFactorRow46 full_factor_row41_query full_factor_row46_query).trans
    (by decide +kernel)

theorem full_entry_41_46 :
    IntegerResidualGenerated.H0.EntryIdentity 41 46 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 41 46
    (-87300526805747190) (-9124776809499) (-45535401703301)
    (full_gram_row41_query 46) (full_residual_row41_query 46)
    complete_dot_41_46 (by decide +kernel)

theorem complete_dot_41_47 :
    (∑ k, IntegerResidualGenerated.H0.cnum 41 k * IntegerResidualGenerated.H0.cnum 47 k) = 18031316729671 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 41 47
    fullFactorRow41 fullFactorRow47 full_factor_row41_query full_factor_row47_query).trans
    (by decide +kernel)

theorem full_entry_41_47 :
    IntegerResidualGenerated.H0.EntryIdentity 41 47 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 41 47
    34569671460686817 12995244846129 18031316729671
    (full_gram_row41_query 47) (full_residual_row41_query 47)
    complete_dot_41_47 (by decide +kernel)

theorem complete_dot_41_48 :
    (∑ k, IntegerResidualGenerated.H0.cnum 41 k * IntegerResidualGenerated.H0.cnum 48 k) = 984644847465 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 41 48
    fullFactorRow41 fullFactorRow48 full_factor_row41_query full_factor_row48_query).trans
    (by decide +kernel)

theorem full_entry_41_48 :
    IntegerResidualGenerated.H0.EntryIdentity 41 48 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 41 48
    1887770547152490 8460947744535 984644847465
    (full_gram_row41_query 48) (full_residual_row41_query 48)
    complete_dot_41_48 (by decide +kernel)

theorem complete_dot_41_49 :
    (∑ k, IntegerResidualGenerated.H0.cnum 41 k * IntegerResidualGenerated.H0.cnum 49 k) = 984656440083 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 41 49
    fullFactorRow41 fullFactorRow49 full_factor_row41_query full_factor_row49_query).trans
    (by decide +kernel)

theorem full_entry_41_49 :
    IntegerResidualGenerated.H0.EntryIdentity 41 49 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 41 49
    1887770547152490 (-13764431077683) 984656440083
    (full_gram_row41_query 49) (full_residual_row41_query 49)
    complete_dot_41_49 (by decide +kernel)

theorem complete_dot_41_50 :
    (∑ k, IntegerResidualGenerated.H0.cnum 41 k * IntegerResidualGenerated.H0.cnum 50 k) = 984649158096 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 41 50
    fullFactorRow41 fullFactorRow50 full_factor_row41_query full_factor_row50_query).trans
    (by decide +kernel)

theorem full_entry_41_50 :
    IntegerResidualGenerated.H0.EntryIdentity 41 50 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 41 50
    1887770547152490 196601680704 984649158096
    (full_gram_row41_query 50) (full_residual_row41_query 50)
    complete_dot_41_50 (by decide +kernel)

theorem complete_dot_41_51 :
    (∑ k, IntegerResidualGenerated.H0.cnum 41 k * IntegerResidualGenerated.H0.cnum 51 k) = 345935817870784 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 41 51
    fullFactorRow41 fullFactorRow51 full_factor_row41_query full_factor_row51_query).trans
    (by decide +kernel)

theorem full_entry_41_51 :
    IntegerResidualGenerated.H0.EntryIdentity 41 51 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 41 51
    663228514322475860 18364790904416 345935817870784
    (full_gram_row41_query 51) (full_residual_row41_query 51)
    complete_dot_41_51 (by decide +kernel)

theorem complete_dot_41_52 :
    (∑ k, IntegerResidualGenerated.H0.cnum 41 k * IntegerResidualGenerated.H0.cnum 52 k) = 164242054260471 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 41 52
    fullFactorRow41 fullFactorRow52 full_factor_row41_query full_factor_row52_query).trans
    (by decide +kernel)

theorem full_entry_41_52 :
    IntegerResidualGenerated.H0.EntryIdentity 41 52 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 41 52
    314885014005015168 (-16665214093671) 164242054260471
    (full_gram_row41_query 52) (full_residual_row41_query 52)
    complete_dot_41_52 (by decide +kernel)

theorem complete_dot_41_53 :
    (∑ k, IntegerResidualGenerated.H0.cnum 41 k * IntegerResidualGenerated.H0.cnum 53 k) = 164242051405070 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 41 53
    fullFactorRow41 fullFactorRow53 full_factor_row41_query full_factor_row53_query).trans
    (by decide +kernel)

theorem full_entry_41_53 :
    IntegerResidualGenerated.H0.EntryIdentity 41 53 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 41 53
    314885014005015168 (-11190836441070) 164242051405070
    (full_gram_row41_query 53) (full_residual_row41_query 53)
    complete_dot_41_53 (by decide +kernel)

theorem complete_dot_41_54 :
    (∑ k, IntegerResidualGenerated.H0.cnum 41 k * IntegerResidualGenerated.H0.cnum 54 k) = 984655135873 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 41 54
    fullFactorRow41 fullFactorRow54 full_factor_row41_query full_factor_row54_query).trans
    (by decide +kernel)

theorem full_entry_41_54 :
    IntegerResidualGenerated.H0.EntryIdentity 41 54 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 41 54
    1887770547152490 (-11263998361473) 984655135873
    (full_gram_row41_query 54) (full_residual_row41_query 54)
    complete_dot_41_54 (by decide +kernel)

theorem complete_dot_41_55 :
    (∑ k, IntegerResidualGenerated.H0.cnum 41 k * IntegerResidualGenerated.H0.cnum 55 k) = 984644388150 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 41 55
    fullFactorRow41 fullFactorRow55 full_factor_row41_query full_factor_row55_query).trans
    (by decide +kernel)

theorem full_entry_41_55 :
    IntegerResidualGenerated.H0.EntryIdentity 41 55 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 41 55
    1887770547152490 9341546921850 984644388150
    (full_gram_row41_query 55) (full_residual_row41_query 55)
    complete_dot_41_55 (by decide +kernel)

theorem complete_dot_41_56 :
    (∑ k, IntegerResidualGenerated.H0.cnum 41 k * IntegerResidualGenerated.H0.cnum 56 k) = 984644562552 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 41 56
    fullFactorRow41 fullFactorRow56 full_factor_row41_query full_factor_row56_query).trans
    (by decide +kernel)

theorem full_entry_41_56 :
    IntegerResidualGenerated.H0.EntryIdentity 41 56 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 41 56
    1887770547152490 9007183233048 984644562552
    (full_gram_row41_query 56) (full_residual_row41_query 56)
    complete_dot_41_56 (by decide +kernel)

theorem complete_dot_41_57 :
    (∑ k, IntegerResidualGenerated.H0.cnum 41 k * IntegerResidualGenerated.H0.cnum 57 k) = 18031316729671 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 41 57
    fullFactorRow41 fullFactorRow57 full_factor_row41_query full_factor_row57_query).trans
    (by decide +kernel)

theorem full_entry_41_57 :
    IntegerResidualGenerated.H0.EntryIdentity 41 57 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 41 57
    34569671460686817 12995244846129 18031316729671
    (full_gram_row41_query 57) (full_residual_row41_query 57)
    complete_dot_41_57 (by decide +kernel)

theorem complete_dot_41_58 :
    (∑ k, IntegerResidualGenerated.H0.cnum 41 k * IntegerResidualGenerated.H0.cnum 58 k) = 984644847465 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 41 58
    fullFactorRow41 fullFactorRow58 full_factor_row41_query full_factor_row58_query).trans
    (by decide +kernel)

theorem full_entry_41_58 :
    IntegerResidualGenerated.H0.EntryIdentity 41 58 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 41 58
    1887770547152490 8460947744535 984644847465
    (full_gram_row41_query 58) (full_residual_row41_query 58)
    complete_dot_41_58 (by decide +kernel)

theorem complete_dot_41_59 :
    (∑ k, IntegerResidualGenerated.H0.cnum 41 k * IntegerResidualGenerated.H0.cnum 59 k) = 984656440083 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 41 59
    fullFactorRow41 fullFactorRow59 full_factor_row41_query full_factor_row59_query).trans
    (by decide +kernel)

theorem full_entry_41_59 :
    IntegerResidualGenerated.H0.EntryIdentity 41 59 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 41 59
    1887770547152490 (-13764431077683) 984656440083
    (full_gram_row41_query 59) (full_residual_row41_query 59)
    complete_dot_41_59 (by decide +kernel)

theorem complete_dot_41_60 :
    (∑ k, IntegerResidualGenerated.H0.cnum 41 k * IntegerResidualGenerated.H0.cnum 60 k) = 984649158096 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 41 60
    fullFactorRow41 fullFactorRow60 full_factor_row41_query full_factor_row60_query).trans
    (by decide +kernel)

theorem full_entry_41_60 :
    IntegerResidualGenerated.H0.EntryIdentity 41 60 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 41 60
    1887770547152490 196601680704 984649158096
    (full_gram_row41_query 60) (full_residual_row41_query 60)
    complete_dot_41_60 (by decide +kernel)

theorem complete_dot_41_61 :
    (∑ k, IntegerResidualGenerated.H0.cnum 41 k * IntegerResidualGenerated.H0.cnum 61 k) = 345935817870784 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 41 61
    fullFactorRow41 fullFactorRow61 full_factor_row41_query full_factor_row61_query).trans
    (by decide +kernel)

theorem full_entry_41_61 :
    IntegerResidualGenerated.H0.EntryIdentity 41 61 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 41 61
    663228514322475860 18364790904416 345935817870784
    (full_gram_row41_query 61) (full_residual_row41_query 61)
    complete_dot_41_61 (by decide +kernel)

theorem complete_dot_41_62 :
    (∑ k, IntegerResidualGenerated.H0.cnum 41 k * IntegerResidualGenerated.H0.cnum 62 k) = 164242054260471 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 41 62
    fullFactorRow41 fullFactorRow62 full_factor_row41_query full_factor_row62_query).trans
    (by decide +kernel)

theorem full_entry_41_62 :
    IntegerResidualGenerated.H0.EntryIdentity 41 62 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 41 62
    314885014005015168 (-16665214093671) 164242054260471
    (full_gram_row41_query 62) (full_residual_row41_query 62)
    complete_dot_41_62 (by decide +kernel)

theorem complete_dot_41_63 :
    (∑ k, IntegerResidualGenerated.H0.cnum 41 k * IntegerResidualGenerated.H0.cnum 63 k) = 164242051405070 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 41 63
    fullFactorRow41 fullFactorRow63 full_factor_row41_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_41_63 :
    IntegerResidualGenerated.H0.EntryIdentity 41 63 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 41 63
    314885014005015168 (-11190836441070) 164242051405070
    (full_gram_row41_query 63) (full_residual_row41_query 63)
    complete_dot_41_63 (by decide +kernel)

theorem complete_dot_41_64 :
    (∑ k, IntegerResidualGenerated.H0.cnum 41 k * IntegerResidualGenerated.H0.cnum 64 k) = 984655135873 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 41 64
    fullFactorRow41 fullFactorRow64 full_factor_row41_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_41_64 :
    IntegerResidualGenerated.H0.EntryIdentity 41 64 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 41 64
    1887770547152490 (-11263998361473) 984655135873
    (full_gram_row41_query 64) (full_residual_row41_query 64)
    complete_dot_41_64 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_41_41 :
    (∑ k, IntegerResidualGenerated.K0.cnum 41 k * IntegerResidualGenerated.K0.cnum 41 k) = 159745049324850 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 41 41
    fullFactorRow41 fullFactorRow41 full_factor_row41_query full_factor_row41_query).trans
    (by decide +kernel)

theorem full_entry_41_41 :
    IntegerResidualGenerated.K0.EntryIdentity 41 41 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 41 41
    1160542665345899385 7219671346679125950 159745049324850
    (full_gram_row41_query 41) (full_residual_row41_query 41)
    complete_dot_41_41 (by decide +kernel)

theorem complete_dot_41_42 :
    (∑ k, IntegerResidualGenerated.K0.cnum 41 k * IntegerResidualGenerated.K0.cnum 42 k) = 90385145205723 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 41 42
    fullFactorRow41 fullFactorRow42 full_factor_row41_query full_factor_row42_query).trans
    (by decide +kernel)

theorem full_entry_41_42 :
    IntegerResidualGenerated.K0.EntryIdentity 41 42 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 41 42
    652560175251144105 (-55706214255879) 90385145205723
    (full_gram_row41_query 42) (full_residual_row41_query 42)
    complete_dot_41_42 (by decide +kernel)

theorem complete_dot_41_43 :
    (∑ k, IntegerResidualGenerated.K0.cnum 41 k * IntegerResidualGenerated.K0.cnum 43 k) = 90385148274897 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 41 43
    fullFactorRow41 fullFactorRow43 full_factor_row41_query full_factor_row43_query).trans
    (by decide +kernel)

theorem full_entry_41_43 :
    IntegerResidualGenerated.K0.EntryIdentity 41 43 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 41 43
    652560175251144105 (-77864953833381) 90385148274897
    (full_gram_row41_query 43) (full_residual_row41_query 43)
    complete_dot_41_43 (by decide +kernel)

theorem complete_dot_41_44 :
    (∑ k, IntegerResidualGenerated.K0.cnum 41 k * IntegerResidualGenerated.K0.cnum 44 k) = 17551922447226 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 41 44
    fullFactorRow41 fullFactorRow44 full_factor_row41_query full_factor_row44_query).trans
    (by decide +kernel)

theorem full_entry_41_44 :
    IntegerResidualGenerated.K0.EntryIdentity 41 44 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 41 44
    126720950987036340 55204460140302 17551922447226
    (full_gram_row41_query 44) (full_residual_row41_query 44)
    complete_dot_41_44 (by decide +kernel)

theorem complete_dot_41_45 :
    (∑ k, IntegerResidualGenerated.K0.cnum 41 k * IntegerResidualGenerated.K0.cnum 45 k) = 17551923729420 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 41 45
    fullFactorRow41 fullFactorRow45 full_factor_row41_query full_factor_row45_query).trans
    (by decide +kernel)

theorem full_entry_41_45 :
    IntegerResidualGenerated.K0.EntryIdentity 41 45 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 41 45
    126720950987036340 45947310518340 17551923729420
    (full_gram_row41_query 45) (full_residual_row41_query 45)
    complete_dot_41_45 (by decide +kernel)

theorem complete_dot_41_46 :
    (∑ k, IntegerResidualGenerated.K0.cnum 41 k * IntegerResidualGenerated.K0.cnum 46 k) = 17551920955018 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 41 46
    fullFactorRow41 fullFactorRow46 full_factor_row41_query full_factor_row46_query).trans
    (by decide +kernel)

theorem full_entry_41_46 :
    IntegerResidualGenerated.K0.EntryIdentity 41 46 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 41 46
    126720950987036340 65977863169086 17551920955018
    (full_gram_row41_query 46) (full_residual_row41_query 46)
    complete_dot_41_46 (by decide +kernel)

theorem complete_dot_41_47 :
    (∑ k, IntegerResidualGenerated.K0.cnum 41 k * IntegerResidualGenerated.K0.cnum 47 k) = (-65128778818268) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 41 47
    fullFactorRow41 fullFactorRow47 full_factor_row41_query full_factor_row47_query).trans
    (by decide +kernel)

theorem full_entry_41_47 :
    IntegerResidualGenerated.K0.EntryIdentity 41 47 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 41 47
    (-470215009082123910) (-10247020696836) (-65128778818268)
    (full_gram_row41_query 47) (full_residual_row41_query 47)
    complete_dot_41_47 (by decide +kernel)

theorem complete_dot_41_48 :
    (∑ k, IntegerResidualGenerated.K0.cnum 41 k * IntegerResidualGenerated.K0.cnum 48 k) = 23843237615046 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 41 48
    fullFactorRow41 fullFactorRow48 full_factor_row41_query full_factor_row48_query).trans
    (by decide +kernel)

theorem full_entry_41_48 :
    IntegerResidualGenerated.K0.EntryIdentity 41 48 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 41 48
    172142765725633560 2559940055442 23843237615046
    (full_gram_row41_query 48) (full_residual_row41_query 48)
    complete_dot_41_48 (by decide +kernel)

theorem complete_dot_41_49 :
    (∑ k, IntegerResidualGenerated.K0.cnum 41 k * IntegerResidualGenerated.K0.cnum 49 k) = 23843237086120 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 41 49
    fullFactorRow41 fullFactorRow49 full_factor_row41_query full_factor_row49_query).trans
    (by decide +kernel)

theorem full_entry_41_49 :
    IntegerResidualGenerated.K0.EntryIdentity 41 49 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 41 49
    172142765725633560 6378665709240 23843237086120
    (full_gram_row41_query 49) (full_residual_row41_query 49)
    complete_dot_41_49 (by decide +kernel)

theorem complete_dot_41_50 :
    (∑ k, IntegerResidualGenerated.K0.cnum 41 k * IntegerResidualGenerated.K0.cnum 50 k) = 23843239464989 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 41 50
    fullFactorRow41 fullFactorRow50 full_factor_row41_query full_factor_row50_query).trans
    (by decide +kernel)

theorem full_entry_41_50 :
    IntegerResidualGenerated.K0.EntryIdentity 41 50 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 41 50
    172142765725633560 (-10796228467497) 23843239464989
    (full_gram_row41_query 50) (full_residual_row41_query 50)
    complete_dot_41_50 (by decide +kernel)

theorem complete_dot_41_51 :
    (∑ k, IntegerResidualGenerated.K0.cnum 41 k * IntegerResidualGenerated.K0.cnum 51 k) = 90385145791274 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 41 51
    fullFactorRow41 fullFactorRow51 full_factor_row41_query full_factor_row51_query).trans
    (by decide +kernel)

theorem full_entry_41_51 :
    IntegerResidualGenerated.K0.EntryIdentity 41 51 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 41 51
    652560175251144105 (-59933759555802) 90385145791274
    (full_gram_row41_query 51) (full_residual_row41_query 51)
    complete_dot_41_51 (by decide +kernel)

theorem complete_dot_41_52 :
    (∑ k, IntegerResidualGenerated.K0.cnum 41 k * IntegerResidualGenerated.K0.cnum 52 k) = 30028040756867 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 41 52
    fullFactorRow41 fullFactorRow52 full_factor_row41_query full_factor_row52_query).trans
    (by decide +kernel)

theorem full_entry_41_52 :
    IntegerResidualGenerated.K0.EntryIdentity 41 52 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 41 52
    216795638824744320 925416388809 30028040756867
    (full_gram_row41_query 52) (full_residual_row41_query 52)
    complete_dot_41_52 (by decide +kernel)

theorem complete_dot_41_53 :
    (∑ k, IntegerResidualGenerated.K0.cnum 41 k * IntegerResidualGenerated.K0.cnum 53 k) = 30028043826041 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 41 53
    fullFactorRow41 fullFactorRow53 full_factor_row41_query full_factor_row53_query).trans
    (by decide +kernel)

theorem full_entry_41_53 :
    IntegerResidualGenerated.K0.EntryIdentity 41 53 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 41 53
    216795638824744320 (-21233323188693) 30028043826041
    (full_gram_row41_query 53) (full_residual_row41_query 53)
    complete_dot_41_53 (by decide +kernel)

theorem complete_dot_41_54 :
    (∑ k, IntegerResidualGenerated.K0.cnum 41 k * IntegerResidualGenerated.K0.cnum 54 k) = 23843235954035 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 41 54
    fullFactorRow41 fullFactorRow54 full_factor_row41_query full_factor_row54_query).trans
    (by decide +kernel)

theorem full_entry_41_54 :
    IntegerResidualGenerated.K0.EntryIdentity 41 54 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 41 54
    172142765725633560 14552062425945 23843235954035
    (full_gram_row41_query 54) (full_residual_row41_query 54)
    complete_dot_41_54 (by decide +kernel)

theorem complete_dot_41_55 :
    (∑ k, IntegerResidualGenerated.K0.cnum 41 k * IntegerResidualGenerated.K0.cnum 55 k) = 23843237236229 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 41 55
    fullFactorRow41 fullFactorRow55 full_factor_row41_query full_factor_row55_query).trans
    (by decide +kernel)

theorem full_entry_41_55 :
    IntegerResidualGenerated.K0.EntryIdentity 41 55 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 41 55
    172142765725633560 5294912803983 23843237236229
    (full_gram_row41_query 55) (full_residual_row41_query 55)
    complete_dot_41_55 (by decide +kernel)

theorem complete_dot_41_56 :
    (∑ k, IntegerResidualGenerated.K0.cnum 41 k * IntegerResidualGenerated.K0.cnum 56 k) = 23843234461827 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 41 56
    fullFactorRow41 fullFactorRow56 full_factor_row41_query full_factor_row56_query).trans
    (by decide +kernel)

theorem full_entry_41_56 :
    IntegerResidualGenerated.K0.EntryIdentity 41 56 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 41 56
    172142765725633560 25325465454729 23843234461827
    (full_gram_row41_query 56) (full_residual_row41_query 56)
    complete_dot_41_56 (by decide +kernel)

theorem complete_dot_41_57 :
    (∑ k, IntegerResidualGenerated.K0.cnum 41 k * IntegerResidualGenerated.K0.cnum 57 k) = (-65128778818268) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 41 57
    fullFactorRow41 fullFactorRow57 full_factor_row41_query full_factor_row57_query).trans
    (by decide +kernel)

theorem full_entry_41_57 :
    IntegerResidualGenerated.K0.EntryIdentity 41 57 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 41 57
    (-470215009082123910) (-10247020696836) (-65128778818268)
    (full_gram_row41_query 57) (full_residual_row41_query 57)
    complete_dot_41_57 (by decide +kernel)

theorem complete_dot_41_58 :
    (∑ k, IntegerResidualGenerated.K0.cnum 41 k * IntegerResidualGenerated.K0.cnum 58 k) = 23843237615046 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 41 58
    fullFactorRow41 fullFactorRow58 full_factor_row41_query full_factor_row58_query).trans
    (by decide +kernel)

theorem full_entry_41_58 :
    IntegerResidualGenerated.K0.EntryIdentity 41 58 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 41 58
    172142765725633560 2559940055442 23843237615046
    (full_gram_row41_query 58) (full_residual_row41_query 58)
    complete_dot_41_58 (by decide +kernel)

theorem complete_dot_41_59 :
    (∑ k, IntegerResidualGenerated.K0.cnum 41 k * IntegerResidualGenerated.K0.cnum 59 k) = 23843237086120 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 41 59
    fullFactorRow41 fullFactorRow59 full_factor_row41_query full_factor_row59_query).trans
    (by decide +kernel)

theorem full_entry_41_59 :
    IntegerResidualGenerated.K0.EntryIdentity 41 59 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 41 59
    172142765725633560 6378665709240 23843237086120
    (full_gram_row41_query 59) (full_residual_row41_query 59)
    complete_dot_41_59 (by decide +kernel)

theorem complete_dot_41_60 :
    (∑ k, IntegerResidualGenerated.K0.cnum 41 k * IntegerResidualGenerated.K0.cnum 60 k) = 23843239464989 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 41 60
    fullFactorRow41 fullFactorRow60 full_factor_row41_query full_factor_row60_query).trans
    (by decide +kernel)

theorem full_entry_41_60 :
    IntegerResidualGenerated.K0.EntryIdentity 41 60 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 41 60
    172142765725633560 (-10796228467497) 23843239464989
    (full_gram_row41_query 60) (full_residual_row41_query 60)
    complete_dot_41_60 (by decide +kernel)

theorem complete_dot_41_61 :
    (∑ k, IntegerResidualGenerated.K0.cnum 41 k * IntegerResidualGenerated.K0.cnum 61 k) = 90385145791274 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 41 61
    fullFactorRow41 fullFactorRow61 full_factor_row41_query full_factor_row61_query).trans
    (by decide +kernel)

theorem full_entry_41_61 :
    IntegerResidualGenerated.K0.EntryIdentity 41 61 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 41 61
    652560175251144105 (-59933759555802) 90385145791274
    (full_gram_row41_query 61) (full_residual_row41_query 61)
    complete_dot_41_61 (by decide +kernel)

theorem complete_dot_41_62 :
    (∑ k, IntegerResidualGenerated.K0.cnum 41 k * IntegerResidualGenerated.K0.cnum 62 k) = 30028040756867 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 41 62
    fullFactorRow41 fullFactorRow62 full_factor_row41_query full_factor_row62_query).trans
    (by decide +kernel)

theorem full_entry_41_62 :
    IntegerResidualGenerated.K0.EntryIdentity 41 62 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 41 62
    216795638824744320 925416388809 30028040756867
    (full_gram_row41_query 62) (full_residual_row41_query 62)
    complete_dot_41_62 (by decide +kernel)

theorem complete_dot_41_63 :
    (∑ k, IntegerResidualGenerated.K0.cnum 41 k * IntegerResidualGenerated.K0.cnum 63 k) = 30028043826041 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 41 63
    fullFactorRow41 fullFactorRow63 full_factor_row41_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_41_63 :
    IntegerResidualGenerated.K0.EntryIdentity 41 63 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 41 63
    216795638824744320 (-21233323188693) 30028043826041
    (full_gram_row41_query 63) (full_residual_row41_query 63)
    complete_dot_41_63 (by decide +kernel)

theorem complete_dot_41_64 :
    (∑ k, IntegerResidualGenerated.K0.cnum 41 k * IntegerResidualGenerated.K0.cnum 64 k) = 23843235954035 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 41 64
    fullFactorRow41 fullFactorRow64 full_factor_row41_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_41_64 :
    IntegerResidualGenerated.K0.EntryIdentity 41 64 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 41 64
    172142765725633560 14552062425945 23843235954035
    (full_gram_row41_query 64) (full_residual_row41_query 64)
    complete_dot_41_64 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
