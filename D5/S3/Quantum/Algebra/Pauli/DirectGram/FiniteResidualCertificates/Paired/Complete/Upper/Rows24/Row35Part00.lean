/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows24/Row35Part00
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows24/Row35Part00.PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.complete_dot_35_35
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row56
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row57
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row58
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Gram.Row35
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Residual.Row35
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Pilot

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_dot_35_35 :
    (∑ k, IntegerResidualGenerated.H0.cnum 35 k * IntegerResidualGenerated.H0.cnum 35 k) = 538254966092603 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 35 35
    fullFactorRow35 fullFactorRow35 full_factor_row35_query full_factor_row35_query).trans
    (by decide +kernel)

theorem full_entry_35_35 :
    IntegerResidualGenerated.H0.EntryIdentity 35 35 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 35 35
    1033860157683250755 1917198435546190797 538254966092603
    (full_gram_row35_query 35) (full_residual_row35_query 35)
    complete_dot_35_35 (by decide +kernel)

theorem complete_dot_35_36 :
    (∑ k, IntegerResidualGenerated.H0.cnum 35 k * IntegerResidualGenerated.H0.cnum 36 k) = 345935834226456 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 35 36
    fullFactorRow35 fullFactorRow36 full_factor_row35_query full_factor_row36_query).trans
    (by decide +kernel)

theorem full_entry_35_36 :
    IntegerResidualGenerated.H0.EntryIdentity 35 36 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 35 36
    663228514322475860 (-12992319809656) 345935834226456
    (full_gram_row35_query 36) (full_residual_row35_query 36)
    complete_dot_35_36 (by decide +kernel)

theorem complete_dot_35_37 :
    (∑ k, IntegerResidualGenerated.H0.cnum 35 k * IntegerResidualGenerated.H0.cnum 37 k) = (-94683522532588) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 35 37
    fullFactorRow35 fullFactorRow37 full_factor_row35_query full_factor_row37_query).trans
    (by decide +kernel)

theorem full_entry_35_37 :
    IntegerResidualGenerated.H0.EntryIdentity 35 37 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 35 37
    (-181527332438635040) 11644365206188 (-94683522532588)
    (full_gram_row35_query 37) (full_residual_row35_query 37)
    complete_dot_35_37 (by decide +kernel)

theorem complete_dot_35_38 :
    (∑ k, IntegerResidualGenerated.H0.cnum 35 k * IntegerResidualGenerated.H0.cnum 38 k) = (-78723909065147) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 35 38
    fullFactorRow35 fullFactorRow38 full_factor_row35_query full_factor_row38_query).trans
    (by decide +kernel)

theorem full_entry_35_38 :
    IntegerResidualGenerated.H0.EntryIdentity 35 38 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 35 38
    (-150929568841545780) (-11657936886453) (-78723909065147)
    (full_gram_row35_query 38) (full_residual_row35_query 38)
    complete_dot_35_38 (by decide +kernel)

theorem complete_dot_35_39 :
    (∑ k, IntegerResidualGenerated.H0.cnum 35 k * IntegerResidualGenerated.H0.cnum 39 k) = (-78723912679630) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 35 39
    fullFactorRow35 fullFactorRow39 full_factor_row35_query full_factor_row39_query).trans
    (by decide +kernel)

theorem full_entry_35_39 :
    IntegerResidualGenerated.H0.EntryIdentity 35 39 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 35 39
    (-150929568841545780) (-4728246464370) (-78723912679630)
    (full_gram_row35_query 39) (full_residual_row35_query 39)
    complete_dot_35_39 (by decide +kernel)

theorem complete_dot_35_40 :
    (∑ k, IntegerResidualGenerated.H0.cnum 35 k * IntegerResidualGenerated.H0.cnum 40 k) = (-78723910037751) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 35 40
    fullFactorRow35 fullFactorRow40 full_factor_row35_query full_factor_row40_query).trans
    (by decide +kernel)

theorem full_entry_35_40 :
    IntegerResidualGenerated.H0.EntryIdentity 35 40 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 35 40
    (-150929568841545780) (-9793259525049) (-78723910037751)
    (full_gram_row35_query 40) (full_residual_row35_query 40)
    complete_dot_35_40 (by decide +kernel)

theorem complete_dot_35_41 :
    (∑ k, IntegerResidualGenerated.H0.cnum 35 k * IntegerResidualGenerated.H0.cnum 41 k) = 984660396287 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 35 41
    fullFactorRow35 fullFactorRow41 full_factor_row35_query full_factor_row41_query).trans
    (by decide +kernel)

theorem full_entry_35_41 :
    IntegerResidualGenerated.H0.EntryIdentity 35 41 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 35 41
    1887770547152490 (-21349269342687) 984660396287
    (full_gram_row35_query 41) (full_residual_row35_query 41)
    complete_dot_35_41 (by decide +kernel)

theorem complete_dot_35_42 :
    (∑ k, IntegerResidualGenerated.H0.cnum 35 k * IntegerResidualGenerated.H0.cnum 42 k) = (-45535405466365) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 35 42
    fullFactorRow35 fullFactorRow42 full_factor_row35_query full_factor_row42_query).trans
    (by decide +kernel)

theorem full_entry_35_42 :
    IntegerResidualGenerated.H0.EntryIdentity 35 42 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 35 42
    (-87300526805747190) (-1910226745635) (-45535405466365)
    (full_gram_row35_query 42) (full_residual_row35_query 42)
    complete_dot_35_42 (by decide +kernel)

theorem complete_dot_35_43 :
    (∑ k, IntegerResidualGenerated.H0.cnum 35 k * IntegerResidualGenerated.H0.cnum 43 k) = 984649534512 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 35 43
    fullFactorRow35 fullFactorRow43 full_factor_row35_query full_factor_row43_query).trans
    (by decide +kernel)

theorem full_entry_35_43 :
    IntegerResidualGenerated.H0.EntryIdentity 35 43 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 35 43
    1887770547152490 (-525063450912) 984649534512
    (full_gram_row35_query 43) (full_residual_row35_query 43)
    complete_dot_35_43 (by decide +kernel)

theorem complete_dot_35_44 :
    (∑ k, IntegerResidualGenerated.H0.cnum 35 k * IntegerResidualGenerated.H0.cnum 44 k) = 984650661359 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 35 44
    fullFactorRow35 fullFactorRow44 full_factor_row35_query full_factor_row44_query).trans
    (by decide +kernel)

theorem full_entry_35_44 :
    IntegerResidualGenerated.H0.EntryIdentity 35 44 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 35 44
    1887770547152490 (-2685455646159) 984650661359
    (full_gram_row35_query 44) (full_residual_row35_query 44)
    complete_dot_35_44 (by decide +kernel)

theorem complete_dot_35_45 :
    (∑ k, IntegerResidualGenerated.H0.cnum 35 k * IntegerResidualGenerated.H0.cnum 45 k) = 984647540958 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 35 45
    fullFactorRow35 fullFactorRow45 full_factor_row35_query full_factor_row45_query).trans
    (by decide +kernel)

theorem full_entry_35_45 :
    IntegerResidualGenerated.H0.EntryIdentity 35 45 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 35 45
    1887770547152490 3296980271442 984647540958
    (full_gram_row35_query 45) (full_residual_row35_query 45)
    complete_dot_35_45 (by decide +kernel)

theorem complete_dot_35_46 :
    (∑ k, IntegerResidualGenerated.H0.cnum 35 k * IntegerResidualGenerated.H0.cnum 46 k) = (-45535404997843) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 35 46
    fullFactorRow35 fullFactorRow46 full_factor_row35_query full_factor_row46_query).trans
    (by decide +kernel)

theorem full_entry_35_46 :
    IntegerResidualGenerated.H0.EntryIdentity 35 46 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 35 46
    (-87300526805747190) (-2808477592557) (-45535404997843)
    (full_gram_row35_query 46) (full_residual_row35_query 46)
    complete_dot_35_46 (by decide +kernel)

theorem complete_dot_35_47 :
    (∑ k, IntegerResidualGenerated.H0.cnum 35 k * IntegerResidualGenerated.H0.cnum 47 k) = (-94683522532588) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 35 47
    fullFactorRow35 fullFactorRow47 full_factor_row35_query full_factor_row47_query).trans
    (by decide +kernel)

theorem full_entry_35_47 :
    IntegerResidualGenerated.H0.EntryIdentity 35 47 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 35 47
    (-181527332438635040) 11644365206188 (-94683522532588)
    (full_gram_row35_query 47) (full_residual_row35_query 47)
    complete_dot_35_47 (by decide +kernel)

theorem complete_dot_35_48 :
    (∑ k, IntegerResidualGenerated.H0.cnum 35 k * IntegerResidualGenerated.H0.cnum 48 k) = (-78723909065147) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 35 48
    fullFactorRow35 fullFactorRow48 full_factor_row35_query full_factor_row48_query).trans
    (by decide +kernel)

theorem full_entry_35_48 :
    IntegerResidualGenerated.H0.EntryIdentity 35 48 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 35 48
    (-150929568841545780) (-11657936886453) (-78723909065147)
    (full_gram_row35_query 48) (full_residual_row35_query 48)
    complete_dot_35_48 (by decide +kernel)

theorem complete_dot_35_49 :
    (∑ k, IntegerResidualGenerated.H0.cnum 35 k * IntegerResidualGenerated.H0.cnum 49 k) = (-78723912679630) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 35 49
    fullFactorRow35 fullFactorRow49 full_factor_row35_query full_factor_row49_query).trans
    (by decide +kernel)

theorem full_entry_35_49 :
    IntegerResidualGenerated.H0.EntryIdentity 35 49 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 35 49
    (-150929568841545780) (-4728246464370) (-78723912679630)
    (full_gram_row35_query 49) (full_residual_row35_query 49)
    complete_dot_35_49 (by decide +kernel)

theorem complete_dot_35_50 :
    (∑ k, IntegerResidualGenerated.H0.cnum 35 k * IntegerResidualGenerated.H0.cnum 50 k) = (-78723910037751) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 35 50
    fullFactorRow35 fullFactorRow50 full_factor_row35_query full_factor_row50_query).trans
    (by decide +kernel)

theorem full_entry_35_50 :
    IntegerResidualGenerated.H0.EntryIdentity 35 50 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 35 50
    (-150929568841545780) (-9793259525049) (-78723910037751)
    (full_gram_row35_query 50) (full_residual_row35_query 50)
    complete_dot_35_50 (by decide +kernel)

theorem complete_dot_35_51 :
    (∑ k, IntegerResidualGenerated.H0.cnum 35 k * IntegerResidualGenerated.H0.cnum 51 k) = 984660396287 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 35 51
    fullFactorRow35 fullFactorRow51 full_factor_row35_query full_factor_row51_query).trans
    (by decide +kernel)

theorem full_entry_35_51 :
    IntegerResidualGenerated.H0.EntryIdentity 35 51 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 35 51
    1887770547152490 (-21349269342687) 984660396287
    (full_gram_row35_query 51) (full_residual_row35_query 51)
    complete_dot_35_51 (by decide +kernel)

theorem complete_dot_35_52 :
    (∑ k, IntegerResidualGenerated.H0.cnum 35 k * IntegerResidualGenerated.H0.cnum 52 k) = (-45535405466365) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 35 52
    fullFactorRow35 fullFactorRow52 full_factor_row35_query full_factor_row52_query).trans
    (by decide +kernel)

theorem full_entry_35_52 :
    IntegerResidualGenerated.H0.EntryIdentity 35 52 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 35 52
    (-87300526805747190) (-1910226745635) (-45535405466365)
    (full_gram_row35_query 52) (full_residual_row35_query 52)
    complete_dot_35_52 (by decide +kernel)

theorem complete_dot_35_53 :
    (∑ k, IntegerResidualGenerated.H0.cnum 35 k * IntegerResidualGenerated.H0.cnum 53 k) = 984649534512 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 35 53
    fullFactorRow35 fullFactorRow53 full_factor_row35_query full_factor_row53_query).trans
    (by decide +kernel)

theorem full_entry_35_53 :
    IntegerResidualGenerated.H0.EntryIdentity 35 53 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 35 53
    1887770547152490 (-525063450912) 984649534512
    (full_gram_row35_query 53) (full_residual_row35_query 53)
    complete_dot_35_53 (by decide +kernel)

theorem complete_dot_35_54 :
    (∑ k, IntegerResidualGenerated.H0.cnum 35 k * IntegerResidualGenerated.H0.cnum 54 k) = 984650661359 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 35 54
    fullFactorRow35 fullFactorRow54 full_factor_row35_query full_factor_row54_query).trans
    (by decide +kernel)

theorem full_entry_35_54 :
    IntegerResidualGenerated.H0.EntryIdentity 35 54 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 35 54
    1887770547152490 (-2685455646159) 984650661359
    (full_gram_row35_query 54) (full_residual_row35_query 54)
    complete_dot_35_54 (by decide +kernel)

theorem complete_dot_35_55 :
    (∑ k, IntegerResidualGenerated.H0.cnum 35 k * IntegerResidualGenerated.H0.cnum 55 k) = 984647540958 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 35 55
    fullFactorRow35 fullFactorRow55 full_factor_row35_query full_factor_row55_query).trans
    (by decide +kernel)

theorem full_entry_35_55 :
    IntegerResidualGenerated.H0.EntryIdentity 35 55 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 35 55
    1887770547152490 3296980271442 984647540958
    (full_gram_row35_query 55) (full_residual_row35_query 55)
    complete_dot_35_55 (by decide +kernel)

theorem complete_dot_35_56 :
    (∑ k, IntegerResidualGenerated.H0.cnum 35 k * IntegerResidualGenerated.H0.cnum 56 k) = (-45535404997843) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 35 56
    fullFactorRow35 fullFactorRow56 full_factor_row35_query full_factor_row56_query).trans
    (by decide +kernel)

theorem full_entry_35_56 :
    IntegerResidualGenerated.H0.EntryIdentity 35 56 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 35 56
    (-87300526805747190) (-2808477592557) (-45535404997843)
    (full_gram_row35_query 56) (full_residual_row35_query 56)
    complete_dot_35_56 (by decide +kernel)

theorem complete_dot_35_57 :
    (∑ k, IntegerResidualGenerated.H0.cnum 35 k * IntegerResidualGenerated.H0.cnum 57 k) = (-94683522532588) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 35 57
    fullFactorRow35 fullFactorRow57 full_factor_row35_query full_factor_row57_query).trans
    (by decide +kernel)

theorem full_entry_35_57 :
    IntegerResidualGenerated.H0.EntryIdentity 35 57 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 35 57
    (-181527332438635040) 11644365206188 (-94683522532588)
    (full_gram_row35_query 57) (full_residual_row35_query 57)
    complete_dot_35_57 (by decide +kernel)

theorem complete_dot_35_58 :
    (∑ k, IntegerResidualGenerated.H0.cnum 35 k * IntegerResidualGenerated.H0.cnum 58 k) = (-78723909065147) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 35 58
    fullFactorRow35 fullFactorRow58 full_factor_row35_query full_factor_row58_query).trans
    (by decide +kernel)

theorem full_entry_35_58 :
    IntegerResidualGenerated.H0.EntryIdentity 35 58 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 35 58
    (-150929568841545780) (-11657936886453) (-78723909065147)
    (full_gram_row35_query 58) (full_residual_row35_query 58)
    complete_dot_35_58 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_35_35 :
    (∑ k, IntegerResidualGenerated.K0.cnum 35 k * IntegerResidualGenerated.K0.cnum 35 k) = 159745035810377 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 35 35
    fullFactorRow35 fullFactorRow35 full_factor_row35_query full_factor_row35_query).trans
    (by decide +kernel)

theorem full_entry_35_35 :
    IntegerResidualGenerated.K0.EntryIdentity 35 35 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 35 35
    1160542665345899385 7219768918106400579 159745035810377
    (full_gram_row35_query 35) (full_residual_row35_query 35)
    complete_dot_35_35 (by decide +kernel)

theorem complete_dot_35_36 :
    (∑ k, IntegerResidualGenerated.K0.cnum 35 k * IntegerResidualGenerated.K0.cnum 36 k) = 90385132326311 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 35 36
    fullFactorRow35 fullFactorRow36 full_factor_row35_query full_factor_row36_query).trans
    (by decide +kernel)

theorem full_entry_35_36 :
    IntegerResidualGenerated.K0.EntryIdentity 35 36 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 35 36
    652560175251144105 37280216757597 90385132326311
    (full_gram_row35_query 36) (full_residual_row35_query 36)
    complete_dot_35_36 (by decide +kernel)

theorem complete_dot_35_37 :
    (∑ k, IntegerResidualGenerated.K0.cnum 35 k * IntegerResidualGenerated.K0.cnum 37 k) = (-88279386232865) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 35 37
    fullFactorRow35 fullFactorRow37 full_factor_row35_query full_factor_row37_query).trans
    (by decide +kernel)

theorem full_entry_35_37 :
    IntegerResidualGenerated.K0.EntryIdentity 35 37 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 35 37
    (-637357154710120020) (-25529509580355) (-88279386232865)
    (full_gram_row35_query 37) (full_residual_row35_query 37)
    complete_dot_35_37 (by decide +kernel)

theorem complete_dot_35_38 :
    (∑ k, IntegerResidualGenerated.K0.cnum 35 k * IntegerResidualGenerated.K0.cnum 38 k) = 57589064289351 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 35 38
    fullFactorRow35 fullFactorRow38 full_factor_row35_query full_factor_row38_query).trans
    (by decide +kernel)

theorem full_entry_35_38 :
    IntegerResidualGenerated.K0.EntryIdentity 35 38 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 35 38
    415779953383582884 (-18067937653323) 57589064289351
    (full_gram_row35_query 38) (full_residual_row35_query 38)
    complete_dot_35_38 (by decide +kernel)

theorem complete_dot_35_39 :
    (∑ k, IntegerResidualGenerated.K0.cnum 35 k * IntegerResidualGenerated.K0.cnum 39 k) = 57589061785329 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 35 39
    fullFactorRow35 fullFactorRow39 full_factor_row35_query full_factor_row39_query).trans
    (by decide +kernel)

theorem full_entry_35_39 :
    IntegerResidualGenerated.K0.EntryIdentity 35 39 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 35 39
    415779953383582884 10532773683 57589061785329
    (full_gram_row35_query 39) (full_residual_row35_query 39)
    complete_dot_35_39 (by decide +kernel)

theorem complete_dot_35_40 :
    (∑ k, IntegerResidualGenerated.K0.cnum 35 k * IntegerResidualGenerated.K0.cnum 40 k) = 57589062946697 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 35 40
    fullFactorRow35 fullFactorRow40 full_factor_row35_query full_factor_row40_query).trans
    (by decide +kernel)

theorem full_entry_35_40 :
    IntegerResidualGenerated.K0.EntryIdentity 35 40 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 35 40
    415779953383582884 (-8374280555781) 57589062946697
    (full_gram_row35_query 40) (full_residual_row35_query 40)
    complete_dot_35_40 (by decide +kernel)

theorem complete_dot_35_41 :
    (∑ k, IntegerResidualGenerated.K0.cnum 35 k * IntegerResidualGenerated.K0.cnum 41 k) = 23843231963700 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 35 41
    fullFactorRow35 fullFactorRow41 full_factor_row35_query full_factor_row41_query).trans
    (by decide +kernel)

theorem full_entry_35_41 :
    IntegerResidualGenerated.K0.EntryIdentity 35 41 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 35 41
    172142765725633560 43361375319900 23843231963700
    (full_gram_row35_query 41) (full_residual_row35_query 41)
    complete_dot_35_41 (by decide +kernel)

theorem complete_dot_35_42 :
    (∑ k, IntegerResidualGenerated.K0.cnum 35 k * IntegerResidualGenerated.K0.cnum 42 k) = 17551924707783 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 35 42
    fullFactorRow35 fullFactorRow42 full_factor_row35_query full_factor_row42_query).trans
    (by decide +kernel)

theorem full_entry_35_42 :
    IntegerResidualGenerated.K0.EntryIdentity 35 42 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 35 42
    126720950987036340 38883751746741 17551924707783
    (full_gram_row35_query 42) (full_residual_row35_query 42)
    complete_dot_35_42 (by decide +kernel)

theorem complete_dot_35_43 :
    (∑ k, IntegerResidualGenerated.K0.cnum 35 k * IntegerResidualGenerated.K0.cnum 43 k) = 23843230428984 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 35 43
    fullFactorRow35 fullFactorRow43 full_factor_row35_query full_factor_row43_query).trans
    (by decide +kernel)

theorem full_entry_35_43 :
    IntegerResidualGenerated.K0.EntryIdentity 35 43 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 35 43
    172142765725633560 54441676459368 23843230428984
    (full_gram_row35_query 43) (full_residual_row35_query 43)
    complete_dot_35_43 (by decide +kernel)

theorem complete_dot_35_44 :
    (∑ k, IntegerResidualGenerated.K0.cnum 35 k * IntegerResidualGenerated.K0.cnum 44 k) = 23843240220306 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 35 44
    fullFactorRow35 fullFactorRow44 full_factor_row35_query full_factor_row44_query).trans
    (by decide +kernel)

theorem full_entry_35_44 :
    IntegerResidualGenerated.K0.EntryIdentity 35 44 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 35 44
    172142765725633560 (-16249445750538) 23843240220306
    (full_gram_row35_query 44) (full_residual_row35_query 44)
    complete_dot_35_44 (by decide +kernel)

theorem complete_dot_35_45 :
    (∑ k, IntegerResidualGenerated.K0.cnum 35 k * IntegerResidualGenerated.K0.cnum 45 k) = 23843240581751 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 35 45
    fullFactorRow35 fullFactorRow45 full_factor_row35_query full_factor_row45_query).trans
    (by decide +kernel)

theorem full_entry_35_45 :
    IntegerResidualGenerated.K0.EntryIdentity 35 45 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 35 45
    172142765725633560 (-18858996602523) 23843240581751
    (full_gram_row35_query 45) (full_residual_row35_query 45)
    complete_dot_35_45 (by decide +kernel)

theorem complete_dot_35_46 :
    (∑ k, IntegerResidualGenerated.K0.cnum 35 k * IntegerResidualGenerated.K0.cnum 46 k) = 17551934253197 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 35 46
    fullFactorRow35 fullFactorRow46 full_factor_row35_query full_factor_row46_query).trans
    (by decide +kernel)

theorem full_entry_35_46 :
    IntegerResidualGenerated.K0.EntryIdentity 35 46 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 35 46
    126720950987036340 (-30031970524281) 17551934253197
    (full_gram_row35_query 46) (full_residual_row35_query 46)
    complete_dot_35_46 (by decide +kernel)

theorem complete_dot_35_47 :
    (∑ k, IntegerResidualGenerated.K0.cnum 35 k * IntegerResidualGenerated.K0.cnum 47 k) = (-88279386232865) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 35 47
    fullFactorRow35 fullFactorRow47 full_factor_row35_query full_factor_row47_query).trans
    (by decide +kernel)

theorem full_entry_35_47 :
    IntegerResidualGenerated.K0.EntryIdentity 35 47 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 35 47
    (-637357154710120020) (-25529509580355) (-88279386232865)
    (full_gram_row35_query 47) (full_residual_row35_query 47)
    complete_dot_35_47 (by decide +kernel)

theorem complete_dot_35_48 :
    (∑ k, IntegerResidualGenerated.K0.cnum 35 k * IntegerResidualGenerated.K0.cnum 48 k) = 57589064289351 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 35 48
    fullFactorRow35 fullFactorRow48 full_factor_row35_query full_factor_row48_query).trans
    (by decide +kernel)

theorem full_entry_35_48 :
    IntegerResidualGenerated.K0.EntryIdentity 35 48 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 35 48
    415779953383582884 (-18067937653323) 57589064289351
    (full_gram_row35_query 48) (full_residual_row35_query 48)
    complete_dot_35_48 (by decide +kernel)

theorem complete_dot_35_49 :
    (∑ k, IntegerResidualGenerated.K0.cnum 35 k * IntegerResidualGenerated.K0.cnum 49 k) = 57589061785329 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 35 49
    fullFactorRow35 fullFactorRow49 full_factor_row35_query full_factor_row49_query).trans
    (by decide +kernel)

theorem full_entry_35_49 :
    IntegerResidualGenerated.K0.EntryIdentity 35 49 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 35 49
    415779953383582884 10532773683 57589061785329
    (full_gram_row35_query 49) (full_residual_row35_query 49)
    complete_dot_35_49 (by decide +kernel)

theorem complete_dot_35_50 :
    (∑ k, IntegerResidualGenerated.K0.cnum 35 k * IntegerResidualGenerated.K0.cnum 50 k) = 57589062946697 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 35 50
    fullFactorRow35 fullFactorRow50 full_factor_row35_query full_factor_row50_query).trans
    (by decide +kernel)

theorem full_entry_35_50 :
    IntegerResidualGenerated.K0.EntryIdentity 35 50 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 35 50
    415779953383582884 (-8374280555781) 57589062946697
    (full_gram_row35_query 50) (full_residual_row35_query 50)
    complete_dot_35_50 (by decide +kernel)

theorem complete_dot_35_51 :
    (∑ k, IntegerResidualGenerated.K0.cnum 35 k * IntegerResidualGenerated.K0.cnum 51 k) = 23843231963700 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 35 51
    fullFactorRow35 fullFactorRow51 full_factor_row35_query full_factor_row51_query).trans
    (by decide +kernel)

theorem full_entry_35_51 :
    IntegerResidualGenerated.K0.EntryIdentity 35 51 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 35 51
    172142765725633560 43361375319900 23843231963700
    (full_gram_row35_query 51) (full_residual_row35_query 51)
    complete_dot_35_51 (by decide +kernel)

theorem complete_dot_35_52 :
    (∑ k, IntegerResidualGenerated.K0.cnum 35 k * IntegerResidualGenerated.K0.cnum 52 k) = 17551924707783 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 35 52
    fullFactorRow35 fullFactorRow52 full_factor_row35_query full_factor_row52_query).trans
    (by decide +kernel)

theorem full_entry_35_52 :
    IntegerResidualGenerated.K0.EntryIdentity 35 52 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 35 52
    126720950987036340 38883751746741 17551924707783
    (full_gram_row35_query 52) (full_residual_row35_query 52)
    complete_dot_35_52 (by decide +kernel)

theorem complete_dot_35_53 :
    (∑ k, IntegerResidualGenerated.K0.cnum 35 k * IntegerResidualGenerated.K0.cnum 53 k) = 23843230428984 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 35 53
    fullFactorRow35 fullFactorRow53 full_factor_row35_query full_factor_row53_query).trans
    (by decide +kernel)

theorem full_entry_35_53 :
    IntegerResidualGenerated.K0.EntryIdentity 35 53 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 35 53
    172142765725633560 54441676459368 23843230428984
    (full_gram_row35_query 53) (full_residual_row35_query 53)
    complete_dot_35_53 (by decide +kernel)

theorem complete_dot_35_54 :
    (∑ k, IntegerResidualGenerated.K0.cnum 35 k * IntegerResidualGenerated.K0.cnum 54 k) = 23843240220306 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 35 54
    fullFactorRow35 fullFactorRow54 full_factor_row35_query full_factor_row54_query).trans
    (by decide +kernel)

theorem full_entry_35_54 :
    IntegerResidualGenerated.K0.EntryIdentity 35 54 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 35 54
    172142765725633560 (-16249445750538) 23843240220306
    (full_gram_row35_query 54) (full_residual_row35_query 54)
    complete_dot_35_54 (by decide +kernel)

theorem complete_dot_35_55 :
    (∑ k, IntegerResidualGenerated.K0.cnum 35 k * IntegerResidualGenerated.K0.cnum 55 k) = 23843240581751 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 35 55
    fullFactorRow35 fullFactorRow55 full_factor_row35_query full_factor_row55_query).trans
    (by decide +kernel)

theorem full_entry_35_55 :
    IntegerResidualGenerated.K0.EntryIdentity 35 55 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 35 55
    172142765725633560 (-18858996602523) 23843240581751
    (full_gram_row35_query 55) (full_residual_row35_query 55)
    complete_dot_35_55 (by decide +kernel)

theorem complete_dot_35_56 :
    (∑ k, IntegerResidualGenerated.K0.cnum 35 k * IntegerResidualGenerated.K0.cnum 56 k) = 17551934253197 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 35 56
    fullFactorRow35 fullFactorRow56 full_factor_row35_query full_factor_row56_query).trans
    (by decide +kernel)

theorem full_entry_35_56 :
    IntegerResidualGenerated.K0.EntryIdentity 35 56 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 35 56
    126720950987036340 (-30031970524281) 17551934253197
    (full_gram_row35_query 56) (full_residual_row35_query 56)
    complete_dot_35_56 (by decide +kernel)

theorem complete_dot_35_57 :
    (∑ k, IntegerResidualGenerated.K0.cnum 35 k * IntegerResidualGenerated.K0.cnum 57 k) = (-88279386232865) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 35 57
    fullFactorRow35 fullFactorRow57 full_factor_row35_query full_factor_row57_query).trans
    (by decide +kernel)

theorem full_entry_35_57 :
    IntegerResidualGenerated.K0.EntryIdentity 35 57 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 35 57
    (-637357154710120020) (-25529509580355) (-88279386232865)
    (full_gram_row35_query 57) (full_residual_row35_query 57)
    complete_dot_35_57 (by decide +kernel)

theorem complete_dot_35_58 :
    (∑ k, IntegerResidualGenerated.K0.cnum 35 k * IntegerResidualGenerated.K0.cnum 58 k) = 57589064289351 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 35 58
    fullFactorRow35 fullFactorRow58 full_factor_row35_query full_factor_row58_query).trans
    (by decide +kernel)

theorem full_entry_35_58 :
    IntegerResidualGenerated.K0.EntryIdentity 35 58 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 35 58
    415779953383582884 (-18067937653323) 57589064289351
    (full_gram_row35_query 58) (full_residual_row35_query 58)
    complete_dot_35_58 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
