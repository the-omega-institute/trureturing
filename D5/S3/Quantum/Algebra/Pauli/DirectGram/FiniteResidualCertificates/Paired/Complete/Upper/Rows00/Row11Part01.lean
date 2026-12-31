/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows00/Row11Part01
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows00/Row11Part01.PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.complete_dot_11_35
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row11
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Gram.Row11
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Residual.Row11
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Pilot

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_dot_11_35 :
    (∑ k, IntegerResidualGenerated.H0.cnum 11 k * IntegerResidualGenerated.H0.cnum 35 k) = (-45535399882401) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 11 35
    fullFactorRow11 fullFactorRow35 full_factor_row11_query full_factor_row35_query).trans
    (by decide +kernel)

theorem full_entry_11_35 :
    IntegerResidualGenerated.H0.EntryIdentity 11 35 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 11 35
    (-87300526805747190) (-12615808110399) (-45535399882401)
    (full_gram_row11_query 35) (full_residual_row11_query 35)
    complete_dot_11_35 (by decide +kernel)

theorem complete_dot_11_36 :
    (∑ k, IntegerResidualGenerated.H0.cnum 11 k * IntegerResidualGenerated.H0.cnum 36 k) = 984644497515 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 11 36
    fullFactorRow11 fullFactorRow36 full_factor_row11_query full_factor_row36_query).trans
    (by decide +kernel)

theorem full_entry_11_36 :
    IntegerResidualGenerated.H0.EntryIdentity 11 36 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 11 36
    1887770547152490 9131872234485 984644497515
    (full_gram_row11_query 36) (full_residual_row11_query 36)
    complete_dot_11_36 (by decide +kernel)

theorem complete_dot_11_37 :
    (∑ k, IntegerResidualGenerated.H0.cnum 11 k * IntegerResidualGenerated.H0.cnum 37 k) = (-94683524178541) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 11 37
    fullFactorRow11 fullFactorRow37 full_factor_row11_query full_factor_row37_query).trans
    (by decide +kernel)

theorem full_entry_11_37 :
    IntegerResidualGenerated.H0.EntryIdentity 11 37 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 11 37
    (-181527332438635040) 14799987943741 (-94683524178541)
    (full_gram_row11_query 37) (full_residual_row11_query 37)
    complete_dot_11_37 (by decide +kernel)

theorem complete_dot_11_38 :
    (∑ k, IntegerResidualGenerated.H0.cnum 11 k * IntegerResidualGenerated.H0.cnum 38 k) = 984639442685 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 11 38
    fullFactorRow11 fullFactorRow38 full_factor_row11_query full_factor_row38_query).trans
    (by decide +kernel)

theorem full_entry_11_38 :
    IntegerResidualGenerated.H0.EntryIdentity 11 38 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 11 38
    1887770547152490 18822997365315 984639442685
    (full_gram_row11_query 38) (full_residual_row11_query 38)
    complete_dot_11_38 (by decide +kernel)

theorem complete_dot_11_39 :
    (∑ k, IntegerResidualGenerated.H0.cnum 11 k * IntegerResidualGenerated.H0.cnum 39 k) = 984644739510 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 11 39
    fullFactorRow11 fullFactorRow39 full_factor_row11_query full_factor_row39_query).trans
    (by decide +kernel)

theorem full_entry_11_39 :
    IntegerResidualGenerated.H0.EntryIdentity 11 39 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 11 39
    1887770547152490 8667919178490 984644739510
    (full_gram_row11_query 39) (full_residual_row11_query 39)
    complete_dot_11_39 (by decide +kernel)

theorem complete_dot_11_40 :
    (∑ k, IntegerResidualGenerated.H0.cnum 11 k * IntegerResidualGenerated.H0.cnum 40 k) = (-45535402045708) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 11 40
    fullFactorRow11 fullFactorRow40 full_factor_row11_query full_factor_row40_query).trans
    (by decide +kernel)

theorem full_entry_11_40 :
    IntegerResidualGenerated.H0.EntryIdentity 11 40 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 11 40
    (-87300526805747190) (-8468313766692) (-45535402045708)
    (full_gram_row11_query 40) (full_residual_row11_query 40)
    complete_dot_11_40 (by decide +kernel)

theorem complete_dot_11_41 :
    (∑ k, IntegerResidualGenerated.H0.cnum 11 k * IntegerResidualGenerated.H0.cnum 41 k) = 984662320083 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 11 41
    fullFactorRow11 fullFactorRow41 full_factor_row11_query full_factor_row41_query).trans
    (by decide +kernel)

theorem full_entry_11_41 :
    IntegerResidualGenerated.H0.EntryIdentity 11 41 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 11 41
    1887770547152490 (-25037572957683) 984662320083
    (full_gram_row11_query 41) (full_residual_row11_query 41)
    complete_dot_11_41 (by decide +kernel)

theorem complete_dot_11_42 :
    (∑ k, IntegerResidualGenerated.H0.cnum 11 k * IntegerResidualGenerated.H0.cnum 42 k) = (-45535399882401) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 11 42
    fullFactorRow11 fullFactorRow42 full_factor_row11_query full_factor_row42_query).trans
    (by decide +kernel)

theorem full_entry_11_42 :
    IntegerResidualGenerated.H0.EntryIdentity 11 42 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 11 42
    (-87300526805747190) (-12615808110399) (-45535399882401)
    (full_gram_row11_query 42) (full_residual_row11_query 42)
    complete_dot_11_42 (by decide +kernel)

theorem complete_dot_11_43 :
    (∑ k, IntegerResidualGenerated.H0.cnum 11 k * IntegerResidualGenerated.H0.cnum 43 k) = 984644497515 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 11 43
    fullFactorRow11 fullFactorRow43 full_factor_row11_query full_factor_row43_query).trans
    (by decide +kernel)

theorem full_entry_11_43 :
    IntegerResidualGenerated.H0.EntryIdentity 11 43 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 11 43
    1887770547152490 9131872234485 984644497515
    (full_gram_row11_query 43) (full_residual_row11_query 43)
    complete_dot_11_43 (by decide +kernel)

theorem complete_dot_11_44 :
    (∑ k, IntegerResidualGenerated.H0.cnum 11 k * IntegerResidualGenerated.H0.cnum 44 k) = (-78723916613177) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 11 44
    fullFactorRow11 fullFactorRow44 full_factor_row11_query full_factor_row44_query).trans
    (by decide +kernel)

theorem full_entry_11_44 :
    IntegerResidualGenerated.H0.EntryIdentity 11 44 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 11 44
    (-150929568841545780) 2813153777577 (-78723916613177)
    (full_gram_row11_query 44) (full_residual_row11_query 44)
    complete_dot_11_44 (by decide +kernel)

theorem complete_dot_11_45 :
    (∑ k, IntegerResidualGenerated.H0.cnum 11 k * IntegerResidualGenerated.H0.cnum 45 k) = (-78723916613177) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 11 45
    fullFactorRow11 fullFactorRow45 full_factor_row11_query full_factor_row45_query).trans
    (by decide +kernel)

theorem full_entry_11_45 :
    IntegerResidualGenerated.H0.EntryIdentity 11 45 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 11 45
    (-150929568841545780) 2813153777577 (-78723916613177)
    (full_gram_row11_query 45) (full_residual_row11_query 45)
    complete_dot_11_45 (by decide +kernel)

theorem complete_dot_11_46 :
    (∑ k, IntegerResidualGenerated.H0.cnum 11 k * IntegerResidualGenerated.H0.cnum 46 k) = (-78723916613177) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 11 46
    fullFactorRow11 fullFactorRow46 full_factor_row11_query full_factor_row46_query).trans
    (by decide +kernel)

theorem full_entry_11_46 :
    IntegerResidualGenerated.H0.EntryIdentity 11 46 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 11 46
    (-150929568841545780) 2813153777577 (-78723916613177)
    (full_gram_row11_query 46) (full_residual_row11_query 46)
    complete_dot_11_46 (by decide +kernel)

theorem complete_dot_11_47 :
    (∑ k, IntegerResidualGenerated.H0.cnum 11 k * IntegerResidualGenerated.H0.cnum 47 k) = (-94683524178541) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 11 47
    fullFactorRow11 fullFactorRow47 full_factor_row11_query full_factor_row47_query).trans
    (by decide +kernel)

theorem full_entry_11_47 :
    IntegerResidualGenerated.H0.EntryIdentity 11 47 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 11 47
    (-181527332438635040) 14799987943741 (-94683524178541)
    (full_gram_row11_query 47) (full_residual_row11_query 47)
    complete_dot_11_47 (by decide +kernel)

theorem complete_dot_11_48 :
    (∑ k, IntegerResidualGenerated.H0.cnum 11 k * IntegerResidualGenerated.H0.cnum 48 k) = 984639442685 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 11 48
    fullFactorRow11 fullFactorRow48 full_factor_row11_query full_factor_row48_query).trans
    (by decide +kernel)

theorem full_entry_11_48 :
    IntegerResidualGenerated.H0.EntryIdentity 11 48 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 11 48
    1887770547152490 18822997365315 984639442685
    (full_gram_row11_query 48) (full_residual_row11_query 48)
    complete_dot_11_48 (by decide +kernel)

theorem complete_dot_11_49 :
    (∑ k, IntegerResidualGenerated.H0.cnum 11 k * IntegerResidualGenerated.H0.cnum 49 k) = 984644739510 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 11 49
    fullFactorRow11 fullFactorRow49 full_factor_row11_query full_factor_row49_query).trans
    (by decide +kernel)

theorem full_entry_11_49 :
    IntegerResidualGenerated.H0.EntryIdentity 11 49 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 11 49
    1887770547152490 8667919178490 984644739510
    (full_gram_row11_query 49) (full_residual_row11_query 49)
    complete_dot_11_49 (by decide +kernel)

theorem complete_dot_11_50 :
    (∑ k, IntegerResidualGenerated.H0.cnum 11 k * IntegerResidualGenerated.H0.cnum 50 k) = (-45535402045708) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 11 50
    fullFactorRow11 fullFactorRow50 full_factor_row11_query full_factor_row50_query).trans
    (by decide +kernel)

theorem full_entry_11_50 :
    IntegerResidualGenerated.H0.EntryIdentity 11 50 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 11 50
    (-87300526805747190) (-8468313766692) (-45535402045708)
    (full_gram_row11_query 50) (full_residual_row11_query 50)
    complete_dot_11_50 (by decide +kernel)

theorem complete_dot_11_51 :
    (∑ k, IntegerResidualGenerated.H0.cnum 11 k * IntegerResidualGenerated.H0.cnum 51 k) = 984662320083 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 11 51
    fullFactorRow11 fullFactorRow51 full_factor_row11_query full_factor_row51_query).trans
    (by decide +kernel)

theorem full_entry_11_51 :
    IntegerResidualGenerated.H0.EntryIdentity 11 51 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 11 51
    1887770547152490 (-25037572957683) 984662320083
    (full_gram_row11_query 51) (full_residual_row11_query 51)
    complete_dot_11_51 (by decide +kernel)

theorem complete_dot_11_52 :
    (∑ k, IntegerResidualGenerated.H0.cnum 11 k * IntegerResidualGenerated.H0.cnum 52 k) = (-45535399882401) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 11 52
    fullFactorRow11 fullFactorRow52 full_factor_row11_query full_factor_row52_query).trans
    (by decide +kernel)

theorem full_entry_11_52 :
    IntegerResidualGenerated.H0.EntryIdentity 11 52 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 11 52
    (-87300526805747190) (-12615808110399) (-45535399882401)
    (full_gram_row11_query 52) (full_residual_row11_query 52)
    complete_dot_11_52 (by decide +kernel)

theorem complete_dot_11_53 :
    (∑ k, IntegerResidualGenerated.H0.cnum 11 k * IntegerResidualGenerated.H0.cnum 53 k) = 984644497515 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 11 53
    fullFactorRow11 fullFactorRow53 full_factor_row11_query full_factor_row53_query).trans
    (by decide +kernel)

theorem full_entry_11_53 :
    IntegerResidualGenerated.H0.EntryIdentity 11 53 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 11 53
    1887770547152490 9131872234485 984644497515
    (full_gram_row11_query 53) (full_residual_row11_query 53)
    complete_dot_11_53 (by decide +kernel)

theorem complete_dot_11_54 :
    (∑ k, IntegerResidualGenerated.H0.cnum 11 k * IntegerResidualGenerated.H0.cnum 54 k) = (-78723916613177) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 11 54
    fullFactorRow11 fullFactorRow54 full_factor_row11_query full_factor_row54_query).trans
    (by decide +kernel)

theorem full_entry_11_54 :
    IntegerResidualGenerated.H0.EntryIdentity 11 54 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 11 54
    (-150929568841545780) 2813153777577 (-78723916613177)
    (full_gram_row11_query 54) (full_residual_row11_query 54)
    complete_dot_11_54 (by decide +kernel)

theorem complete_dot_11_55 :
    (∑ k, IntegerResidualGenerated.H0.cnum 11 k * IntegerResidualGenerated.H0.cnum 55 k) = (-78723916613177) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 11 55
    fullFactorRow11 fullFactorRow55 full_factor_row11_query full_factor_row55_query).trans
    (by decide +kernel)

theorem full_entry_11_55 :
    IntegerResidualGenerated.H0.EntryIdentity 11 55 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 11 55
    (-150929568841545780) 2813153777577 (-78723916613177)
    (full_gram_row11_query 55) (full_residual_row11_query 55)
    complete_dot_11_55 (by decide +kernel)

theorem complete_dot_11_56 :
    (∑ k, IntegerResidualGenerated.H0.cnum 11 k * IntegerResidualGenerated.H0.cnum 56 k) = (-78723916613177) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 11 56
    fullFactorRow11 fullFactorRow56 full_factor_row11_query full_factor_row56_query).trans
    (by decide +kernel)

theorem full_entry_11_56 :
    IntegerResidualGenerated.H0.EntryIdentity 11 56 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 11 56
    (-150929568841545780) 2813153777577 (-78723916613177)
    (full_gram_row11_query 56) (full_residual_row11_query 56)
    complete_dot_11_56 (by decide +kernel)

theorem complete_dot_11_57 :
    (∑ k, IntegerResidualGenerated.H0.cnum 11 k * IntegerResidualGenerated.H0.cnum 57 k) = (-94683524178541) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 11 57
    fullFactorRow11 fullFactorRow57 full_factor_row11_query full_factor_row57_query).trans
    (by decide +kernel)

theorem full_entry_11_57 :
    IntegerResidualGenerated.H0.EntryIdentity 11 57 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 11 57
    (-181527332438635040) 14799987943741 (-94683524178541)
    (full_gram_row11_query 57) (full_residual_row11_query 57)
    complete_dot_11_57 (by decide +kernel)

theorem complete_dot_11_58 :
    (∑ k, IntegerResidualGenerated.H0.cnum 11 k * IntegerResidualGenerated.H0.cnum 58 k) = 984639442685 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 11 58
    fullFactorRow11 fullFactorRow58 full_factor_row11_query full_factor_row58_query).trans
    (by decide +kernel)

theorem full_entry_11_58 :
    IntegerResidualGenerated.H0.EntryIdentity 11 58 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 11 58
    1887770547152490 18822997365315 984639442685
    (full_gram_row11_query 58) (full_residual_row11_query 58)
    complete_dot_11_58 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_11_35 :
    (∑ k, IntegerResidualGenerated.K0.cnum 11 k * IntegerResidualGenerated.K0.cnum 35 k) = 17551925794476 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 11 35
    fullFactorRow11 fullFactorRow35 full_factor_row11_query full_factor_row35_query).trans
    (by decide +kernel)

theorem full_entry_11_35 :
    IntegerResidualGenerated.K0.EntryIdentity 11 35 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 11 35
    126720950987036340 31038074966052 17551925794476
    (full_gram_row11_query 35) (full_residual_row11_query 35)
    complete_dot_11_35 (by decide +kernel)

theorem complete_dot_11_36 :
    (∑ k, IntegerResidualGenerated.K0.cnum 11 k * IntegerResidualGenerated.K0.cnum 36 k) = 23843240412169 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 11 36
    fullFactorRow11 fullFactorRow36 full_factor_row11_query full_factor_row36_query).trans
    (by decide +kernel)

theorem full_entry_11_36 :
    IntegerResidualGenerated.K0.EntryIdentity 11 36 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 11 36
    172142765725633560 (-17634653057637) 23843240412169
    (full_gram_row11_query 36) (full_residual_row11_query 36)
    complete_dot_11_36 (by decide +kernel)

theorem complete_dot_11_37 :
    (∑ k, IntegerResidualGenerated.K0.cnum 11 k * IntegerResidualGenerated.K0.cnum 37 k) = (-88279391073604) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 11 37
    fullFactorRow11 fullFactorRow37 full_factor_row11_query full_factor_row37_query).trans
    (by decide +kernel)

theorem full_entry_11_37 :
    IntegerResidualGenerated.K0.EntryIdentity 11 37 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 11 37
    (-637357154710120020) 9419527151892 (-88279391073604)
    (full_gram_row11_query 37) (full_residual_row11_query 37)
    complete_dot_11_37 (by decide +kernel)

theorem complete_dot_11_38 :
    (∑ k, IntegerResidualGenerated.K0.cnum 11 k * IntegerResidualGenerated.K0.cnum 38 k) = 23843239467422 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 11 38
    fullFactorRow11 fullFactorRow38 full_factor_row11_query full_factor_row38_query).trans
    (by decide +kernel)

theorem full_entry_11_38 :
    IntegerResidualGenerated.K0.EntryIdentity 11 38 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 11 38
    172142765725633560 (-10813794175206) 23843239467422
    (full_gram_row11_query 38) (full_residual_row11_query 38)
    complete_dot_11_38 (by decide +kernel)

theorem complete_dot_11_39 :
    (∑ k, IntegerResidualGenerated.K0.cnum 11 k * IntegerResidualGenerated.K0.cnum 39 k) = 23843235980697 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 11 39
    fullFactorRow11 fullFactorRow39 full_factor_row11_query full_factor_row39_query).trans
    (by decide +kernel)

theorem full_entry_11_39 :
    IntegerResidualGenerated.K0.EntryIdentity 11 39 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 11 39
    172142765725633560 14359568838219 23843235980697
    (full_gram_row11_query 39) (full_residual_row11_query 39)
    complete_dot_11_39 (by decide +kernel)

theorem complete_dot_11_40 :
    (∑ k, IntegerResidualGenerated.K0.cnum 11 k * IntegerResidualGenerated.K0.cnum 40 k) = 17551928240664 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 11 40
    fullFactorRow11 fullFactorRow40 full_factor_row11_query full_factor_row40_query).trans
    (by decide +kernel)

theorem full_entry_11_40 :
    IntegerResidualGenerated.K0.EntryIdentity 11 40 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 11 40
    126720950987036340 13377152890728 17551928240664
    (full_gram_row11_query 40) (full_residual_row11_query 40)
    complete_dot_11_40 (by decide +kernel)

theorem complete_dot_11_41 :
    (∑ k, IntegerResidualGenerated.K0.cnum 11 k * IntegerResidualGenerated.K0.cnum 41 k) = 23843239736770 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 11 41
    fullFactorRow11 fullFactorRow41 full_factor_row11_query full_factor_row41_query).trans
    (by decide +kernel)

theorem full_entry_11_41 :
    IntegerResidualGenerated.K0.EntryIdentity 11 41 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 11 41
    172142765725633560 (-12758425593210) 23843239736770
    (full_gram_row11_query 41) (full_residual_row11_query 41)
    complete_dot_11_41 (by decide +kernel)

theorem complete_dot_11_42 :
    (∑ k, IntegerResidualGenerated.K0.cnum 11 k * IntegerResidualGenerated.K0.cnum 42 k) = 17551925794476 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 11 42
    fullFactorRow11 fullFactorRow42 full_factor_row11_query full_factor_row42_query).trans
    (by decide +kernel)

theorem full_entry_11_42 :
    IntegerResidualGenerated.K0.EntryIdentity 11 42 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 11 42
    126720950987036340 31038074966052 17551925794476
    (full_gram_row11_query 42) (full_residual_row11_query 42)
    complete_dot_11_42 (by decide +kernel)

theorem complete_dot_11_43 :
    (∑ k, IntegerResidualGenerated.K0.cnum 11 k * IntegerResidualGenerated.K0.cnum 43 k) = 23843240412169 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 11 43
    fullFactorRow11 fullFactorRow43 full_factor_row11_query full_factor_row43_query).trans
    (by decide +kernel)

theorem full_entry_11_43 :
    IntegerResidualGenerated.K0.EntryIdentity 11 43 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 11 43
    172142765725633560 (-17634653057637) 23843240412169
    (full_gram_row11_query 43) (full_residual_row11_query 43)
    complete_dot_11_43 (by decide +kernel)

theorem complete_dot_11_44 :
    (∑ k, IntegerResidualGenerated.K0.cnum 11 k * IntegerResidualGenerated.K0.cnum 44 k) = 57589063335423 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 11 44
    fullFactorRow11 fullFactorRow44 full_factor_row11_query full_factor_row44_query).trans
    (by decide +kernel)

theorem full_entry_11_44 :
    IntegerResidualGenerated.K0.EntryIdentity 11 44 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 11 44
    415779953383582884 (-11180794034979) 57589063335423
    (full_gram_row11_query 44) (full_residual_row11_query 44)
    complete_dot_11_44 (by decide +kernel)

theorem complete_dot_11_45 :
    (∑ k, IntegerResidualGenerated.K0.cnum 11 k * IntegerResidualGenerated.K0.cnum 45 k) = 57589063335423 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 11 45
    fullFactorRow11 fullFactorRow45 full_factor_row11_query full_factor_row45_query).trans
    (by decide +kernel)

theorem full_entry_11_45 :
    IntegerResidualGenerated.K0.EntryIdentity 11 45 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 11 45
    415779953383582884 (-11180794034979) 57589063335423
    (full_gram_row11_query 45) (full_residual_row11_query 45)
    complete_dot_11_45 (by decide +kernel)

theorem complete_dot_11_46 :
    (∑ k, IntegerResidualGenerated.K0.cnum 11 k * IntegerResidualGenerated.K0.cnum 46 k) = 57589063335423 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 11 46
    fullFactorRow11 fullFactorRow46 full_factor_row11_query full_factor_row46_query).trans
    (by decide +kernel)

theorem full_entry_11_46 :
    IntegerResidualGenerated.K0.EntryIdentity 11 46 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 11 46
    415779953383582884 (-11180794034979) 57589063335423
    (full_gram_row11_query 46) (full_residual_row11_query 46)
    complete_dot_11_46 (by decide +kernel)

theorem complete_dot_11_47 :
    (∑ k, IntegerResidualGenerated.K0.cnum 11 k * IntegerResidualGenerated.K0.cnum 47 k) = (-88279391073604) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 11 47
    fullFactorRow11 fullFactorRow47 full_factor_row11_query full_factor_row47_query).trans
    (by decide +kernel)

theorem full_entry_11_47 :
    IntegerResidualGenerated.K0.EntryIdentity 11 47 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 11 47
    (-637357154710120020) 9419527151892 (-88279391073604)
    (full_gram_row11_query 47) (full_residual_row11_query 47)
    complete_dot_11_47 (by decide +kernel)

theorem complete_dot_11_48 :
    (∑ k, IntegerResidualGenerated.K0.cnum 11 k * IntegerResidualGenerated.K0.cnum 48 k) = 23843239467422 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 11 48
    fullFactorRow11 fullFactorRow48 full_factor_row11_query full_factor_row48_query).trans
    (by decide +kernel)

theorem full_entry_11_48 :
    IntegerResidualGenerated.K0.EntryIdentity 11 48 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 11 48
    172142765725633560 (-10813794175206) 23843239467422
    (full_gram_row11_query 48) (full_residual_row11_query 48)
    complete_dot_11_48 (by decide +kernel)

theorem complete_dot_11_49 :
    (∑ k, IntegerResidualGenerated.K0.cnum 11 k * IntegerResidualGenerated.K0.cnum 49 k) = 23843235980697 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 11 49
    fullFactorRow11 fullFactorRow49 full_factor_row11_query full_factor_row49_query).trans
    (by decide +kernel)

theorem full_entry_11_49 :
    IntegerResidualGenerated.K0.EntryIdentity 11 49 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 11 49
    172142765725633560 14359568838219 23843235980697
    (full_gram_row11_query 49) (full_residual_row11_query 49)
    complete_dot_11_49 (by decide +kernel)

theorem complete_dot_11_50 :
    (∑ k, IntegerResidualGenerated.K0.cnum 11 k * IntegerResidualGenerated.K0.cnum 50 k) = 17551928240664 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 11 50
    fullFactorRow11 fullFactorRow50 full_factor_row11_query full_factor_row50_query).trans
    (by decide +kernel)

theorem full_entry_11_50 :
    IntegerResidualGenerated.K0.EntryIdentity 11 50 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 11 50
    126720950987036340 13377152890728 17551928240664
    (full_gram_row11_query 50) (full_residual_row11_query 50)
    complete_dot_11_50 (by decide +kernel)

theorem complete_dot_11_51 :
    (∑ k, IntegerResidualGenerated.K0.cnum 11 k * IntegerResidualGenerated.K0.cnum 51 k) = 23843239736770 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 11 51
    fullFactorRow11 fullFactorRow51 full_factor_row11_query full_factor_row51_query).trans
    (by decide +kernel)

theorem full_entry_11_51 :
    IntegerResidualGenerated.K0.EntryIdentity 11 51 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 11 51
    172142765725633560 (-12758425593210) 23843239736770
    (full_gram_row11_query 51) (full_residual_row11_query 51)
    complete_dot_11_51 (by decide +kernel)

theorem complete_dot_11_52 :
    (∑ k, IntegerResidualGenerated.K0.cnum 11 k * IntegerResidualGenerated.K0.cnum 52 k) = 17551925794476 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 11 52
    fullFactorRow11 fullFactorRow52 full_factor_row11_query full_factor_row52_query).trans
    (by decide +kernel)

theorem full_entry_11_52 :
    IntegerResidualGenerated.K0.EntryIdentity 11 52 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 11 52
    126720950987036340 31038074966052 17551925794476
    (full_gram_row11_query 52) (full_residual_row11_query 52)
    complete_dot_11_52 (by decide +kernel)

theorem complete_dot_11_53 :
    (∑ k, IntegerResidualGenerated.K0.cnum 11 k * IntegerResidualGenerated.K0.cnum 53 k) = 23843240412169 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 11 53
    fullFactorRow11 fullFactorRow53 full_factor_row11_query full_factor_row53_query).trans
    (by decide +kernel)

theorem full_entry_11_53 :
    IntegerResidualGenerated.K0.EntryIdentity 11 53 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 11 53
    172142765725633560 (-17634653057637) 23843240412169
    (full_gram_row11_query 53) (full_residual_row11_query 53)
    complete_dot_11_53 (by decide +kernel)

theorem complete_dot_11_54 :
    (∑ k, IntegerResidualGenerated.K0.cnum 11 k * IntegerResidualGenerated.K0.cnum 54 k) = 57589063335423 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 11 54
    fullFactorRow11 fullFactorRow54 full_factor_row11_query full_factor_row54_query).trans
    (by decide +kernel)

theorem full_entry_11_54 :
    IntegerResidualGenerated.K0.EntryIdentity 11 54 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 11 54
    415779953383582884 (-11180794034979) 57589063335423
    (full_gram_row11_query 54) (full_residual_row11_query 54)
    complete_dot_11_54 (by decide +kernel)

theorem complete_dot_11_55 :
    (∑ k, IntegerResidualGenerated.K0.cnum 11 k * IntegerResidualGenerated.K0.cnum 55 k) = 57589063335423 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 11 55
    fullFactorRow11 fullFactorRow55 full_factor_row11_query full_factor_row55_query).trans
    (by decide +kernel)

theorem full_entry_11_55 :
    IntegerResidualGenerated.K0.EntryIdentity 11 55 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 11 55
    415779953383582884 (-11180794034979) 57589063335423
    (full_gram_row11_query 55) (full_residual_row11_query 55)
    complete_dot_11_55 (by decide +kernel)

theorem complete_dot_11_56 :
    (∑ k, IntegerResidualGenerated.K0.cnum 11 k * IntegerResidualGenerated.K0.cnum 56 k) = 57589063335423 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 11 56
    fullFactorRow11 fullFactorRow56 full_factor_row11_query full_factor_row56_query).trans
    (by decide +kernel)

theorem full_entry_11_56 :
    IntegerResidualGenerated.K0.EntryIdentity 11 56 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 11 56
    415779953383582884 (-11180794034979) 57589063335423
    (full_gram_row11_query 56) (full_residual_row11_query 56)
    complete_dot_11_56 (by decide +kernel)

theorem complete_dot_11_57 :
    (∑ k, IntegerResidualGenerated.K0.cnum 11 k * IntegerResidualGenerated.K0.cnum 57 k) = (-88279391073604) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 11 57
    fullFactorRow11 fullFactorRow57 full_factor_row11_query full_factor_row57_query).trans
    (by decide +kernel)

theorem full_entry_11_57 :
    IntegerResidualGenerated.K0.EntryIdentity 11 57 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 11 57
    (-637357154710120020) 9419527151892 (-88279391073604)
    (full_gram_row11_query 57) (full_residual_row11_query 57)
    complete_dot_11_57 (by decide +kernel)

theorem complete_dot_11_58 :
    (∑ k, IntegerResidualGenerated.K0.cnum 11 k * IntegerResidualGenerated.K0.cnum 58 k) = 23843239467422 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 11 58
    fullFactorRow11 fullFactorRow58 full_factor_row11_query full_factor_row58_query).trans
    (by decide +kernel)

theorem full_entry_11_58 :
    IntegerResidualGenerated.K0.EntryIdentity 11 58 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 11 58
    172142765725633560 (-10813794175206) 23843239467422
    (full_gram_row11_query 58) (full_residual_row11_query 58)
    complete_dot_11_58 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
