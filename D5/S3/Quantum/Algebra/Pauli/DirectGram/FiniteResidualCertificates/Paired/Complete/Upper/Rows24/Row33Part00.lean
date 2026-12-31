/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows24/Row33Part00
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows24/Row33Part00.PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.complete_dot_33_33
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row56
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Gram.Row33
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Residual.Row33
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Pilot

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_dot_33_33 :
    (∑ k, IntegerResidualGenerated.H0.cnum 33 k * IntegerResidualGenerated.H0.cnum 33 k) = 538254958862718 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 33 33
    fullFactorRow33 fullFactorRow33 full_factor_row33_query full_factor_row33_query).trans
    (by decide +kernel)

theorem full_entry_33_33 :
    IntegerResidualGenerated.H0.EntryIdentity 33 33 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 33 33
    1033860157683250755 1917212296688942682 538254958862718
    (full_gram_row33_query 33) (full_residual_row33_query 33)
    complete_dot_33_33 (by decide +kernel)

theorem complete_dot_33_34 :
    (∑ k, IntegerResidualGenerated.H0.cnum 33 k * IntegerResidualGenerated.H0.cnum 34 k) = (-45535418121328) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 33 34
    fullFactorRow33 fullFactorRow34 full_factor_row33_query full_factor_row34_query).trans
    (by decide +kernel)

theorem full_entry_33_34 :
    IntegerResidualGenerated.H0.EntryIdentity 33 34 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 33 34
    (-87300526805747190) 22351880972928 (-45535418121328)
    (full_gram_row33_query 34) (full_residual_row33_query 34)
    complete_dot_33_34 (by decide +kernel)

theorem complete_dot_33_35 :
    (∑ k, IntegerResidualGenerated.H0.cnum 33 k * IntegerResidualGenerated.H0.cnum 35 k) = (-45535416672872) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 33 35
    fullFactorRow33 fullFactorRow35 full_factor_row33_query full_factor_row35_query).trans
    (by decide +kernel)

theorem full_entry_33_35 :
    IntegerResidualGenerated.H0.EntryIdentity 33 35 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 33 35
    (-87300526805747190) 19574899681272 (-45535416672872)
    (full_gram_row33_query 35) (full_residual_row33_query 35)
    complete_dot_33_35 (by decide +kernel)

theorem complete_dot_33_36 :
    (∑ k, IntegerResidualGenerated.H0.cnum 33 k * IntegerResidualGenerated.H0.cnum 36 k) = (-45535414239688) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 33 36
    fullFactorRow33 fullFactorRow36 full_factor_row33_query full_factor_row36_query).trans
    (by decide +kernel)

theorem full_entry_33_36 :
    IntegerResidualGenerated.H0.EntryIdentity 33 36 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 33 36
    (-87300526805747190) 14909996883288 (-45535414239688)
    (full_gram_row33_query 36) (full_residual_row33_query 36)
    complete_dot_33_36 (by decide +kernel)

theorem complete_dot_33_37 :
    (∑ k, IntegerResidualGenerated.H0.cnum 33 k * IntegerResidualGenerated.H0.cnum 37 k) = (-94683523688268) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 33 37
    fullFactorRow33 fullFactorRow37 full_factor_row33_query full_factor_row37_query).trans
    (by decide +kernel)

theorem full_entry_33_37 :
    IntegerResidualGenerated.H0.EntryIdentity 33 37 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 33 37
    (-181527332438635040) 13860036057868 (-94683523688268)
    (full_gram_row33_query 37) (full_residual_row33_query 37)
    complete_dot_33_37 (by decide +kernel)

theorem complete_dot_33_38 :
    (∑ k, IntegerResidualGenerated.H0.cnum 33 k * IntegerResidualGenerated.H0.cnum 38 k) = 984642835947 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 33 38
    fullFactorRow33 fullFactorRow38 full_factor_row33_query full_factor_row38_query).trans
    (by decide +kernel)

theorem full_entry_33_38 :
    IntegerResidualGenerated.H0.EntryIdentity 33 38 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 33 38
    1887770547152490 12317432065653 984642835947
    (full_gram_row33_query 38) (full_residual_row33_query 38)
    complete_dot_33_38 (by decide +kernel)

theorem complete_dot_33_39 :
    (∑ k, IntegerResidualGenerated.H0.cnum 33 k * IntegerResidualGenerated.H0.cnum 39 k) = 984656584617 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 33 39
    fullFactorRow33 fullFactorRow39 full_factor_row33_query full_factor_row39_query).trans
    (by decide +kernel)

theorem full_entry_33_39 :
    IntegerResidualGenerated.H0.EntryIdentity 33 39 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 33 39
    1887770547152490 (-14041531807017) 984656584617
    (full_gram_row33_query 39) (full_residual_row33_query 39)
    complete_dot_33_39 (by decide +kernel)

theorem complete_dot_33_40 :
    (∑ k, IntegerResidualGenerated.H0.cnum 33 k * IntegerResidualGenerated.H0.cnum 40 k) = (-45535403892407) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 33 40
    fullFactorRow33 fullFactorRow40 full_factor_row33_query full_factor_row40_query).trans
    (by decide +kernel)

theorem full_entry_33_40 :
    IntegerResidualGenerated.H0.EntryIdentity 33 40 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 33 40
    (-87300526805747190) (-4927820597193) (-45535403892407)
    (full_gram_row33_query 40) (full_residual_row33_query 40)
    complete_dot_33_40 (by decide +kernel)

theorem complete_dot_33_41 :
    (∑ k, IntegerResidualGenerated.H0.cnum 33 k * IntegerResidualGenerated.H0.cnum 41 k) = (-78723916564869) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 33 41
    fullFactorRow33 fullFactorRow41 full_factor_row33_query full_factor_row41_query).trans
    (by decide +kernel)

theorem full_entry_33_41 :
    IntegerResidualGenerated.H0.EntryIdentity 33 41 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 33 41
    (-150929568841545780) 2720537631669 (-78723916564869)
    (full_gram_row33_query 41) (full_residual_row33_query 41)
    complete_dot_33_41 (by decide +kernel)

theorem complete_dot_33_42 :
    (∑ k, IntegerResidualGenerated.H0.cnum 33 k * IntegerResidualGenerated.H0.cnum 42 k) = (-78723916548154) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 33 42
    fullFactorRow33 fullFactorRow42 full_factor_row33_query full_factor_row42_query).trans
    (by decide +kernel)

theorem full_entry_33_42 :
    IntegerResidualGenerated.H0.EntryIdentity 33 42 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 33 42
    (-150929568841545780) 2688491616954 (-78723916548154)
    (full_gram_row33_query 42) (full_residual_row33_query 42)
    complete_dot_33_42 (by decide +kernel)

theorem complete_dot_33_43 :
    (∑ k, IntegerResidualGenerated.H0.cnum 33 k * IntegerResidualGenerated.H0.cnum 43 k) = (-78723916387092) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 33 43
    fullFactorRow33 fullFactorRow43 full_factor_row33_query full_factor_row43_query).trans
    (by decide +kernel)

theorem full_entry_33_43 :
    IntegerResidualGenerated.H0.EntryIdentity 33 43 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 33 43
    (-150929568841545780) 2379703389492 (-78723916387092)
    (full_gram_row33_query 43) (full_residual_row33_query 43)
    complete_dot_33_43 (by decide +kernel)

theorem complete_dot_33_44 :
    (∑ k, IntegerResidualGenerated.H0.cnum 33 k * IntegerResidualGenerated.H0.cnum 44 k) = 984652268866 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 33 44
    fullFactorRow33 fullFactorRow44 full_factor_row33_query full_factor_row44_query).trans
    (by decide +kernel)

theorem full_entry_33_44 :
    IntegerResidualGenerated.H0.EntryIdentity 33 44 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 33 44
    1887770547152490 (-5767369674066) 984652268866
    (full_gram_row33_query 44) (full_residual_row33_query 44)
    complete_dot_33_44 (by decide +kernel)

theorem complete_dot_33_45 :
    (∑ k, IntegerResidualGenerated.H0.cnum 33 k * IntegerResidualGenerated.H0.cnum 45 k) = 984647705897 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 33 45
    fullFactorRow33 fullFactorRow45 full_factor_row33_query full_factor_row45_query).trans
    (by decide +kernel)

theorem full_entry_33_45 :
    IntegerResidualGenerated.H0.EntryIdentity 33 45 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 33 45
    1887770547152490 2980759055703 984647705897
    (full_gram_row33_query 45) (full_residual_row33_query 45)
    complete_dot_33_45 (by decide +kernel)

theorem complete_dot_33_46 :
    (∑ k, IntegerResidualGenerated.H0.cnum 33 k * IntegerResidualGenerated.H0.cnum 46 k) = (-45535406241002) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 33 46
    fullFactorRow33 fullFactorRow46 full_factor_row33_query full_factor_row46_query).trans
    (by decide +kernel)

theorem full_entry_33_46 :
    IntegerResidualGenerated.H0.EntryIdentity 33 46 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 33 46
    (-87300526805747190) (-425091914598) (-45535406241002)
    (full_gram_row33_query 46) (full_residual_row33_query 46)
    complete_dot_33_46 (by decide +kernel)

theorem complete_dot_33_47 :
    (∑ k, IntegerResidualGenerated.H0.cnum 33 k * IntegerResidualGenerated.H0.cnum 47 k) = (-94683523688268) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 33 47
    fullFactorRow33 fullFactorRow47 full_factor_row33_query full_factor_row47_query).trans
    (by decide +kernel)

theorem full_entry_33_47 :
    IntegerResidualGenerated.H0.EntryIdentity 33 47 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 33 47
    (-181527332438635040) 13860036057868 (-94683523688268)
    (full_gram_row33_query 47) (full_residual_row33_query 47)
    complete_dot_33_47 (by decide +kernel)

theorem complete_dot_33_48 :
    (∑ k, IntegerResidualGenerated.H0.cnum 33 k * IntegerResidualGenerated.H0.cnum 48 k) = 984642835947 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 33 48
    fullFactorRow33 fullFactorRow48 full_factor_row33_query full_factor_row48_query).trans
    (by decide +kernel)

theorem full_entry_33_48 :
    IntegerResidualGenerated.H0.EntryIdentity 33 48 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 33 48
    1887770547152490 12317432065653 984642835947
    (full_gram_row33_query 48) (full_residual_row33_query 48)
    complete_dot_33_48 (by decide +kernel)

theorem complete_dot_33_49 :
    (∑ k, IntegerResidualGenerated.H0.cnum 33 k * IntegerResidualGenerated.H0.cnum 49 k) = 984656584617 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 33 49
    fullFactorRow33 fullFactorRow49 full_factor_row33_query full_factor_row49_query).trans
    (by decide +kernel)

theorem full_entry_33_49 :
    IntegerResidualGenerated.H0.EntryIdentity 33 49 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 33 49
    1887770547152490 (-14041531807017) 984656584617
    (full_gram_row33_query 49) (full_residual_row33_query 49)
    complete_dot_33_49 (by decide +kernel)

theorem complete_dot_33_50 :
    (∑ k, IntegerResidualGenerated.H0.cnum 33 k * IntegerResidualGenerated.H0.cnum 50 k) = (-45535403892407) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 33 50
    fullFactorRow33 fullFactorRow50 full_factor_row33_query full_factor_row50_query).trans
    (by decide +kernel)

theorem full_entry_33_50 :
    IntegerResidualGenerated.H0.EntryIdentity 33 50 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 33 50
    (-87300526805747190) (-4927820597193) (-45535403892407)
    (full_gram_row33_query 50) (full_residual_row33_query 50)
    complete_dot_33_50 (by decide +kernel)

theorem complete_dot_33_51 :
    (∑ k, IntegerResidualGenerated.H0.cnum 33 k * IntegerResidualGenerated.H0.cnum 51 k) = (-78723916564869) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 33 51
    fullFactorRow33 fullFactorRow51 full_factor_row33_query full_factor_row51_query).trans
    (by decide +kernel)

theorem full_entry_33_51 :
    IntegerResidualGenerated.H0.EntryIdentity 33 51 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 33 51
    (-150929568841545780) 2720537631669 (-78723916564869)
    (full_gram_row33_query 51) (full_residual_row33_query 51)
    complete_dot_33_51 (by decide +kernel)

theorem complete_dot_33_52 :
    (∑ k, IntegerResidualGenerated.H0.cnum 33 k * IntegerResidualGenerated.H0.cnum 52 k) = (-78723916548154) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 33 52
    fullFactorRow33 fullFactorRow52 full_factor_row33_query full_factor_row52_query).trans
    (by decide +kernel)

theorem full_entry_33_52 :
    IntegerResidualGenerated.H0.EntryIdentity 33 52 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 33 52
    (-150929568841545780) 2688491616954 (-78723916548154)
    (full_gram_row33_query 52) (full_residual_row33_query 52)
    complete_dot_33_52 (by decide +kernel)

theorem complete_dot_33_53 :
    (∑ k, IntegerResidualGenerated.H0.cnum 33 k * IntegerResidualGenerated.H0.cnum 53 k) = (-78723916387092) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 33 53
    fullFactorRow33 fullFactorRow53 full_factor_row33_query full_factor_row53_query).trans
    (by decide +kernel)

theorem full_entry_33_53 :
    IntegerResidualGenerated.H0.EntryIdentity 33 53 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 33 53
    (-150929568841545780) 2379703389492 (-78723916387092)
    (full_gram_row33_query 53) (full_residual_row33_query 53)
    complete_dot_33_53 (by decide +kernel)

theorem complete_dot_33_54 :
    (∑ k, IntegerResidualGenerated.H0.cnum 33 k * IntegerResidualGenerated.H0.cnum 54 k) = 984652268866 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 33 54
    fullFactorRow33 fullFactorRow54 full_factor_row33_query full_factor_row54_query).trans
    (by decide +kernel)

theorem full_entry_33_54 :
    IntegerResidualGenerated.H0.EntryIdentity 33 54 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 33 54
    1887770547152490 (-5767369674066) 984652268866
    (full_gram_row33_query 54) (full_residual_row33_query 54)
    complete_dot_33_54 (by decide +kernel)

theorem complete_dot_33_55 :
    (∑ k, IntegerResidualGenerated.H0.cnum 33 k * IntegerResidualGenerated.H0.cnum 55 k) = 984647705897 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 33 55
    fullFactorRow33 fullFactorRow55 full_factor_row33_query full_factor_row55_query).trans
    (by decide +kernel)

theorem full_entry_33_55 :
    IntegerResidualGenerated.H0.EntryIdentity 33 55 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 33 55
    1887770547152490 2980759055703 984647705897
    (full_gram_row33_query 55) (full_residual_row33_query 55)
    complete_dot_33_55 (by decide +kernel)

theorem complete_dot_33_56 :
    (∑ k, IntegerResidualGenerated.H0.cnum 33 k * IntegerResidualGenerated.H0.cnum 56 k) = (-45535406241002) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 33 56
    fullFactorRow33 fullFactorRow56 full_factor_row33_query full_factor_row56_query).trans
    (by decide +kernel)

theorem full_entry_33_56 :
    IntegerResidualGenerated.H0.EntryIdentity 33 56 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 33 56
    (-87300526805747190) (-425091914598) (-45535406241002)
    (full_gram_row33_query 56) (full_residual_row33_query 56)
    complete_dot_33_56 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_33_33 :
    (∑ k, IntegerResidualGenerated.K0.cnum 33 k * IntegerResidualGenerated.K0.cnum 33 k) = 159745020576305 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 33 33
    fullFactorRow33 fullFactorRow33 full_factor_row33_query full_factor_row33_query).trans
    (by decide +kernel)

theorem full_entry_33_33 :
    IntegerResidualGenerated.K0.EntryIdentity 33 33 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 33 33
    1160542665345899385 7219878904648106235 159745020576305
    (full_gram_row33_query 33) (full_residual_row33_query 33)
    complete_dot_33_33 (by decide +kernel)

theorem complete_dot_33_34 :
    (∑ k, IntegerResidualGenerated.K0.cnum 33 k * IntegerResidualGenerated.K0.cnum 34 k) = 17551927016639 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 33 34
    fullFactorRow33 fullFactorRow34 full_factor_row33_query full_factor_row34_query).trans
    (by decide +kernel)

theorem full_entry_33_34 :
    IntegerResidualGenerated.K0.EntryIdentity 33 34 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 33 34
    126720950987036340 22214335537053 17551927016639
    (full_gram_row33_query 34) (full_residual_row33_query 34)
    complete_dot_33_34 (by decide +kernel)

theorem complete_dot_33_35 :
    (∑ k, IntegerResidualGenerated.K0.cnum 33 k * IntegerResidualGenerated.K0.cnum 35 k) = 17551930143437 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 33 35
    fullFactorRow33 fullFactorRow35 full_factor_row33_query full_factor_row35_query).trans
    (by decide +kernel)

theorem full_entry_33_35 :
    IntegerResidualGenerated.K0.EntryIdentity 33 35 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 33 35
    126720950987036340 (-360436239801) 17551930143437
    (full_gram_row33_query 35) (full_residual_row33_query 35)
    complete_dot_33_35 (by decide +kernel)

theorem complete_dot_33_36 :
    (∑ k, IntegerResidualGenerated.K0.cnum 33 k * IntegerResidualGenerated.K0.cnum 36 k) = 17551925022144 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 33 36
    fullFactorRow33 fullFactorRow36 full_factor_row33_query full_factor_row36_query).trans
    (by decide +kernel)

theorem full_entry_33_36 :
    IntegerResidualGenerated.K0.EntryIdentity 33 36 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 33 36
    126720950987036340 36614136686688 17551925022144
    (full_gram_row33_query 36) (full_residual_row33_query 36)
    complete_dot_33_36 (by decide +kernel)

theorem complete_dot_33_37 :
    (∑ k, IntegerResidualGenerated.K0.cnum 33 k * IntegerResidualGenerated.K0.cnum 37 k) = (-88279385775521) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 33 37
    fullFactorRow33 fullFactorRow37 full_factor_row33_query full_factor_row37_query).trans
    (by decide +kernel)

theorem full_entry_33_37 :
    IntegerResidualGenerated.K0.EntryIdentity 33 37 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 33 37
    (-637357154710120020) (-28831429443267) (-88279385775521)
    (full_gram_row33_query 37) (full_residual_row33_query 37)
    complete_dot_33_37 (by decide +kernel)

theorem complete_dot_33_38 :
    (∑ k, IntegerResidualGenerated.K0.cnum 33 k * IntegerResidualGenerated.K0.cnum 38 k) = 23843238847114 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 33 38
    fullFactorRow33 fullFactorRow38 full_factor_row33_query full_factor_row38_query).trans
    (by decide +kernel)

theorem full_entry_33_38 :
    IntegerResidualGenerated.K0.EntryIdentity 33 38 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 33 38
    172142765725633560 (-6335311225122) 23843238847114
    (full_gram_row33_query 38) (full_residual_row33_query 38)
    complete_dot_33_38 (by decide +kernel)

theorem complete_dot_33_39 :
    (∑ k, IntegerResidualGenerated.K0.cnum 33 k * IntegerResidualGenerated.K0.cnum 39 k) = 23843240604880 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 33 39
    fullFactorRow33 fullFactorRow39 full_factor_row33_query full_factor_row39_query).trans
    (by decide +kernel)

theorem full_entry_33_39 :
    IntegerResidualGenerated.K0.EntryIdentity 33 39 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 33 39
    172142765725633560 (-19025982732240) 23843240604880
    (full_gram_row33_query 39) (full_residual_row33_query 39)
    complete_dot_33_39 (by decide +kernel)

theorem complete_dot_33_40 :
    (∑ k, IntegerResidualGenerated.K0.cnum 33 k * IntegerResidualGenerated.K0.cnum 40 k) = 17551927686829 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 33 40
    fullFactorRow33 fullFactorRow40 full_factor_row33_query full_factor_row40_query).trans
    (by decide +kernel)

theorem full_entry_33_40 :
    IntegerResidualGenerated.K0.EntryIdentity 33 40 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 33 40
    126720950987036340 17375715870183 17551927686829
    (full_gram_row33_query 40) (full_residual_row33_query 40)
    complete_dot_33_40 (by decide +kernel)

theorem complete_dot_33_41 :
    (∑ k, IntegerResidualGenerated.K0.cnum 33 k * IntegerResidualGenerated.K0.cnum 41 k) = 57589058141018 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 33 41
    fullFactorRow33 fullFactorRow41 full_factor_row33_query full_factor_row41_query).trans
    (by decide +kernel)

theorem full_entry_33_41 :
    IntegerResidualGenerated.K0.EntryIdentity 33 41 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 33 41
    415779953383582884 26321630935086 57589058141018
    (full_gram_row33_query 41) (full_residual_row33_query 41)
    complete_dot_33_41 (by decide +kernel)

theorem complete_dot_33_42 :
    (∑ k, IntegerResidualGenerated.K0.cnum 33 k * IntegerResidualGenerated.K0.cnum 42 k) = 57589063058981 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 33 42
    fullFactorRow33 fullFactorRow42 full_factor_row33_query full_factor_row42_query).trans
    (by decide +kernel)

theorem full_entry_33_42 :
    IntegerResidualGenerated.K0.EntryIdentity 33 42 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 33 42
    415779953383582884 (-9184945547313) 57589063058981
    (full_gram_row33_query 42) (full_residual_row33_query 42)
    complete_dot_33_42 (by decide +kernel)

theorem complete_dot_33_43 :
    (∑ k, IntegerResidualGenerated.K0.cnum 33 k * IntegerResidualGenerated.K0.cnum 43 k) = 57589063055518 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 33 43
    fullFactorRow33 fullFactorRow43 full_factor_row33_query full_factor_row43_query).trans
    (by decide +kernel)

theorem full_entry_33_43 :
    IntegerResidualGenerated.K0.EntryIdentity 33 43 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 33 43
    415779953383582884 (-9159943473414) 57589063055518
    (full_gram_row33_query 43) (full_residual_row33_query 43)
    complete_dot_33_43 (by decide +kernel)

theorem complete_dot_33_44 :
    (∑ k, IntegerResidualGenerated.K0.cnum 33 k * IntegerResidualGenerated.K0.cnum 44 k) = 23843234313390 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 33 44
    fullFactorRow33 fullFactorRow44 full_factor_row33_query full_factor_row44_query).trans
    (by decide +kernel)

theorem full_entry_33_44 :
    IntegerResidualGenerated.K0.EntryIdentity 33 44 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 33 44
    172142765725633560 26397146899530 23843234313390
    (full_gram_row33_query 44) (full_residual_row33_query 44)
    complete_dot_33_44 (by decide +kernel)

theorem complete_dot_33_45 :
    (∑ k, IntegerResidualGenerated.K0.cnum 33 k * IntegerResidualGenerated.K0.cnum 45 k) = 23843237279666 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 33 45
    fullFactorRow33 fullFactorRow45 full_factor_row33_query full_factor_row45_query).trans
    (by decide +kernel)

theorem full_entry_33_45 :
    IntegerResidualGenerated.K0.EntryIdentity 33 45 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 33 45
    172142765725633560 4981307524182 23843237279666
    (full_gram_row33_query 45) (full_residual_row33_query 45)
    complete_dot_33_45 (by decide +kernel)

theorem complete_dot_33_46 :
    (∑ k, IntegerResidualGenerated.K0.cnum 33 k * IntegerResidualGenerated.K0.cnum 46 k) = 17551930907412 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 33 46
    fullFactorRow33 fullFactorRow46 full_factor_row33_query full_factor_row46_query).trans
    (by decide +kernel)

theorem full_entry_33_46 :
    IntegerResidualGenerated.K0.EntryIdentity 33 46 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 33 46
    126720950987036340 (-5876162317476) 17551930907412
    (full_gram_row33_query 46) (full_residual_row33_query 46)
    complete_dot_33_46 (by decide +kernel)

theorem complete_dot_33_47 :
    (∑ k, IntegerResidualGenerated.K0.cnum 33 k * IntegerResidualGenerated.K0.cnum 47 k) = (-88279385775521) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 33 47
    fullFactorRow33 fullFactorRow47 full_factor_row33_query full_factor_row47_query).trans
    (by decide +kernel)

theorem full_entry_33_47 :
    IntegerResidualGenerated.K0.EntryIdentity 33 47 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 33 47
    (-637357154710120020) (-28831429443267) (-88279385775521)
    (full_gram_row33_query 47) (full_residual_row33_query 47)
    complete_dot_33_47 (by decide +kernel)

theorem complete_dot_33_48 :
    (∑ k, IntegerResidualGenerated.K0.cnum 33 k * IntegerResidualGenerated.K0.cnum 48 k) = 23843238847114 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 33 48
    fullFactorRow33 fullFactorRow48 full_factor_row33_query full_factor_row48_query).trans
    (by decide +kernel)

theorem full_entry_33_48 :
    IntegerResidualGenerated.K0.EntryIdentity 33 48 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 33 48
    172142765725633560 (-6335311225122) 23843238847114
    (full_gram_row33_query 48) (full_residual_row33_query 48)
    complete_dot_33_48 (by decide +kernel)

theorem complete_dot_33_49 :
    (∑ k, IntegerResidualGenerated.K0.cnum 33 k * IntegerResidualGenerated.K0.cnum 49 k) = 23843240604880 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 33 49
    fullFactorRow33 fullFactorRow49 full_factor_row33_query full_factor_row49_query).trans
    (by decide +kernel)

theorem full_entry_33_49 :
    IntegerResidualGenerated.K0.EntryIdentity 33 49 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 33 49
    172142765725633560 (-19025982732240) 23843240604880
    (full_gram_row33_query 49) (full_residual_row33_query 49)
    complete_dot_33_49 (by decide +kernel)

theorem complete_dot_33_50 :
    (∑ k, IntegerResidualGenerated.K0.cnum 33 k * IntegerResidualGenerated.K0.cnum 50 k) = 17551927686829 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 33 50
    fullFactorRow33 fullFactorRow50 full_factor_row33_query full_factor_row50_query).trans
    (by decide +kernel)

theorem full_entry_33_50 :
    IntegerResidualGenerated.K0.EntryIdentity 33 50 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 33 50
    126720950987036340 17375715870183 17551927686829
    (full_gram_row33_query 50) (full_residual_row33_query 50)
    complete_dot_33_50 (by decide +kernel)

theorem complete_dot_33_51 :
    (∑ k, IntegerResidualGenerated.K0.cnum 33 k * IntegerResidualGenerated.K0.cnum 51 k) = 57589058141018 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 33 51
    fullFactorRow33 fullFactorRow51 full_factor_row33_query full_factor_row51_query).trans
    (by decide +kernel)

theorem full_entry_33_51 :
    IntegerResidualGenerated.K0.EntryIdentity 33 51 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 33 51
    415779953383582884 26321630935086 57589058141018
    (full_gram_row33_query 51) (full_residual_row33_query 51)
    complete_dot_33_51 (by decide +kernel)

theorem complete_dot_33_52 :
    (∑ k, IntegerResidualGenerated.K0.cnum 33 k * IntegerResidualGenerated.K0.cnum 52 k) = 57589063058981 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 33 52
    fullFactorRow33 fullFactorRow52 full_factor_row33_query full_factor_row52_query).trans
    (by decide +kernel)

theorem full_entry_33_52 :
    IntegerResidualGenerated.K0.EntryIdentity 33 52 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 33 52
    415779953383582884 (-9184945547313) 57589063058981
    (full_gram_row33_query 52) (full_residual_row33_query 52)
    complete_dot_33_52 (by decide +kernel)

theorem complete_dot_33_53 :
    (∑ k, IntegerResidualGenerated.K0.cnum 33 k * IntegerResidualGenerated.K0.cnum 53 k) = 57589063055518 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 33 53
    fullFactorRow33 fullFactorRow53 full_factor_row33_query full_factor_row53_query).trans
    (by decide +kernel)

theorem full_entry_33_53 :
    IntegerResidualGenerated.K0.EntryIdentity 33 53 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 33 53
    415779953383582884 (-9159943473414) 57589063055518
    (full_gram_row33_query 53) (full_residual_row33_query 53)
    complete_dot_33_53 (by decide +kernel)

theorem complete_dot_33_54 :
    (∑ k, IntegerResidualGenerated.K0.cnum 33 k * IntegerResidualGenerated.K0.cnum 54 k) = 23843234313390 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 33 54
    fullFactorRow33 fullFactorRow54 full_factor_row33_query full_factor_row54_query).trans
    (by decide +kernel)

theorem full_entry_33_54 :
    IntegerResidualGenerated.K0.EntryIdentity 33 54 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 33 54
    172142765725633560 26397146899530 23843234313390
    (full_gram_row33_query 54) (full_residual_row33_query 54)
    complete_dot_33_54 (by decide +kernel)

theorem complete_dot_33_55 :
    (∑ k, IntegerResidualGenerated.K0.cnum 33 k * IntegerResidualGenerated.K0.cnum 55 k) = 23843237279666 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 33 55
    fullFactorRow33 fullFactorRow55 full_factor_row33_query full_factor_row55_query).trans
    (by decide +kernel)

theorem full_entry_33_55 :
    IntegerResidualGenerated.K0.EntryIdentity 33 55 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 33 55
    172142765725633560 4981307524182 23843237279666
    (full_gram_row33_query 55) (full_residual_row33_query 55)
    complete_dot_33_55 (by decide +kernel)

theorem complete_dot_33_56 :
    (∑ k, IntegerResidualGenerated.K0.cnum 33 k * IntegerResidualGenerated.K0.cnum 56 k) = 17551930907412 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 33 56
    fullFactorRow33 fullFactorRow56 full_factor_row33_query full_factor_row56_query).trans
    (by decide +kernel)

theorem full_entry_33_56 :
    IntegerResidualGenerated.K0.EntryIdentity 33 56 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 33 56
    126720950987036340 (-5876162317476) 17551930907412
    (full_gram_row33_query 56) (full_residual_row33_query 56)
    complete_dot_33_56 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
