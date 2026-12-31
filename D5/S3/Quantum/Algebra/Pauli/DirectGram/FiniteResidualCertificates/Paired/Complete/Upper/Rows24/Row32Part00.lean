/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows24/Row32Part00
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows24/Row32Part00.PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.complete_dot_32_32
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row32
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Gram.Row32
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Residual.Row32
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Pilot

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_dot_32_32 :
    (∑ k, IntegerResidualGenerated.H0.cnum 32 k * IntegerResidualGenerated.H0.cnum 32 k) = 538254968012892 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 32 32
    fullFactorRow32 fullFactorRow32 full_factor_row32_query full_factor_row32_query).trans
    (by decide +kernel)

theorem full_entry_32_32 :
    IntegerResidualGenerated.H0.EntryIdentity 32 32 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 32 32
    1033860157683250755 1917194753966199708 538254968012892
    (full_gram_row32_query 32) (full_residual_row32_query 32)
    complete_dot_32_32 (by decide +kernel)

theorem complete_dot_32_33 :
    (∑ k, IntegerResidualGenerated.H0.cnum 32 k * IntegerResidualGenerated.H0.cnum 33 k) = 345935832741848 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 32 33
    fullFactorRow32 fullFactorRow33 full_factor_row32_query full_factor_row33_query).trans
    (by decide +kernel)

theorem full_entry_32_33 :
    IntegerResidualGenerated.H0.EntryIdentity 32 33 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 32 33
    663228514322475860 (-10146027867448) 345935832741848
    (full_gram_row32_query 33) (full_residual_row32_query 33)
    complete_dot_32_33 (by decide +kernel)

theorem complete_dot_32_34 :
    (∑ k, IntegerResidualGenerated.H0.cnum 32 k * IntegerResidualGenerated.H0.cnum 34 k) = (-45535408633884) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 32 34
    fullFactorRow32 fullFactorRow34 full_factor_row32_query full_factor_row34_query).trans
    (by decide +kernel)

theorem full_entry_32_34 :
    IntegerResidualGenerated.H0.EntryIdentity 32 34 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 32 34
    (-87300526805747190) 4162543848684 (-45535408633884)
    (full_gram_row32_query 34) (full_residual_row32_query 34)
    complete_dot_32_34 (by decide +kernel)

theorem complete_dot_32_35 :
    (∑ k, IntegerResidualGenerated.H0.cnum 32 k * IntegerResidualGenerated.H0.cnum 35 k) = (-45535410447517) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 32 35
    fullFactorRow32 fullFactorRow35 full_factor_row32_query full_factor_row35_query).trans
    (by decide +kernel)

theorem full_entry_32_35 :
    IntegerResidualGenerated.H0.EntryIdentity 32 35 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 32 35
    (-87300526805747190) 7639642849917 (-45535410447517)
    (full_gram_row32_query 35) (full_residual_row32_query 35)
    complete_dot_32_35 (by decide +kernel)

theorem complete_dot_32_36 :
    (∑ k, IntegerResidualGenerated.H0.cnum 32 k * IntegerResidualGenerated.H0.cnum 36 k) = (-45535408621120) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 32 36
    fullFactorRow32 fullFactorRow36 full_factor_row32_query full_factor_row36_query).trans
    (by decide +kernel)

theorem full_entry_32_36 :
    IntegerResidualGenerated.H0.EntryIdentity 32 36 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 32 36
    (-87300526805747190) 4138072695120 (-45535408621120)
    (full_gram_row32_query 36) (full_residual_row32_query 36)
    complete_dot_32_36 (by decide +kernel)

theorem complete_dot_32_37 :
    (∑ k, IntegerResidualGenerated.H0.cnum 32 k * IntegerResidualGenerated.H0.cnum 37 k) = (-94683516680990) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 32 37
    fullFactorRow32 fullFactorRow37 full_factor_row32_query full_factor_row37_query).trans
    (by decide +kernel)

theorem full_entry_32_37 :
    IntegerResidualGenerated.H0.EntryIdentity 32 37 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 32 37
    (-181527332438635040) 425675668990 (-94683516680990)
    (full_gram_row32_query 37) (full_residual_row32_query 37)
    complete_dot_32_37 (by decide +kernel)

theorem complete_dot_32_38 :
    (∑ k, IntegerResidualGenerated.H0.cnum 32 k * IntegerResidualGenerated.H0.cnum 38 k) = 984643824782 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 32 38
    fullFactorRow32 fullFactorRow38 full_factor_row32_query full_factor_row38_query).trans
    (by decide +kernel)

theorem full_entry_32_38 :
    IntegerResidualGenerated.H0.EntryIdentity 32 38 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 32 38
    1887770547152490 10421636614818 984643824782
    (full_gram_row32_query 38) (full_residual_row32_query 38)
    complete_dot_32_38 (by decide +kernel)

theorem complete_dot_32_39 :
    (∑ k, IntegerResidualGenerated.H0.cnum 32 k * IntegerResidualGenerated.H0.cnum 39 k) = (-45535403040915) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 32 39
    fullFactorRow32 fullFactorRow39 full_factor_row32_query full_factor_row39_query).trans
    (by decide +kernel)

theorem full_entry_32_39 :
    IntegerResidualGenerated.H0.EntryIdentity 32 39 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 32 39
    (-87300526805747190) (-6560301911085) (-45535403040915)
    (full_gram_row32_query 39) (full_residual_row32_query 39)
    complete_dot_32_39 (by decide +kernel)

theorem complete_dot_32_40 :
    (∑ k, IntegerResidualGenerated.H0.cnum 32 k * IntegerResidualGenerated.H0.cnum 40 k) = 984664396375 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 32 40
    fullFactorRow32 fullFactorRow40 full_factor_row32_query full_factor_row40_query).trans
    (by decide +kernel)

theorem full_entry_32_40 :
    IntegerResidualGenerated.H0.EntryIdentity 32 40 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 32 40
    1887770547152490 (-29018242056375) 984664396375
    (full_gram_row32_query 40) (full_residual_row32_query 40)
    complete_dot_32_40 (by decide +kernel)

theorem complete_dot_32_41 :
    (∑ k, IntegerResidualGenerated.H0.cnum 32 k * IntegerResidualGenerated.H0.cnum 41 k) = (-78723917651734) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 32 41
    fullFactorRow32 fullFactorRow41 full_factor_row32_query full_factor_row41_query).trans
    (by decide +kernel)

theorem full_entry_32_41 :
    IntegerResidualGenerated.H0.EntryIdentity 32 41 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 32 41
    (-150929568841545780) 4804276296534 (-78723917651734)
    (full_gram_row32_query 41) (full_residual_row32_query 41)
    complete_dot_32_41 (by decide +kernel)

theorem complete_dot_32_42 :
    (∑ k, IntegerResidualGenerated.H0.cnum 32 k * IntegerResidualGenerated.H0.cnum 42 k) = (-78723920897108) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 32 42
    fullFactorRow32 fullFactorRow42 full_factor_row32_query full_factor_row42_query).trans
    (by decide +kernel)

theorem full_entry_32_42 :
    IntegerResidualGenerated.H0.EntryIdentity 32 42 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 32 42
    (-150929568841545780) 11026310574708 (-78723920897108)
    (full_gram_row32_query 42) (full_residual_row32_query 42)
    complete_dot_32_42 (by decide +kernel)

theorem complete_dot_32_43 :
    (∑ k, IntegerResidualGenerated.H0.cnum 32 k * IntegerResidualGenerated.H0.cnum 43 k) = (-78723921342833) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 32 43
    fullFactorRow32 fullFactorRow43 full_factor_row32_query full_factor_row43_query).trans
    (by decide +kernel)

theorem full_entry_32_43 :
    IntegerResidualGenerated.H0.EntryIdentity 32 43 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 32 43
    (-150929568841545780) 11880854990433 (-78723921342833)
    (full_gram_row32_query 43) (full_residual_row32_query 43)
    complete_dot_32_43 (by decide +kernel)

theorem complete_dot_32_44 :
    (∑ k, IntegerResidualGenerated.H0.cnum 32 k * IntegerResidualGenerated.H0.cnum 44 k) = 984648663295 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 32 44
    fullFactorRow32 fullFactorRow44 full_factor_row32_query full_factor_row44_query).trans
    (by decide +kernel)

theorem full_entry_32_44 :
    IntegerResidualGenerated.H0.EntryIdentity 32 44 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 32 44
    1887770547152490 1145234652705 984648663295
    (full_gram_row32_query 44) (full_residual_row32_query 44)
    complete_dot_32_44 (by decide +kernel)

theorem complete_dot_32_45 :
    (∑ k, IntegerResidualGenerated.H0.cnum 32 k * IntegerResidualGenerated.H0.cnum 45 k) = 984651963197 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 32 45
    fullFactorRow32 fullFactorRow45 full_factor_row32_query full_factor_row45_query).trans
    (by decide +kernel)

theorem full_entry_32_45 :
    IntegerResidualGenerated.H0.EntryIdentity 32 45 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 32 45
    1887770547152490 (-5181340761597) 984651963197
    (full_gram_row32_query 45) (full_residual_row32_query 45)
    complete_dot_32_45 (by decide +kernel)

theorem complete_dot_32_46 :
    (∑ k, IntegerResidualGenerated.H0.cnum 32 k * IntegerResidualGenerated.H0.cnum 46 k) = (-45535398749784) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 32 46
    fullFactorRow32 fullFactorRow46 full_factor_row32_query full_factor_row46_query).trans
    (by decide +kernel)

theorem full_entry_32_46 :
    IntegerResidualGenerated.H0.EntryIdentity 32 46 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 32 46
    (-87300526805747190) (-14787262555416) (-45535398749784)
    (full_gram_row32_query 46) (full_residual_row32_query 46)
    complete_dot_32_46 (by decide +kernel)

theorem complete_dot_32_47 :
    (∑ k, IntegerResidualGenerated.H0.cnum 32 k * IntegerResidualGenerated.H0.cnum 47 k) = (-94683516680990) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 32 47
    fullFactorRow32 fullFactorRow47 full_factor_row32_query full_factor_row47_query).trans
    (by decide +kernel)

theorem full_entry_32_47 :
    IntegerResidualGenerated.H0.EntryIdentity 32 47 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 32 47
    (-181527332438635040) 425675668990 (-94683516680990)
    (full_gram_row32_query 47) (full_residual_row32_query 47)
    complete_dot_32_47 (by decide +kernel)

theorem complete_dot_32_48 :
    (∑ k, IntegerResidualGenerated.H0.cnum 32 k * IntegerResidualGenerated.H0.cnum 48 k) = 984643824782 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 32 48
    fullFactorRow32 fullFactorRow48 full_factor_row32_query full_factor_row48_query).trans
    (by decide +kernel)

theorem full_entry_32_48 :
    IntegerResidualGenerated.H0.EntryIdentity 32 48 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 32 48
    1887770547152490 10421636614818 984643824782
    (full_gram_row32_query 48) (full_residual_row32_query 48)
    complete_dot_32_48 (by decide +kernel)

theorem complete_dot_32_49 :
    (∑ k, IntegerResidualGenerated.H0.cnum 32 k * IntegerResidualGenerated.H0.cnum 49 k) = (-45535403040915) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 32 49
    fullFactorRow32 fullFactorRow49 full_factor_row32_query full_factor_row49_query).trans
    (by decide +kernel)

theorem full_entry_32_49 :
    IntegerResidualGenerated.H0.EntryIdentity 32 49 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 32 49
    (-87300526805747190) (-6560301911085) (-45535403040915)
    (full_gram_row32_query 49) (full_residual_row32_query 49)
    complete_dot_32_49 (by decide +kernel)

theorem complete_dot_32_50 :
    (∑ k, IntegerResidualGenerated.H0.cnum 32 k * IntegerResidualGenerated.H0.cnum 50 k) = 984664396375 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 32 50
    fullFactorRow32 fullFactorRow50 full_factor_row32_query full_factor_row50_query).trans
    (by decide +kernel)

theorem full_entry_32_50 :
    IntegerResidualGenerated.H0.EntryIdentity 32 50 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 32 50
    1887770547152490 (-29018242056375) 984664396375
    (full_gram_row32_query 50) (full_residual_row32_query 50)
    complete_dot_32_50 (by decide +kernel)

theorem complete_dot_32_51 :
    (∑ k, IntegerResidualGenerated.H0.cnum 32 k * IntegerResidualGenerated.H0.cnum 51 k) = (-78723917651734) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 32 51
    fullFactorRow32 fullFactorRow51 full_factor_row32_query full_factor_row51_query).trans
    (by decide +kernel)

theorem full_entry_32_51 :
    IntegerResidualGenerated.H0.EntryIdentity 32 51 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 32 51
    (-150929568841545780) 4804276296534 (-78723917651734)
    (full_gram_row32_query 51) (full_residual_row32_query 51)
    complete_dot_32_51 (by decide +kernel)

theorem complete_dot_32_52 :
    (∑ k, IntegerResidualGenerated.H0.cnum 32 k * IntegerResidualGenerated.H0.cnum 52 k) = (-78723920897108) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 32 52
    fullFactorRow32 fullFactorRow52 full_factor_row32_query full_factor_row52_query).trans
    (by decide +kernel)

theorem full_entry_32_52 :
    IntegerResidualGenerated.H0.EntryIdentity 32 52 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 32 52
    (-150929568841545780) 11026310574708 (-78723920897108)
    (full_gram_row32_query 52) (full_residual_row32_query 52)
    complete_dot_32_52 (by decide +kernel)

theorem complete_dot_32_53 :
    (∑ k, IntegerResidualGenerated.H0.cnum 32 k * IntegerResidualGenerated.H0.cnum 53 k) = (-78723921342833) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 32 53
    fullFactorRow32 fullFactorRow53 full_factor_row32_query full_factor_row53_query).trans
    (by decide +kernel)

theorem full_entry_32_53 :
    IntegerResidualGenerated.H0.EntryIdentity 32 53 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 32 53
    (-150929568841545780) 11880854990433 (-78723921342833)
    (full_gram_row32_query 53) (full_residual_row32_query 53)
    complete_dot_32_53 (by decide +kernel)

theorem complete_dot_32_54 :
    (∑ k, IntegerResidualGenerated.H0.cnum 32 k * IntegerResidualGenerated.H0.cnum 54 k) = 984648663295 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 32 54
    fullFactorRow32 fullFactorRow54 full_factor_row32_query full_factor_row54_query).trans
    (by decide +kernel)

theorem full_entry_32_54 :
    IntegerResidualGenerated.H0.EntryIdentity 32 54 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 32 54
    1887770547152490 1145234652705 984648663295
    (full_gram_row32_query 54) (full_residual_row32_query 54)
    complete_dot_32_54 (by decide +kernel)

theorem complete_dot_32_55 :
    (∑ k, IntegerResidualGenerated.H0.cnum 32 k * IntegerResidualGenerated.H0.cnum 55 k) = 984651963197 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 32 55
    fullFactorRow32 fullFactorRow55 full_factor_row32_query full_factor_row55_query).trans
    (by decide +kernel)

theorem full_entry_32_55 :
    IntegerResidualGenerated.H0.EntryIdentity 32 55 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 32 55
    1887770547152490 (-5181340761597) 984651963197
    (full_gram_row32_query 55) (full_residual_row32_query 55)
    complete_dot_32_55 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_32_32 :
    (∑ k, IntegerResidualGenerated.K0.cnum 32 k * IntegerResidualGenerated.K0.cnum 32 k) = 159745037439836 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 32 32
    fullFactorRow32 fullFactorRow32 full_factor_row32_query full_factor_row32_query).trans
    (by decide +kernel)

theorem full_entry_32_32 :
    IntegerResidualGenerated.K0.EntryIdentity 32 32 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 32 32
    1160542665345899385 7219757153782307772 159745037439836
    (full_gram_row32_query 32) (full_residual_row32_query 32)
    complete_dot_32_32 (by decide +kernel)

theorem complete_dot_32_33 :
    (∑ k, IntegerResidualGenerated.K0.cnum 32 k * IntegerResidualGenerated.K0.cnum 33 k) = 90385132372586 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 32 33
    fullFactorRow32 fullFactorRow33 full_factor_row32_query full_factor_row33_query).trans
    (by decide +kernel)

theorem full_entry_32_33 :
    IntegerResidualGenerated.K0.EntryIdentity 32 33 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 32 33
    652560175251144105 36946121762022 90385132372586
    (full_gram_row32_query 33) (full_residual_row32_query 33)
    complete_dot_32_33 (by decide +kernel)

theorem complete_dot_32_34 :
    (∑ k, IntegerResidualGenerated.K0.cnum 32 k * IntegerResidualGenerated.K0.cnum 34 k) = 17551924520734 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 32 34
    fullFactorRow32 fullFactorRow34 full_factor_row32_query full_factor_row34_query).trans
    (by decide +kernel)

theorem full_entry_32_34 :
    IntegerResidualGenerated.K0.EntryIdentity 32 34 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 32 34
    126720950987036340 40234203066618 17551924520734
    (full_gram_row32_query 34) (full_residual_row32_query 34)
    complete_dot_32_34 (by decide +kernel)

theorem complete_dot_32_35 :
    (∑ k, IntegerResidualGenerated.K0.cnum 32 k * IntegerResidualGenerated.K0.cnum 35 k) = 17551928447853 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 32 35
    fullFactorRow32 fullFactorRow35 full_factor_row32_query full_factor_row35_query).trans
    (by decide +kernel)

theorem full_entry_32_35 :
    IntegerResidualGenerated.K0.EntryIdentity 32 35 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 32 35
    126720950987036340 11881295342631 17551928447853
    (full_gram_row32_query 35) (full_residual_row32_query 35)
    complete_dot_32_35 (by decide +kernel)

theorem complete_dot_32_36 :
    (∑ k, IntegerResidualGenerated.K0.cnum 32 k * IntegerResidualGenerated.K0.cnum 36 k) = 17551923012196 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 32 36
    fullFactorRow32 fullFactorRow36 full_factor_row32_query full_factor_row36_query).trans
    (by decide +kernel)

theorem full_entry_32_36 :
    IntegerResidualGenerated.K0.EntryIdentity 32 36 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 32 36
    126720950987036340 51125504988492 17551923012196
    (full_gram_row32_query 36) (full_residual_row32_query 36)
    complete_dot_32_36 (by decide +kernel)

theorem complete_dot_32_37 :
    (∑ k, IntegerResidualGenerated.K0.cnum 32 k * IntegerResidualGenerated.K0.cnum 37 k) = (-88279391921368) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 32 37
    fullFactorRow32 fullFactorRow37 full_factor_row32_query full_factor_row37_query).trans
    (by decide +kernel)

theorem full_entry_32_37 :
    IntegerResidualGenerated.K0.EntryIdentity 32 37 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 32 37
    (-637357154710120020) 15540190789464 (-88279391921368)
    (full_gram_row32_query 37) (full_residual_row32_query 37)
    complete_dot_32_37 (by decide +kernel)

theorem complete_dot_32_38 :
    (∑ k, IntegerResidualGenerated.K0.cnum 32 k * IntegerResidualGenerated.K0.cnum 38 k) = 23843237670487 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 32 38
    fullFactorRow32 fullFactorRow38 full_factor_row32_query full_factor_row38_query).trans
    (by decide +kernel)

theorem full_entry_32_38 :
    IntegerResidualGenerated.K0.EntryIdentity 32 38 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 32 38
    172142765725633560 2159668620549 23843237670487
    (full_gram_row32_query 38) (full_residual_row32_query 38)
    complete_dot_32_38 (by decide +kernel)

theorem complete_dot_32_39 :
    (∑ k, IntegerResidualGenerated.K0.cnum 32 k * IntegerResidualGenerated.K0.cnum 39 k) = 17551929664159 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 32 39
    fullFactorRow32 fullFactorRow39 full_factor_row32_query full_factor_row39_query).trans
    (by decide +kernel)

theorem full_entry_32_39 :
    IntegerResidualGenerated.K0.EntryIdentity 32 39 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 32 39
    126720950987036340 3099842124093 17551929664159
    (full_gram_row32_query 39) (full_residual_row32_query 39)
    complete_dot_32_39 (by decide +kernel)

theorem complete_dot_32_40 :
    (∑ k, IntegerResidualGenerated.K0.cnum 32 k * IntegerResidualGenerated.K0.cnum 40 k) = 23843242869774 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 32 40
    fullFactorRow32 fullFactorRow40 full_factor_row32_query full_factor_row40_query).trans
    (by decide +kernel)

theorem full_entry_32_40 :
    IntegerResidualGenerated.K0.EntryIdentity 32 40 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 32 40
    172142765725633560 (-35378003281302) 23843242869774
    (full_gram_row32_query 40) (full_residual_row32_query 40)
    complete_dot_32_40 (by decide +kernel)

theorem complete_dot_32_41 :
    (∑ k, IntegerResidualGenerated.K0.cnum 32 k * IntegerResidualGenerated.K0.cnum 41 k) = 57589058095212 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 32 41
    fullFactorRow32 fullFactorRow41 full_factor_row32_query full_factor_row41_query).trans
    (by decide +kernel)

theorem full_entry_32_41 :
    IntegerResidualGenerated.K0.EntryIdentity 32 41 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 32 41
    415779953383582884 26652339857124 57589058095212
    (full_gram_row32_query 41) (full_residual_row32_query 41)
    complete_dot_32_41 (by decide +kernel)

theorem complete_dot_32_42 :
    (∑ k, IntegerResidualGenerated.K0.cnum 32 k * IntegerResidualGenerated.K0.cnum 42 k) = 57589063813496 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 32 42
    fullFactorRow32 fullFactorRow42 full_factor_row32_query full_factor_row42_query).trans
    (by decide +kernel)

theorem full_entry_32_42 :
    IntegerResidualGenerated.K0.EntryIdentity 32 42 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 32 42
    415779953383582884 (-14632372572408) 57589063813496
    (full_gram_row32_query 42) (full_residual_row32_query 42)
    complete_dot_32_42 (by decide +kernel)

theorem complete_dot_32_43 :
    (∑ k, IntegerResidualGenerated.K0.cnum 32 k * IntegerResidualGenerated.K0.cnum 43 k) = 57589063495669 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 32 43
    fullFactorRow32 fullFactorRow43 full_factor_row32_query full_factor_row43_query).trans
    (by decide +kernel)

theorem full_entry_32_43 :
    IntegerResidualGenerated.K0.EntryIdentity 32 43 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 32 43
    415779953383582884 (-12337733779137) 57589063495669
    (full_gram_row32_query 43) (full_residual_row32_query 43)
    complete_dot_32_43 (by decide +kernel)

theorem complete_dot_32_44 :
    (∑ k, IntegerResidualGenerated.K0.cnum 32 k * IntegerResidualGenerated.K0.cnum 44 k) = 23843232436095 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 32 44
    fullFactorRow32 fullFactorRow44 full_factor_row32_query full_factor_row44_query).trans
    (by decide +kernel)

theorem full_entry_32_44 :
    IntegerResidualGenerated.K0.EntryIdentity 32 44 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 32 44
    172142765725633560 39950790653565 23843232436095
    (full_gram_row32_query 44) (full_residual_row32_query 44)
    complete_dot_32_44 (by decide +kernel)

theorem complete_dot_32_45 :
    (∑ k, IntegerResidualGenerated.K0.cnum 32 k * IntegerResidualGenerated.K0.cnum 45 k) = 23843236050602 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 32 45
    fullFactorRow32 fullFactorRow45 full_factor_row32_query full_factor_row45_query).trans
    (by decide +kernel)

theorem full_entry_32_45 :
    IntegerResidualGenerated.K0.EntryIdentity 32 45 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 32 45
    172142765725633560 13854870606654 23843236050602
    (full_gram_row32_query 45) (full_residual_row32_query 45)
    complete_dot_32_45 (by decide +kernel)

theorem complete_dot_32_46 :
    (∑ k, IntegerResidualGenerated.K0.cnum 32 k * IntegerResidualGenerated.K0.cnum 46 k) = 17551926757615 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 32 46
    fullFactorRow32 fullFactorRow46 full_factor_row32_query full_factor_row46_query).trans
    (by decide +kernel)

theorem full_entry_32_46 :
    IntegerResidualGenerated.K0.EntryIdentity 32 46 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 32 46
    126720950987036340 24084430018605 17551926757615
    (full_gram_row32_query 46) (full_residual_row32_query 46)
    complete_dot_32_46 (by decide +kernel)

theorem complete_dot_32_47 :
    (∑ k, IntegerResidualGenerated.K0.cnum 32 k * IntegerResidualGenerated.K0.cnum 47 k) = (-88279391921368) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 32 47
    fullFactorRow32 fullFactorRow47 full_factor_row32_query full_factor_row47_query).trans
    (by decide +kernel)

theorem full_entry_32_47 :
    IntegerResidualGenerated.K0.EntryIdentity 32 47 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 32 47
    (-637357154710120020) 15540190789464 (-88279391921368)
    (full_gram_row32_query 47) (full_residual_row32_query 47)
    complete_dot_32_47 (by decide +kernel)

theorem complete_dot_32_48 :
    (∑ k, IntegerResidualGenerated.K0.cnum 32 k * IntegerResidualGenerated.K0.cnum 48 k) = 23843237670487 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 32 48
    fullFactorRow32 fullFactorRow48 full_factor_row32_query full_factor_row48_query).trans
    (by decide +kernel)

theorem full_entry_32_48 :
    IntegerResidualGenerated.K0.EntryIdentity 32 48 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 32 48
    172142765725633560 2159668620549 23843237670487
    (full_gram_row32_query 48) (full_residual_row32_query 48)
    complete_dot_32_48 (by decide +kernel)

theorem complete_dot_32_49 :
    (∑ k, IntegerResidualGenerated.K0.cnum 32 k * IntegerResidualGenerated.K0.cnum 49 k) = 17551929664159 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 32 49
    fullFactorRow32 fullFactorRow49 full_factor_row32_query full_factor_row49_query).trans
    (by decide +kernel)

theorem full_entry_32_49 :
    IntegerResidualGenerated.K0.EntryIdentity 32 49 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 32 49
    126720950987036340 3099842124093 17551929664159
    (full_gram_row32_query 49) (full_residual_row32_query 49)
    complete_dot_32_49 (by decide +kernel)

theorem complete_dot_32_50 :
    (∑ k, IntegerResidualGenerated.K0.cnum 32 k * IntegerResidualGenerated.K0.cnum 50 k) = 23843242869774 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 32 50
    fullFactorRow32 fullFactorRow50 full_factor_row32_query full_factor_row50_query).trans
    (by decide +kernel)

theorem full_entry_32_50 :
    IntegerResidualGenerated.K0.EntryIdentity 32 50 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 32 50
    172142765725633560 (-35378003281302) 23843242869774
    (full_gram_row32_query 50) (full_residual_row32_query 50)
    complete_dot_32_50 (by decide +kernel)

theorem complete_dot_32_51 :
    (∑ k, IntegerResidualGenerated.K0.cnum 32 k * IntegerResidualGenerated.K0.cnum 51 k) = 57589058095212 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 32 51
    fullFactorRow32 fullFactorRow51 full_factor_row32_query full_factor_row51_query).trans
    (by decide +kernel)

theorem full_entry_32_51 :
    IntegerResidualGenerated.K0.EntryIdentity 32 51 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 32 51
    415779953383582884 26652339857124 57589058095212
    (full_gram_row32_query 51) (full_residual_row32_query 51)
    complete_dot_32_51 (by decide +kernel)

theorem complete_dot_32_52 :
    (∑ k, IntegerResidualGenerated.K0.cnum 32 k * IntegerResidualGenerated.K0.cnum 52 k) = 57589063813496 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 32 52
    fullFactorRow32 fullFactorRow52 full_factor_row32_query full_factor_row52_query).trans
    (by decide +kernel)

theorem full_entry_32_52 :
    IntegerResidualGenerated.K0.EntryIdentity 32 52 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 32 52
    415779953383582884 (-14632372572408) 57589063813496
    (full_gram_row32_query 52) (full_residual_row32_query 52)
    complete_dot_32_52 (by decide +kernel)

theorem complete_dot_32_53 :
    (∑ k, IntegerResidualGenerated.K0.cnum 32 k * IntegerResidualGenerated.K0.cnum 53 k) = 57589063495669 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 32 53
    fullFactorRow32 fullFactorRow53 full_factor_row32_query full_factor_row53_query).trans
    (by decide +kernel)

theorem full_entry_32_53 :
    IntegerResidualGenerated.K0.EntryIdentity 32 53 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 32 53
    415779953383582884 (-12337733779137) 57589063495669
    (full_gram_row32_query 53) (full_residual_row32_query 53)
    complete_dot_32_53 (by decide +kernel)

theorem complete_dot_32_54 :
    (∑ k, IntegerResidualGenerated.K0.cnum 32 k * IntegerResidualGenerated.K0.cnum 54 k) = 23843232436095 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 32 54
    fullFactorRow32 fullFactorRow54 full_factor_row32_query full_factor_row54_query).trans
    (by decide +kernel)

theorem full_entry_32_54 :
    IntegerResidualGenerated.K0.EntryIdentity 32 54 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 32 54
    172142765725633560 39950790653565 23843232436095
    (full_gram_row32_query 54) (full_residual_row32_query 54)
    complete_dot_32_54 (by decide +kernel)

theorem complete_dot_32_55 :
    (∑ k, IntegerResidualGenerated.K0.cnum 32 k * IntegerResidualGenerated.K0.cnum 55 k) = 23843236050602 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 32 55
    fullFactorRow32 fullFactorRow55 full_factor_row32_query full_factor_row55_query).trans
    (by decide +kernel)

theorem full_entry_32_55 :
    IntegerResidualGenerated.K0.EntryIdentity 32 55 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 32 55
    172142765725633560 13854870606654 23843236050602
    (full_gram_row32_query 55) (full_residual_row32_query 55)
    complete_dot_32_55 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
