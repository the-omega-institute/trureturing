/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows24/Row27Part00
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows24/Row27Part00.PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.complete_dot_27_27
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row27
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row28
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row29
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row30
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row31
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Gram.Row27
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Residual.Row27
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Pilot

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_dot_27_27 :
    (∑ k, IntegerResidualGenerated.H0.cnum 27 k * IntegerResidualGenerated.H0.cnum 27 k) = 538254955365261 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 27 27
    fullFactorRow27 fullFactorRow27 full_factor_row27_query full_factor_row27_query).trans
    (by decide +kernel)

theorem full_entry_27_27 :
    IntegerResidualGenerated.H0.EntryIdentity 27 27 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 27 27
    1033860157683250755 1917219002017000539 538254955365261
    (full_gram_row27_query 27) (full_residual_row27_query 27)
    complete_dot_27_27 (by decide +kernel)

theorem complete_dot_27_28 :
    (∑ k, IntegerResidualGenerated.H0.cnum 27 k * IntegerResidualGenerated.H0.cnum 28 k) = 345935826731139 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 27 28
    fullFactorRow27 fullFactorRow28 full_factor_row27_query full_factor_row28_query).trans
    (by decide +kernel)

theorem full_entry_27_28 :
    IntegerResidualGenerated.H0.EntryIdentity 27 28 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 27 28
    663228514322475860 1377709438061 345935826731139
    (full_gram_row27_query 28) (full_residual_row27_query 28)
    complete_dot_27_28 (by decide +kernel)

theorem complete_dot_27_29 :
    (∑ k, IntegerResidualGenerated.H0.cnum 27 k * IntegerResidualGenerated.H0.cnum 29 k) = 345935822482560 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 27 29
    fullFactorRow27 fullFactorRow29 full_factor_row27_query full_factor_row29_query).trans
    (by decide +kernel)

theorem full_entry_27_29 :
    IntegerResidualGenerated.H0.EntryIdentity 27 29 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 27 29
    663228514322475860 9523089345440 345935822482560
    (full_gram_row27_query 29) (full_residual_row27_query 29)
    complete_dot_27_29 (by decide +kernel)

theorem complete_dot_27_30 :
    (∑ k, IntegerResidualGenerated.H0.cnum 27 k * IntegerResidualGenerated.H0.cnum 30 k) = 18031311929080 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 27 30
    fullFactorRow27 fullFactorRow30 full_factor_row27_query full_factor_row30_query).trans
    (by decide +kernel)

theorem full_entry_27_30 :
    IntegerResidualGenerated.H0.EntryIdentity 27 30 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 27 30
    34569671460686817 22198942711920 18031311929080
    (full_gram_row27_query 30) (full_residual_row27_query 30)
    complete_dot_27_30 (by decide +kernel)

theorem complete_dot_27_31 :
    (∑ k, IntegerResidualGenerated.H0.cnum 27 k * IntegerResidualGenerated.H0.cnum 31 k) = 984650455240 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 27 31
    fullFactorRow27 fullFactorRow31 full_factor_row27_query full_factor_row31_query).trans
    (by decide +kernel)

theorem full_entry_27_31 :
    IntegerResidualGenerated.H0.EntryIdentity 27 31 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 27 31
    1887770547152490 (-2290284093240) 984650455240
    (full_gram_row27_query 31) (full_residual_row27_query 31)
    complete_dot_27_31 (by decide +kernel)

theorem complete_dot_27_32 :
    (∑ k, IntegerResidualGenerated.H0.cnum 27 k * IntegerResidualGenerated.H0.cnum 32 k) = 984658037524 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 27 32
    fullFactorRow27 fullFactorRow32 full_factor_row27_query full_factor_row32_query).trans
    (by decide +kernel)

theorem full_entry_27_32 :
    IntegerResidualGenerated.H0.EntryIdentity 27 32 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 27 32
    1887770547152490 (-16827046560324) 984658037524
    (full_gram_row27_query 32) (full_residual_row27_query 32)
    complete_dot_27_32 (by decide +kernel)

theorem complete_dot_27_33 :
    (∑ k, IntegerResidualGenerated.H0.cnum 27 k * IntegerResidualGenerated.H0.cnum 33 k) = 984648931368 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 27 33
    fullFactorRow27 fullFactorRow33 full_factor_row27_query full_factor_row33_query).trans
    (by decide +kernel)

theorem full_entry_27_33 :
    IntegerResidualGenerated.H0.EntryIdentity 27 33 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 27 33
    1887770547152490 631284829032 984648931368
    (full_gram_row27_query 33) (full_residual_row27_query 33)
    complete_dot_27_33 (by decide +kernel)

theorem complete_dot_27_34 :
    (∑ k, IntegerResidualGenerated.H0.cnum 27 k * IntegerResidualGenerated.H0.cnum 34 k) = 345935816045006 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 27 34
    fullFactorRow27 fullFactorRow34 full_factor_row27_query full_factor_row34_query).trans
    (by decide +kernel)

theorem full_entry_27_34 :
    IntegerResidualGenerated.H0.EntryIdentity 27 34 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 27 34
    663228514322475860 21865174311794 345935816045006
    (full_gram_row27_query 34) (full_residual_row27_query 34)
    complete_dot_27_34 (by decide +kernel)

theorem complete_dot_27_35 :
    (∑ k, IntegerResidualGenerated.H0.cnum 27 k * IntegerResidualGenerated.H0.cnum 35 k) = 164242045735898 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 27 35
    fullFactorRow27 fullFactorRow35 full_factor_row27_query full_factor_row35_query).trans
    (by decide +kernel)

theorem full_entry_27_35 :
    IntegerResidualGenerated.H0.EntryIdentity 27 35 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 27 35
    314885014005015168 (-321894213498) 164242045735898
    (full_gram_row27_query 35) (full_residual_row27_query 35)
    complete_dot_27_35 (by decide +kernel)

theorem complete_dot_27_36 :
    (∑ k, IntegerResidualGenerated.H0.cnum 27 k * IntegerResidualGenerated.H0.cnum 36 k) = 164242041487319 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 27 36
    fullFactorRow27 fullFactorRow36 full_factor_row27_query full_factor_row36_query).trans
    (by decide +kernel)

theorem full_entry_27_36 :
    IntegerResidualGenerated.H0.EntryIdentity 27 36 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 27 36
    314885014005015168 7823485693881 164242041487319
    (full_gram_row27_query 36) (full_residual_row27_query 36)
    complete_dot_27_36 (by decide +kernel)

theorem complete_dot_27_37 :
    (∑ k, IntegerResidualGenerated.H0.cnum 27 k * IntegerResidualGenerated.H0.cnum 37 k) = (-94683534778555) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 27 37
    fullFactorRow27 fullFactorRow37 full_factor_row27_query full_factor_row37_query).trans
    (by decide +kernel)

theorem full_entry_27_37 :
    IntegerResidualGenerated.H0.EntryIdentity 27 37 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 27 37
    (-181527332438635040) 35122345384555 (-94683534778555)
    (full_gram_row27_query 37) (full_residual_row27_query 37)
    complete_dot_27_37 (by decide +kernel)

theorem complete_dot_27_38 :
    (∑ k, IntegerResidualGenerated.H0.cnum 27 k * IntegerResidualGenerated.H0.cnum 38 k) = (-78723914138656) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 27 38
    fullFactorRow27 fullFactorRow38 full_factor_row27_query full_factor_row38_query).trans
    (by decide +kernel)

theorem full_entry_27_38 :
    IntegerResidualGenerated.H0.EntryIdentity 27 38 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 27 38
    (-150929568841545780) (-1931000358144) (-78723914138656)
    (full_gram_row27_query 38) (full_residual_row27_query 38)
    complete_dot_27_38 (by decide +kernel)

theorem complete_dot_27_39 :
    (∑ k, IntegerResidualGenerated.H0.cnum 27 k * IntegerResidualGenerated.H0.cnum 39 k) = (-78723911692330) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 27 39
    fullFactorRow27 fullFactorRow39 full_factor_row27_query full_factor_row39_query).trans
    (by decide +kernel)

theorem full_entry_27_39 :
    IntegerResidualGenerated.H0.EntryIdentity 27 39 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 27 39
    (-150929568841545780) (-6621099011670) (-78723911692330)
    (full_gram_row27_query 39) (full_residual_row27_query 39)
    complete_dot_27_39 (by decide +kernel)

theorem complete_dot_27_40 :
    (∑ k, IntegerResidualGenerated.H0.cnum 27 k * IntegerResidualGenerated.H0.cnum 40 k) = (-78723912391244) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 27 40
    fullFactorRow27 fullFactorRow40 full_factor_row27_query full_factor_row40_query).trans
    (by decide +kernel)

theorem full_entry_27_40 :
    IntegerResidualGenerated.H0.EntryIdentity 27 40 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 27 40
    (-150929568841545780) (-5281140391956) (-78723912391244)
    (full_gram_row27_query 40) (full_residual_row27_query 40)
    complete_dot_27_40 (by decide +kernel)

theorem complete_dot_27_41 :
    (∑ k, IntegerResidualGenerated.H0.cnum 27 k * IntegerResidualGenerated.H0.cnum 41 k) = (-45535394978527) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 27 41
    fullFactorRow27 fullFactorRow41 full_factor_row27_query full_factor_row41_query).trans
    (by decide +kernel)

theorem full_entry_27_41 :
    IntegerResidualGenerated.H0.EntryIdentity 27 41 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 27 41
    (-87300526805747190) (-22017520247073) (-45535394978527)
    (full_gram_row27_query 41) (full_residual_row27_query 41)
    complete_dot_27_41 (by decide +kernel)

theorem complete_dot_27_42 :
    (∑ k, IntegerResidualGenerated.H0.cnum 27 k * IntegerResidualGenerated.H0.cnum 42 k) = 984665319969 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 27 42
    fullFactorRow27 fullFactorRow42 full_factor_row27_query full_factor_row42_query).trans
    (by decide +kernel)

theorem full_entry_27_42 :
    IntegerResidualGenerated.H0.EntryIdentity 27 42 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 27 42
    1887770547152490 (-30788957396769) 984665319969
    (full_gram_row27_query 42) (full_residual_row27_query 42)
    complete_dot_27_42 (by decide +kernel)

theorem complete_dot_27_43 :
    (∑ k, IntegerResidualGenerated.H0.cnum 27 k * IntegerResidualGenerated.H0.cnum 43 k) = 984664438064 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 27 43
    fullFactorRow27 fullFactorRow43 full_factor_row27_query full_factor_row43_query).trans
    (by decide +kernel)

theorem full_entry_27_43 :
    IntegerResidualGenerated.H0.EntryIdentity 27 43 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 27 43
    1887770547152490 (-29098168248864) 984664438064
    (full_gram_row27_query 43) (full_residual_row27_query 43)
    complete_dot_27_43 (by decide +kernel)

theorem complete_dot_27_44 :
    (∑ k, IntegerResidualGenerated.H0.cnum 27 k * IntegerResidualGenerated.H0.cnum 44 k) = 984637323661 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 27 44
    fullFactorRow27 fullFactorRow44 full_factor_row27_query full_factor_row44_query).trans
    (by decide +kernel)

theorem full_entry_27_44 :
    IntegerResidualGenerated.H0.EntryIdentity 27 44 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 27 44
    1887770547152490 22885592297139 984637323661
    (full_gram_row27_query 44) (full_residual_row27_query 44)
    complete_dot_27_44 (by decide +kernel)

theorem complete_dot_27_45 :
    (∑ k, IntegerResidualGenerated.H0.cnum 27 k * IntegerResidualGenerated.H0.cnum 45 k) = (-45535406507445) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 27 45
    fullFactorRow27 fullFactorRow45 full_factor_row27_query full_factor_row45_query).trans
    (by decide +kernel)

theorem full_entry_27_45 :
    IntegerResidualGenerated.H0.EntryIdentity 27 45 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 27 45
    (-87300526805747190) 85732871445 (-45535406507445)
    (full_gram_row27_query 45) (full_residual_row27_query 45)
    complete_dot_27_45 (by decide +kernel)

theorem complete_dot_27_46 :
    (∑ k, IntegerResidualGenerated.H0.cnum 27 k * IntegerResidualGenerated.H0.cnum 46 k) = 984648895970 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 27 46
    fullFactorRow27 fullFactorRow46 full_factor_row27_query full_factor_row46_query).trans
    (by decide +kernel)

theorem full_entry_27_46 :
    IntegerResidualGenerated.H0.EntryIdentity 27 46 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 27 46
    1887770547152490 699149910030 984648895970
    (full_gram_row27_query 46) (full_residual_row27_query 46)
    complete_dot_27_46 (by decide +kernel)

theorem complete_dot_27_47 :
    (∑ k, IntegerResidualGenerated.H0.cnum 27 k * IntegerResidualGenerated.H0.cnum 47 k) = (-94683534778555) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 27 47
    fullFactorRow27 fullFactorRow47 full_factor_row27_query full_factor_row47_query).trans
    (by decide +kernel)

theorem full_entry_27_47 :
    IntegerResidualGenerated.H0.EntryIdentity 27 47 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 27 47
    (-181527332438635040) 35122345384555 (-94683534778555)
    (full_gram_row27_query 47) (full_residual_row27_query 47)
    complete_dot_27_47 (by decide +kernel)

theorem complete_dot_27_48 :
    (∑ k, IntegerResidualGenerated.H0.cnum 27 k * IntegerResidualGenerated.H0.cnum 48 k) = (-78723914138656) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 27 48
    fullFactorRow27 fullFactorRow48 full_factor_row27_query full_factor_row48_query).trans
    (by decide +kernel)

theorem full_entry_27_48 :
    IntegerResidualGenerated.H0.EntryIdentity 27 48 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 27 48
    (-150929568841545780) (-1931000358144) (-78723914138656)
    (full_gram_row27_query 48) (full_residual_row27_query 48)
    complete_dot_27_48 (by decide +kernel)

theorem complete_dot_27_49 :
    (∑ k, IntegerResidualGenerated.H0.cnum 27 k * IntegerResidualGenerated.H0.cnum 49 k) = (-78723911692330) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 27 49
    fullFactorRow27 fullFactorRow49 full_factor_row27_query full_factor_row49_query).trans
    (by decide +kernel)

theorem full_entry_27_49 :
    IntegerResidualGenerated.H0.EntryIdentity 27 49 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 27 49
    (-150929568841545780) (-6621099011670) (-78723911692330)
    (full_gram_row27_query 49) (full_residual_row27_query 49)
    complete_dot_27_49 (by decide +kernel)

theorem complete_dot_27_50 :
    (∑ k, IntegerResidualGenerated.H0.cnum 27 k * IntegerResidualGenerated.H0.cnum 50 k) = (-78723912391244) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 27 50
    fullFactorRow27 fullFactorRow50 full_factor_row27_query full_factor_row50_query).trans
    (by decide +kernel)

theorem full_entry_27_50 :
    IntegerResidualGenerated.H0.EntryIdentity 27 50 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 27 50
    (-150929568841545780) (-5281140391956) (-78723912391244)
    (full_gram_row27_query 50) (full_residual_row27_query 50)
    complete_dot_27_50 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_27_27 :
    (∑ k, IntegerResidualGenerated.K0.cnum 27 k * IntegerResidualGenerated.K0.cnum 27 k) = 159745043319813 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 27 27
    fullFactorRow27 fullFactorRow27 full_factor_row27_query full_factor_row27_query).trans
    (by decide +kernel)

theorem full_entry_27_27 :
    IntegerResidualGenerated.K0.EntryIdentity 27 27 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 27 27
    1160542665345899385 7219714701683122551 159745043319813
    (full_gram_row27_query 27) (full_residual_row27_query 27)
    complete_dot_27_27 (by decide +kernel)

theorem complete_dot_27_28 :
    (∑ k, IntegerResidualGenerated.K0.cnum 27 k * IntegerResidualGenerated.K0.cnum 28 k) = 90385136536982 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 27 28
    fullFactorRow27 fullFactorRow28 full_factor_row27_query full_factor_row28_query).trans
    (by decide +kernel)

theorem full_entry_27_28 :
    IntegerResidualGenerated.K0.EntryIdentity 27 28 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 27 28
    652560175251144105 6880127959914 90385136536982
    (full_gram_row27_query 28) (full_residual_row27_query 28)
    complete_dot_27_28 (by decide +kernel)

theorem complete_dot_27_29 :
    (∑ k, IntegerResidualGenerated.K0.cnum 27 k * IntegerResidualGenerated.K0.cnum 29 k) = 90385139022327 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 27 29
    fullFactorRow27 fullFactorRow29 full_factor_row27_query full_factor_row29_query).trans
    (by decide +kernel)

theorem full_entry_27_29 :
    IntegerResidualGenerated.K0.EntryIdentity 27 29 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 27 29
    652560175251144105 (-11063498766771) 90385139022327
    (full_gram_row27_query 29) (full_residual_row27_query 29)
    complete_dot_27_29 (by decide +kernel)

theorem complete_dot_27_30 :
    (∑ k, IntegerResidualGenerated.K0.cnum 27 k * IntegerResidualGenerated.K0.cnum 30 k) = (-65128770901157) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 27 30
    fullFactorRow27 fullFactorRow30 full_factor_row27_query full_factor_row30_query).trans
    (by decide +kernel)

theorem full_entry_27_30 :
    IntegerResidualGenerated.K0.EntryIdentity 27 30 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 27 30
    (-470215009082123910) (-67406764932639) (-65128770901157)
    (full_gram_row27_query 30) (full_residual_row27_query 30)
    complete_dot_27_30 (by decide +kernel)

theorem complete_dot_27_31 :
    (∑ k, IntegerResidualGenerated.K0.cnum 27 k * IntegerResidualGenerated.K0.cnum 31 k) = 23843233296718 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 27 31
    fullFactorRow27 fullFactorRow31 full_factor_row27_query full_factor_row31_query).trans
    (by decide +kernel)

theorem full_entry_27_31 :
    IntegerResidualGenerated.K0.EntryIdentity 27 31 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 27 31
    172142765725633560 33737287954986 23843233296718
    (full_gram_row27_query 31) (full_residual_row27_query 31)
    complete_dot_27_31 (by decide +kernel)

theorem complete_dot_27_32 :
    (∑ k, IntegerResidualGenerated.K0.cnum 27 k * IntegerResidualGenerated.K0.cnum 32 k) = 23843232092640 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 27 32
    fullFactorRow27 fullFactorRow32 full_factor_row27_query full_factor_row32_query).trans
    (by decide +kernel)

theorem full_entry_27_32 :
    IntegerResidualGenerated.K0.EntryIdentity 27 32 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 27 32
    172142765725633560 42430457789280 23843232092640
    (full_gram_row27_query 32) (full_residual_row27_query 32)
    complete_dot_27_32 (by decide +kernel)

theorem complete_dot_27_33 :
    (∑ k, IntegerResidualGenerated.K0.cnum 27 k * IntegerResidualGenerated.K0.cnum 33 k) = 23843235767302 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 27 33
    fullFactorRow27 fullFactorRow33 full_factor_row27_query full_factor_row33_query).trans
    (by decide +kernel)

theorem full_entry_27_33 :
    IntegerResidualGenerated.K0.EntryIdentity 27 33 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 27 33
    172142765725633560 15900232297554 23843235767302
    (full_gram_row27_query 33) (full_residual_row27_query 33)
    complete_dot_27_33 (by decide +kernel)

theorem complete_dot_27_34 :
    (∑ k, IntegerResidualGenerated.K0.cnum 27 k * IntegerResidualGenerated.K0.cnum 34 k) = 90385142387814 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 27 34
    fullFactorRow27 fullFactorRow34 full_factor_row27_query full_factor_row34_query).trans
    (by decide +kernel)

theorem full_entry_27_34 :
    IntegerResidualGenerated.K0.EntryIdentity 27 34 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 27 34
    652560175251144105 (-35361550941222) 90385142387814
    (full_gram_row27_query 34) (full_residual_row27_query 34)
    complete_dot_27_34 (by decide +kernel)

theorem complete_dot_27_35 :
    (∑ k, IntegerResidualGenerated.K0.cnum 27 k * IntegerResidualGenerated.K0.cnum 35 k) = 30028038908483 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 27 35
    fullFactorRow27 fullFactorRow35 full_factor_row27_query full_factor_row35_query).trans
    (by decide +kernel)

theorem full_entry_27_35 :
    IntegerResidualGenerated.K0.EntryIdentity 27 35 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 27 35
    216795638824744320 14270329285641 30028038908483
    (full_gram_row27_query 35) (full_residual_row27_query 35)
    complete_dot_27_35 (by decide +kernel)

theorem complete_dot_27_36 :
    (∑ k, IntegerResidualGenerated.K0.cnum 27 k * IntegerResidualGenerated.K0.cnum 36 k) = 30028041393828 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 27 36
    fullFactorRow27 fullFactorRow36 full_factor_row27_query full_factor_row36_query).trans
    (by decide +kernel)

theorem full_entry_27_36 :
    IntegerResidualGenerated.K0.EntryIdentity 27 36 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 27 36
    216795638824744320 (-3673297441044) 30028041393828
    (full_gram_row27_query 36) (full_residual_row27_query 36)
    complete_dot_27_36 (by decide +kernel)

theorem complete_dot_27_37 :
    (∑ k, IntegerResidualGenerated.K0.cnum 27 k * IntegerResidualGenerated.K0.cnum 37 k) = (-88279380617776) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 27 37
    fullFactorRow27 fullFactorRow37 full_factor_row27_query full_factor_row37_query).trans
    (by decide +kernel)

theorem full_entry_27_37 :
    IntegerResidualGenerated.K0.EntryIdentity 27 37 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 27 37
    (-637357154710120020) (-66069177535152) (-88279380617776)
    (full_gram_row27_query 37) (full_residual_row27_query 37)
    complete_dot_27_37 (by decide +kernel)

theorem complete_dot_27_38 :
    (∑ k, IntegerResidualGenerated.K0.cnum 27 k * IntegerResidualGenerated.K0.cnum 38 k) = 57589060985486 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 27 38
    fullFactorRow27 fullFactorRow38 full_factor_row27_query full_factor_row38_query).trans
    (by decide +kernel)

theorem full_entry_27_38 :
    IntegerResidualGenerated.K0.EntryIdentity 27 38 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 27 38
    415779953383582884 5785217669322 57589060985486
    (full_gram_row27_query 38) (full_residual_row27_query 38)
    complete_dot_27_38 (by decide +kernel)

theorem complete_dot_27_39 :
    (∑ k, IntegerResidualGenerated.K0.cnum 27 k * IntegerResidualGenerated.K0.cnum 39 k) = 57589056182030 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 27 39
    fullFactorRow27 fullFactorRow39 full_factor_row27_query full_factor_row39_query).trans
    (by decide +kernel)

theorem full_entry_27_39 :
    IntegerResidualGenerated.K0.EntryIdentity 27 39 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 27 39
    415779953383582884 40465079604810 57589056182030
    (full_gram_row27_query 39) (full_residual_row27_query 39)
    complete_dot_27_39 (by decide +kernel)

theorem complete_dot_27_40 :
    (∑ k, IntegerResidualGenerated.K0.cnum 27 k * IntegerResidualGenerated.K0.cnum 40 k) = 57589058874135 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 27 40
    fullFactorRow27 fullFactorRow40 full_factor_row27_query full_factor_row40_query).trans
    (by decide +kernel)

theorem full_entry_27_40 :
    IntegerResidualGenerated.K0.EntryIdentity 27 40 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 27 40
    415779953383582884 21028692612645 57589058874135
    (full_gram_row27_query 40) (full_residual_row27_query 40)
    complete_dot_27_40 (by decide +kernel)

theorem complete_dot_27_41 :
    (∑ k, IntegerResidualGenerated.K0.cnum 27 k * IntegerResidualGenerated.K0.cnum 41 k) = 17551934608764 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 27 41
    fullFactorRow27 fullFactorRow41 full_factor_row27_query full_factor_row41_query).trans
    (by decide +kernel)

theorem full_entry_27_41 :
    IntegerResidualGenerated.K0.EntryIdentity 27 41 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 27 41
    126720950987036340 (-32599083550572) 17551934608764
    (full_gram_row27_query 41) (full_residual_row27_query 41)
    complete_dot_27_41 (by decide +kernel)

theorem complete_dot_27_42 :
    (∑ k, IntegerResidualGenerated.K0.cnum 27 k * IntegerResidualGenerated.K0.cnum 42 k) = 23843239285551 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 27 42
    fullFactorRow27 fullFactorRow42 full_factor_row27_query full_factor_row42_query).trans
    (by decide +kernel)

theorem full_entry_27_42 :
    IntegerResidualGenerated.K0.EntryIdentity 27 42 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 27 42
    172142765725633560 (-9500726839923) 23843239285551
    (full_gram_row27_query 42) (full_residual_row27_query 42)
    complete_dot_27_42 (by decide +kernel)

theorem complete_dot_27_43 :
    (∑ k, IntegerResidualGenerated.K0.cnum 27 k * IntegerResidualGenerated.K0.cnum 43 k) = 23843243987330 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 27 43
    fullFactorRow27 fullFactorRow43 full_factor_row27_query full_factor_row43_query).trans
    (by decide +kernel)

theorem full_entry_27_43 :
    IntegerResidualGenerated.K0.EntryIdentity 27 43 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 27 43
    172142765725633560 (-43446503916090) 23843243987330
    (full_gram_row27_query 43) (full_residual_row27_query 43)
    complete_dot_27_43 (by decide +kernel)

theorem complete_dot_27_44 :
    (∑ k, IntegerResidualGenerated.K0.cnum 27 k * IntegerResidualGenerated.K0.cnum 44 k) = 23843238962753 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 27 44
    fullFactorRow27 fullFactorRow44 full_factor_row27_query full_factor_row44_query).trans
    (by decide +kernel)

theorem full_entry_27_44 :
    IntegerResidualGenerated.K0.EntryIdentity 27 44 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 27 44
    172142765725633560 (-7170198555069) 23843238962753
    (full_gram_row27_query 44) (full_residual_row27_query 44)
    complete_dot_27_44 (by decide +kernel)

theorem complete_dot_27_45 :
    (∑ k, IntegerResidualGenerated.K0.cnum 27 k * IntegerResidualGenerated.K0.cnum 45 k) = 17551921552219 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 27 45
    fullFactorRow27 fullFactorRow45 full_factor_row27_query full_factor_row45_query).trans
    (by decide +kernel)

theorem full_entry_27_45 :
    IntegerResidualGenerated.K0.EntryIdentity 27 45 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 27 45
    126720950987036340 61666207513713 17551921552219
    (full_gram_row27_query 45) (full_residual_row27_query 45)
    complete_dot_27_45 (by decide +kernel)

theorem complete_dot_27_46 :
    (∑ k, IntegerResidualGenerated.K0.cnum 27 k * IntegerResidualGenerated.K0.cnum 46 k) = 23843236894658 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 27 46
    fullFactorRow27 fullFactorRow46 full_factor_row27_query full_factor_row46_query).trans
    (by decide +kernel)

theorem full_entry_27_46 :
    IntegerResidualGenerated.K0.EntryIdentity 27 46 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 27 46
    172142765725633560 7760977887366 23843236894658
    (full_gram_row27_query 46) (full_residual_row27_query 46)
    complete_dot_27_46 (by decide +kernel)

theorem complete_dot_27_47 :
    (∑ k, IntegerResidualGenerated.K0.cnum 27 k * IntegerResidualGenerated.K0.cnum 47 k) = (-88279380617776) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 27 47
    fullFactorRow27 fullFactorRow47 full_factor_row27_query full_factor_row47_query).trans
    (by decide +kernel)

theorem full_entry_27_47 :
    IntegerResidualGenerated.K0.EntryIdentity 27 47 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 27 47
    (-637357154710120020) (-66069177535152) (-88279380617776)
    (full_gram_row27_query 47) (full_residual_row27_query 47)
    complete_dot_27_47 (by decide +kernel)

theorem complete_dot_27_48 :
    (∑ k, IntegerResidualGenerated.K0.cnum 27 k * IntegerResidualGenerated.K0.cnum 48 k) = 57589060985486 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 27 48
    fullFactorRow27 fullFactorRow48 full_factor_row27_query full_factor_row48_query).trans
    (by decide +kernel)

theorem full_entry_27_48 :
    IntegerResidualGenerated.K0.EntryIdentity 27 48 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 27 48
    415779953383582884 5785217669322 57589060985486
    (full_gram_row27_query 48) (full_residual_row27_query 48)
    complete_dot_27_48 (by decide +kernel)

theorem complete_dot_27_49 :
    (∑ k, IntegerResidualGenerated.K0.cnum 27 k * IntegerResidualGenerated.K0.cnum 49 k) = 57589056182030 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 27 49
    fullFactorRow27 fullFactorRow49 full_factor_row27_query full_factor_row49_query).trans
    (by decide +kernel)

theorem full_entry_27_49 :
    IntegerResidualGenerated.K0.EntryIdentity 27 49 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 27 49
    415779953383582884 40465079604810 57589056182030
    (full_gram_row27_query 49) (full_residual_row27_query 49)
    complete_dot_27_49 (by decide +kernel)

theorem complete_dot_27_50 :
    (∑ k, IntegerResidualGenerated.K0.cnum 27 k * IntegerResidualGenerated.K0.cnum 50 k) = 57589058874135 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 27 50
    fullFactorRow27 fullFactorRow50 full_factor_row27_query full_factor_row50_query).trans
    (by decide +kernel)

theorem full_entry_27_50 :
    IntegerResidualGenerated.K0.EntryIdentity 27 50 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 27 50
    415779953383582884 21028692612645 57589058874135
    (full_gram_row27_query 50) (full_residual_row27_query 50)
    complete_dot_27_50 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
