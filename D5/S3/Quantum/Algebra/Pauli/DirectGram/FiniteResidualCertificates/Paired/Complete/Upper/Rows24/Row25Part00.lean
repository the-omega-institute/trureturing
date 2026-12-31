/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows24/Row25Part00
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows24/Row25Part00.PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.complete_dot_25_25
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row25
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row26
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Gram.Row25
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Residual.Row25
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Pilot

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_dot_25_25 :
    (∑ k, IntegerResidualGenerated.H0.cnum 25 k * IntegerResidualGenerated.H0.cnum 25 k) = 538254964476738 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 25 25
    fullFactorRow25 fullFactorRow25 full_factor_row25_query full_factor_row25_query).trans
    (by decide +kernel)

theorem full_entry_25_25 :
    IntegerResidualGenerated.H0.EntryIdentity 25 25 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 25 25
    1033860157683250755 1917201533484184662 538254964476738
    (full_gram_row25_query 25) (full_residual_row25_query 25)
    complete_dot_25_25 (by decide +kernel)

theorem complete_dot_25_26 :
    (∑ k, IntegerResidualGenerated.H0.cnum 25 k * IntegerResidualGenerated.H0.cnum 26 k) = 345935833750103 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 25 26
    fullFactorRow25 fullFactorRow26 full_factor_row25_query full_factor_row26_query).trans
    (by decide +kernel)

theorem full_entry_25_26 :
    IntegerResidualGenerated.H0.EntryIdentity 25 26 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 25 26
    663228514322475860 (-12079055361703) 345935833750103
    (full_gram_row25_query 26) (full_residual_row25_query 26)
    complete_dot_25_26 (by decide +kernel)

theorem complete_dot_25_27 :
    (∑ k, IntegerResidualGenerated.H0.cnum 25 k * IntegerResidualGenerated.H0.cnum 27 k) = (-45535399505014) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 25 27
    fullFactorRow25 fullFactorRow27 full_factor_row25_query full_factor_row27_query).trans
    (by decide +kernel)

theorem full_entry_25_27 :
    IntegerResidualGenerated.H0.EntryIdentity 25 27 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 25 27
    (-87300526805747190) (-13339334844186) (-45535399505014)
    (full_gram_row25_query 27) (full_residual_row25_query 27)
    complete_dot_25_27 (by decide +kernel)

theorem complete_dot_25_28 :
    (∑ k, IntegerResidualGenerated.H0.cnum 25 k * IntegerResidualGenerated.H0.cnum 28 k) = (-45535401238787) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 25 28
    fullFactorRow25 fullFactorRow28 full_factor_row25_query full_factor_row28_query).trans
    (by decide +kernel)

theorem full_entry_25_28 :
    IntegerResidualGenerated.H0.EntryIdentity 25 28 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 25 28
    (-87300526805747190) (-10015343514813) (-45535401238787)
    (full_gram_row25_query 28) (full_residual_row25_query 28)
    complete_dot_25_28 (by decide +kernel)

theorem complete_dot_25_29 :
    (∑ k, IntegerResidualGenerated.H0.cnum 25 k * IntegerResidualGenerated.H0.cnum 29 k) = (-45535400065724) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 25 29
    fullFactorRow25 fullFactorRow29 full_factor_row25_query full_factor_row29_query).trans
    (by decide +kernel)

theorem full_entry_25_29 :
    IntegerResidualGenerated.H0.EntryIdentity 25 29 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 25 29
    (-87300526805747190) (-12264341071476) (-45535400065724)
    (full_gram_row25_query 29) (full_residual_row25_query 29)
    complete_dot_25_29 (by decide +kernel)

theorem complete_dot_25_30 :
    (∑ k, IntegerResidualGenerated.H0.cnum 25 k * IntegerResidualGenerated.H0.cnum 30 k) = 18031327089792 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 25 30
    fullFactorRow25 fullFactorRow30 full_factor_row25_query full_factor_row30_query).trans
    (by decide +kernel)

theorem full_entry_25_30 :
    IntegerResidualGenerated.H0.EntryIdentity 25 30 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 25 30
    34569671460686817 (-6867189495192) 18031327089792
    (full_gram_row25_query 30) (full_residual_row25_query 30)
    complete_dot_25_30 (by decide +kernel)

theorem complete_dot_25_31 :
    (∑ k, IntegerResidualGenerated.H0.cnum 25 k * IntegerResidualGenerated.H0.cnum 31 k) = 164242031596088 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 25 31
    fullFactorRow25 fullFactorRow31 full_factor_row25_query full_factor_row31_query).trans
    (by decide +kernel)

theorem full_entry_25_31 :
    IntegerResidualGenerated.H0.EntryIdentity 25 31 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 25 31
    314885014005015168 26786963658312 164242031596088
    (full_gram_row25_query 31) (full_residual_row25_query 31)
    complete_dot_25_31 (by decide +kernel)

theorem complete_dot_25_32 :
    (∑ k, IntegerResidualGenerated.H0.cnum 25 k * IntegerResidualGenerated.H0.cnum 32 k) = 345935821089410 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 25 32
    fullFactorRow25 fullFactorRow32 full_factor_row25_query full_factor_row32_query).trans
    (by decide +kernel)

theorem full_entry_25_32 :
    IntegerResidualGenerated.H0.EntryIdentity 25 32 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 25 32
    663228514322475860 12194037918590 345935821089410
    (full_gram_row25_query 32) (full_residual_row25_query 32)
    complete_dot_25_32 (by decide +kernel)

theorem complete_dot_25_33 :
    (∑ k, IntegerResidualGenerated.H0.cnum 25 k * IntegerResidualGenerated.H0.cnum 33 k) = 164242038760972 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 25 33
    fullFactorRow25 fullFactorRow33 full_factor_row25_query full_factor_row33_query).trans
    (by decide +kernel)

theorem full_entry_25_33 :
    IntegerResidualGenerated.H0.EntryIdentity 25 33 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 25 33
    314885014005015168 13050440888628 164242038760972
    (full_gram_row25_query 33) (full_residual_row25_query 33)
    complete_dot_25_33 (by decide +kernel)

theorem complete_dot_25_34 :
    (∑ k, IntegerResidualGenerated.H0.cnum 25 k * IntegerResidualGenerated.H0.cnum 34 k) = 984647560497 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 25 34
    fullFactorRow25 fullFactorRow34 full_factor_row25_query full_factor_row34_query).trans
    (by decide +kernel)

theorem full_entry_25_34 :
    IntegerResidualGenerated.H0.EntryIdentity 25 34 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 25 34
    1887770547152490 3259520081103 984647560497
    (full_gram_row25_query 34) (full_residual_row25_query 34)
    complete_dot_25_34 (by decide +kernel)

theorem complete_dot_25_35 :
    (∑ k, IntegerResidualGenerated.H0.cnum 25 k * IntegerResidualGenerated.H0.cnum 35 k) = 984645826724 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 25 35
    fullFactorRow25 fullFactorRow35 full_factor_row25_query full_factor_row35_query).trans
    (by decide +kernel)

theorem full_entry_25_35 :
    IntegerResidualGenerated.H0.EntryIdentity 25 35 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 25 35
    1887770547152490 6583511410476 984645826724
    (full_gram_row25_query 35) (full_residual_row25_query 35)
    complete_dot_25_35 (by decide +kernel)

theorem complete_dot_25_36 :
    (∑ k, IntegerResidualGenerated.H0.cnum 25 k * IntegerResidualGenerated.H0.cnum 36 k) = 984646999787 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 25 36
    fullFactorRow25 fullFactorRow36 full_factor_row25_query full_factor_row36_query).trans
    (by decide +kernel)

theorem full_entry_25_36 :
    IntegerResidualGenerated.H0.EntryIdentity 25 36 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 25 36
    1887770547152490 4334513853813 984646999787
    (full_gram_row25_query 36) (full_residual_row25_query 36)
    complete_dot_25_36 (by decide +kernel)

theorem complete_dot_25_37 :
    (∑ k, IntegerResidualGenerated.H0.cnum 25 k * IntegerResidualGenerated.H0.cnum 37 k) = (-94683508882435) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 25 37
    fullFactorRow25 fullFactorRow37 full_factor_row25_query full_factor_row37_query).trans
    (by decide +kernel)

theorem full_entry_25_37 :
    IntegerResidualGenerated.H0.EntryIdentity 25 37 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 25 37
    (-181527332438635040) (-14525721775565) (-94683508882435)
    (full_gram_row25_query 37) (full_residual_row25_query 37)
    complete_dot_25_37 (by decide +kernel)

theorem complete_dot_25_38 :
    (∑ k, IntegerResidualGenerated.H0.cnum 25 k * IntegerResidualGenerated.H0.cnum 38 k) = 984651605530 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 25 38
    fullFactorRow25 fullFactorRow38 full_factor_row25_query full_factor_row38_query).trans
    (by decide +kernel)

theorem full_entry_25_38 :
    IntegerResidualGenerated.H0.EntryIdentity 25 38 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 25 38
    1887770547152490 (-4495621231530) 984651605530
    (full_gram_row25_query 38) (full_residual_row25_query 38)
    complete_dot_25_38 (by decide +kernel)

theorem complete_dot_25_39 :
    (∑ k, IntegerResidualGenerated.H0.cnum 25 k * IntegerResidualGenerated.H0.cnum 39 k) = (-45535395989671) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 25 39
    fullFactorRow25 fullFactorRow39 full_factor_row25_query full_factor_row39_query).trans
    (by decide +kernel)

theorem full_entry_25_39 :
    IntegerResidualGenerated.H0.EntryIdentity 25 39 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 25 39
    (-87300526805747190) (-20078953959129) (-45535395989671)
    (full_gram_row25_query 39) (full_residual_row25_query 39)
    complete_dot_25_39 (by decide +kernel)

theorem complete_dot_25_40 :
    (∑ k, IntegerResidualGenerated.H0.cnum 25 k * IntegerResidualGenerated.H0.cnum 40 k) = 984668887763 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 25 40
    fullFactorRow25 fullFactorRow40 full_factor_row25_query full_factor_row40_query).trans
    (by decide +kernel)

theorem full_entry_25_40 :
    IntegerResidualGenerated.H0.EntryIdentity 25 40 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 25 40
    1887770547152490 (-37629135621363) 984668887763
    (full_gram_row25_query 40) (full_residual_row25_query 40)
    complete_dot_25_40 (by decide +kernel)

theorem complete_dot_25_41 :
    (∑ k, IntegerResidualGenerated.H0.cnum 25 k * IntegerResidualGenerated.H0.cnum 41 k) = (-78723911868291) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 25 41
    fullFactorRow25 fullFactorRow41 full_factor_row25_query full_factor_row41_query).trans
    (by decide +kernel)

theorem full_entry_25_41 :
    IntegerResidualGenerated.H0.EntryIdentity 25 41 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 25 41
    (-150929568841545780) (-6283746406509) (-78723911868291)
    (full_gram_row25_query 41) (full_residual_row25_query 41)
    complete_dot_25_41 (by decide +kernel)

theorem complete_dot_25_42 :
    (∑ k, IntegerResidualGenerated.H0.cnum 25 k * IntegerResidualGenerated.H0.cnum 42 k) = (-78723915481996) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 25 42
    fullFactorRow25 fullFactorRow42 full_factor_row25_query full_factor_row42_query).trans
    (by decide +kernel)

theorem full_entry_25_42 :
    IntegerResidualGenerated.H0.EntryIdentity 25 42 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 25 42
    (-150929568841545780) 644452433196 (-78723915481996)
    (full_gram_row25_query 42) (full_residual_row25_query 42)
    complete_dot_25_42 (by decide +kernel)

theorem complete_dot_25_43 :
    (∑ k, IntegerResidualGenerated.H0.cnum 25 k * IntegerResidualGenerated.H0.cnum 43 k) = (-78723915397113) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 25 43
    fullFactorRow25 fullFactorRow43 full_factor_row25_query full_factor_row43_query).trans
    (by decide +kernel)

theorem full_entry_25_43 :
    IntegerResidualGenerated.H0.EntryIdentity 25 43 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 25 43
    (-150929568841545780) 481714660713 (-78723915397113)
    (full_gram_row25_query 43) (full_residual_row25_query 43)
    complete_dot_25_43 (by decide +kernel)

theorem complete_dot_25_44 :
    (∑ k, IntegerResidualGenerated.H0.cnum 25 k * IntegerResidualGenerated.H0.cnum 44 k) = 984649609294 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 25 44
    fullFactorRow25 fullFactorRow44 full_factor_row25_query full_factor_row44_query).trans
    (by decide +kernel)

theorem full_entry_25_44 :
    IntegerResidualGenerated.H0.EntryIdentity 25 44 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 25 44
    1887770547152490 (-668435576094) 984649609294
    (full_gram_row25_query 44) (full_residual_row25_query 44)
    complete_dot_25_44 (by decide +kernel)

theorem complete_dot_25_45 :
    (∑ k, IntegerResidualGenerated.H0.cnum 25 k * IntegerResidualGenerated.H0.cnum 45 k) = (-45535391313358) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 25 45
    fullFactorRow25 fullFactorRow45 full_factor_row25_query full_factor_row45_query).trans
    (by decide +kernel)

theorem full_entry_25_45 :
    IntegerResidualGenerated.H0.EntryIdentity 25 45 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 25 45
    (-87300526805747190) (-29044385919042) (-45535391313358)
    (full_gram_row25_query 45) (full_residual_row25_query 45)
    complete_dot_25_45 (by decide +kernel)

theorem complete_dot_25_46 :
    (∑ k, IntegerResidualGenerated.H0.cnum 25 k * IntegerResidualGenerated.H0.cnum 46 k) = 984655752153 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 25 46
    fullFactorRow25 fullFactorRow46 full_factor_row25_query full_factor_row46_query).trans
    (by decide +kernel)

theorem full_entry_25_46 :
    IntegerResidualGenerated.H0.EntryIdentity 25 46 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 25 46
    1887770547152490 (-12445530993753) 984655752153
    (full_gram_row25_query 46) (full_residual_row25_query 46)
    complete_dot_25_46 (by decide +kernel)

theorem complete_dot_25_47 :
    (∑ k, IntegerResidualGenerated.H0.cnum 25 k * IntegerResidualGenerated.H0.cnum 47 k) = (-94683508882435) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 25 47
    fullFactorRow25 fullFactorRow47 full_factor_row25_query full_factor_row47_query).trans
    (by decide +kernel)

theorem full_entry_25_47 :
    IntegerResidualGenerated.H0.EntryIdentity 25 47 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 25 47
    (-181527332438635040) (-14525721775565) (-94683508882435)
    (full_gram_row25_query 47) (full_residual_row25_query 47)
    complete_dot_25_47 (by decide +kernel)

theorem complete_dot_25_48 :
    (∑ k, IntegerResidualGenerated.H0.cnum 25 k * IntegerResidualGenerated.H0.cnum 48 k) = 984651605530 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 25 48
    fullFactorRow25 fullFactorRow48 full_factor_row25_query full_factor_row48_query).trans
    (by decide +kernel)

theorem full_entry_25_48 :
    IntegerResidualGenerated.H0.EntryIdentity 25 48 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 25 48
    1887770547152490 (-4495621231530) 984651605530
    (full_gram_row25_query 48) (full_residual_row25_query 48)
    complete_dot_25_48 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_25_25 :
    (∑ k, IntegerResidualGenerated.K0.cnum 25 k * IntegerResidualGenerated.K0.cnum 25 k) = 159745035487058 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 25 25
    fullFactorRow25 fullFactorRow25 full_factor_row25_query full_factor_row25_query).trans
    (by decide +kernel)

theorem full_entry_25_25 :
    IntegerResidualGenerated.K0.EntryIdentity 25 25 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 25 25
    1160542665345899385 7219771252396187166 159745035487058
    (full_gram_row25_query 25) (full_residual_row25_query 25)
    complete_dot_25_25 (by decide +kernel)

theorem complete_dot_25_26 :
    (∑ k, IntegerResidualGenerated.K0.cnum 25 k * IntegerResidualGenerated.K0.cnum 26 k) = 90385135720236 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 25 26
    fullFactorRow25 fullFactorRow26 full_factor_row25_query full_factor_row26_query).trans
    (by decide +kernel)

theorem full_entry_25_26 :
    IntegerResidualGenerated.K0.EntryIdentity 25 26 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 25 26
    652560175251144105 12776848678572 90385135720236
    (full_gram_row25_query 26) (full_residual_row25_query 26)
    complete_dot_25_26 (by decide +kernel)

theorem complete_dot_25_27 :
    (∑ k, IntegerResidualGenerated.K0.cnum 25 k * IntegerResidualGenerated.K0.cnum 27 k) = 17551927210125 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 25 27
    fullFactorRow25 fullFactorRow27 full_factor_row25_query full_factor_row27_query).trans
    (by decide +kernel)

theorem full_entry_25_27 :
    IntegerResidualGenerated.K0.EntryIdentity 25 27 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 25 27
    126720950987036340 20817410538375 17551927210125
    (full_gram_row25_query 27) (full_residual_row25_query 27)
    complete_dot_25_27 (by decide +kernel)

theorem complete_dot_25_28 :
    (∑ k, IntegerResidualGenerated.K0.cnum 25 k * IntegerResidualGenerated.K0.cnum 28 k) = 17551931771268 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 25 28
    fullFactorRow25 fullFactorRow28 full_factor_row25_query full_factor_row28_query).trans
    (by decide +kernel)

theorem full_entry_25_28 :
    IntegerResidualGenerated.K0.EntryIdentity 25 28 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 25 28
    126720950987036340 (-12113006542164) 17551931771268
    (full_gram_row25_query 28) (full_residual_row25_query 28)
    complete_dot_25_28 (by decide +kernel)

theorem complete_dot_25_29 :
    (∑ k, IntegerResidualGenerated.K0.cnum 25 k * IntegerResidualGenerated.K0.cnum 29 k) = 17551926157559 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 25 29
    fullFactorRow25 fullFactorRow29 full_factor_row25_query full_factor_row29_query).trans
    (by decide +kernel)

theorem full_entry_25_29 :
    IntegerResidualGenerated.K0.EntryIdentity 25 29 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 25 29
    126720950987036340 28416698125893 17551926157559
    (full_gram_row25_query 29) (full_residual_row25_query 29)
    complete_dot_25_29 (by decide +kernel)

theorem complete_dot_25_30 :
    (∑ k, IntegerResidualGenerated.K0.cnum 25 k * IntegerResidualGenerated.K0.cnum 30 k) = (-65128778361841) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 25 30
    fullFactorRow25 fullFactorRow30 full_factor_row25_query full_factor_row30_query).trans
    (by decide +kernel)

theorem full_entry_25_30 :
    IntegerResidualGenerated.K0.EntryIdentity 25 30 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 25 30
    (-470215009082123910) (-13542320027907) (-65128778361841)
    (full_gram_row25_query 30) (full_residual_row25_query 30)
    complete_dot_25_30 (by decide +kernel)

theorem complete_dot_25_31 :
    (∑ k, IntegerResidualGenerated.K0.cnum 25 k * IntegerResidualGenerated.K0.cnum 31 k) = 30028037618134 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 25 31
    fullFactorRow25 fullFactorRow31 full_factor_row25_query full_factor_row31_query).trans
    (by decide +kernel)

theorem full_entry_25_31 :
    IntegerResidualGenerated.K0.EntryIdentity 25 31 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 25 31
    216795638824744320 23586356156418 30028037618134
    (full_gram_row25_query 31) (full_residual_row25_query 31)
    complete_dot_25_31 (by decide +kernel)

theorem complete_dot_25_32 :
    (∑ k, IntegerResidualGenerated.K0.cnum 25 k * IntegerResidualGenerated.K0.cnum 32 k) = 90385142424244 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 25 32
    fullFactorRow25 fullFactorRow32 full_factor_row25_query full_factor_row32_query).trans
    (by decide +kernel)

theorem full_entry_25_32 :
    IntegerResidualGenerated.K0.EntryIdentity 25 32 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 25 32
    652560175251144105 (-35624567271612) 90385142424244
    (full_gram_row25_query 32) (full_residual_row25_query 32)
    complete_dot_25_32 (by decide +kernel)

theorem complete_dot_25_33 :
    (∑ k, IntegerResidualGenerated.K0.cnum 25 k * IntegerResidualGenerated.K0.cnum 33 k) = 30028040751012 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 25 33
    fullFactorRow25 fullFactorRow33 full_factor_row25_query full_factor_row33_query).trans
    (by decide +kernel)

theorem full_entry_25_33 :
    IntegerResidualGenerated.K0.EntryIdentity 25 33 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 25 33
    216795638824744320 967688159724 30028040751012
    (full_gram_row25_query 33) (full_residual_row25_query 33)
    complete_dot_25_33 (by decide +kernel)

theorem complete_dot_25_34 :
    (∑ k, IntegerResidualGenerated.K0.cnum 25 k * IntegerResidualGenerated.K0.cnum 34 k) = 23843231320241 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 25 34
    fullFactorRow25 fullFactorRow34 full_factor_row25_query full_factor_row34_query).trans
    (by decide +kernel)

theorem full_entry_25_34 :
    IntegerResidualGenerated.K0.EntryIdentity 25 34 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 25 34
    172142765725633560 48007003234707 23843231320241
    (full_gram_row25_query 34) (full_residual_row25_query 34)
    complete_dot_25_34 (by decide +kernel)

theorem complete_dot_25_35 :
    (∑ k, IntegerResidualGenerated.K0.cnum 25 k * IntegerResidualGenerated.K0.cnum 35 k) = 23843235881384 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 25 35
    fullFactorRow25 fullFactorRow35 full_factor_row25_query full_factor_row35_query).trans
    (by decide +kernel)

theorem full_entry_25_35 :
    IntegerResidualGenerated.K0.EntryIdentity 25 35 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 25 35
    172142765725633560 15076586154168 23843235881384
    (full_gram_row25_query 35) (full_residual_row25_query 35)
    complete_dot_25_35 (by decide +kernel)

theorem complete_dot_25_36 :
    (∑ k, IntegerResidualGenerated.K0.cnum 25 k * IntegerResidualGenerated.K0.cnum 36 k) = 23843230267675 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 25 36
    fullFactorRow25 fullFactorRow36 full_factor_row25_query full_factor_row36_query).trans
    (by decide +kernel)

theorem full_entry_25_36 :
    IntegerResidualGenerated.K0.EntryIdentity 25 36 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 25 36
    172142765725633560 55606290822225 23843230267675
    (full_gram_row25_query 36) (full_residual_row25_query 36)
    complete_dot_25_36 (by decide +kernel)

theorem complete_dot_25_37 :
    (∑ k, IntegerResidualGenerated.K0.cnum 25 k * IntegerResidualGenerated.K0.cnum 37 k) = (-88279392947009) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 25 37
    fullFactorRow25 fullFactorRow37 full_factor_row25_query full_factor_row37_query).trans
    (by decide +kernel)

theorem full_entry_25_37 :
    IntegerResidualGenerated.K0.EntryIdentity 25 37 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 25 37
    (-637357154710120020) 22945085988957 (-88279392947009)
    (full_gram_row25_query 37) (full_residual_row25_query 37)
    complete_dot_25_37 (by decide +kernel)

theorem complete_dot_25_38 :
    (∑ k, IntegerResidualGenerated.K0.cnum 25 k * IntegerResidualGenerated.K0.cnum 38 k) = 23843240286016 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 25 38
    fullFactorRow25 fullFactorRow38 full_factor_row25_query full_factor_row38_query).trans
    (by decide +kernel)

theorem full_entry_25_38 :
    IntegerResidualGenerated.K0.EntryIdentity 25 38 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 25 38
    172142765725633560 (-16723857034368) 23843240286016
    (full_gram_row25_query 38) (full_residual_row25_query 38)
    complete_dot_25_38 (by decide +kernel)

theorem complete_dot_25_39 :
    (∑ k, IntegerResidualGenerated.K0.cnum 25 k * IntegerResidualGenerated.K0.cnum 39 k) = 17551935327013 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 25 39
    fullFactorRow25 fullFactorRow39 full_factor_row25_query full_factor_row39_query).trans
    (by decide +kernel)

theorem full_entry_25_39 :
    IntegerResidualGenerated.K0.EntryIdentity 25 39 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 25 39
    126720950987036340 (-37784678288049) 17551935327013
    (full_gram_row25_query 39) (full_residual_row25_query 39)
    complete_dot_25_39 (by decide +kernel)

theorem complete_dot_25_40 :
    (∑ k, IntegerResidualGenerated.K0.cnum 25 k * IntegerResidualGenerated.K0.cnum 40 k) = 23843245661834 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 25 40
    fullFactorRow25 fullFactorRow40 full_factor_row25_query full_factor_row40_query).trans
    (by decide +kernel)

theorem full_entry_25_40 :
    IntegerResidualGenerated.K0.EntryIdentity 25 40 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 25 40
    172142765725633560 (-55536042683682) 23843245661834
    (full_gram_row25_query 40) (full_residual_row25_query 40)
    complete_dot_25_40 (by decide +kernel)

theorem complete_dot_25_41 :
    (∑ k, IntegerResidualGenerated.K0.cnum 25 k * IntegerResidualGenerated.K0.cnum 41 k) = 57589060594875 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 25 41
    fullFactorRow25 fullFactorRow41 full_factor_row25_query full_factor_row41_query).trans
    (by decide +kernel)

theorem full_entry_25_41 :
    IntegerResidualGenerated.K0.EntryIdentity 25 41 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 25 41
    415779953383582884 8605340420625 57589060594875
    (full_gram_row25_query 41) (full_residual_row25_query 41)
    complete_dot_25_41 (by decide +kernel)

theorem complete_dot_25_42 :
    (∑ k, IntegerResidualGenerated.K0.cnum 25 k * IntegerResidualGenerated.K0.cnum 42 k) = 57589065689157 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 25 42
    fullFactorRow25 fullFactorRow42 full_factor_row25_query full_factor_row42_query).trans
    (by decide +kernel)

theorem full_entry_25_42 :
    IntegerResidualGenerated.K0.EntryIdentity 25 42 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 25 42
    415779953383582884 (-28174219217361) 57589065689157
    (full_gram_row25_query 42) (full_residual_row25_query 42)
    complete_dot_25_42 (by decide +kernel)

theorem complete_dot_25_43 :
    (∑ k, IntegerResidualGenerated.K0.cnum 25 k * IntegerResidualGenerated.K0.cnum 43 k) = 57589065415514 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 25 43
    fullFactorRow25 fullFactorRow43 full_factor_row25_query full_factor_row43_query).trans
    (by decide +kernel)

theorem full_entry_25_43 :
    IntegerResidualGenerated.K0.EntryIdentity 25 43 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 25 43
    415779953383582884 (-26198578874322) 57589065415514
    (full_gram_row25_query 43) (full_residual_row25_query 43)
    complete_dot_25_43 (by decide +kernel)

theorem complete_dot_25_44 :
    (∑ k, IntegerResidualGenerated.K0.cnum 25 k * IntegerResidualGenerated.K0.cnum 44 k) = 23843233558820 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 25 44
    fullFactorRow25 fullFactorRow44 full_factor_row25_query full_factor_row44_query).trans
    (by decide +kernel)

theorem full_entry_25_44 :
    IntegerResidualGenerated.K0.EntryIdentity 25 44 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 25 44
    172142765725633560 31844971012140 23843233558820
    (full_gram_row25_query 44) (full_residual_row25_query 44)
    complete_dot_25_44 (by decide +kernel)

theorem complete_dot_25_45 :
    (∑ k, IntegerResidualGenerated.K0.cnum 25 k * IntegerResidualGenerated.K0.cnum 45 k) = 17551932054400 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 25 45
    fullFactorRow25 fullFactorRow45 full_factor_row25_query full_factor_row45_query).trans
    (by decide +kernel)

theorem full_entry_25_45 :
    IntegerResidualGenerated.K0.EntryIdentity 25 45 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 25 45
    126720950987036340 (-14157155311200) 17551932054400
    (full_gram_row25_query 45) (full_residual_row25_query 45)
    complete_dot_25_45 (by decide +kernel)

theorem complete_dot_25_46 :
    (∑ k, IntegerResidualGenerated.K0.cnum 25 k * IntegerResidualGenerated.K0.cnum 46 k) = 23843230809746 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 25 46
    fullFactorRow25 fullFactorRow46 full_factor_row25_query full_factor_row46_query).trans
    (by decide +kernel)

theorem full_entry_25_46 :
    IntegerResidualGenerated.K0.EntryIdentity 25 46 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 25 46
    172142765725633560 51692661252342 23843230809746
    (full_gram_row25_query 46) (full_residual_row25_query 46)
    complete_dot_25_46 (by decide +kernel)

theorem complete_dot_25_47 :
    (∑ k, IntegerResidualGenerated.K0.cnum 25 k * IntegerResidualGenerated.K0.cnum 47 k) = (-88279392947009) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 25 47
    fullFactorRow25 fullFactorRow47 full_factor_row25_query full_factor_row47_query).trans
    (by decide +kernel)

theorem full_entry_25_47 :
    IntegerResidualGenerated.K0.EntryIdentity 25 47 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 25 47
    (-637357154710120020) 22945085988957 (-88279392947009)
    (full_gram_row25_query 47) (full_residual_row25_query 47)
    complete_dot_25_47 (by decide +kernel)

theorem complete_dot_25_48 :
    (∑ k, IntegerResidualGenerated.K0.cnum 25 k * IntegerResidualGenerated.K0.cnum 48 k) = 23843240286016 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 25 48
    fullFactorRow25 fullFactorRow48 full_factor_row25_query full_factor_row48_query).trans
    (by decide +kernel)

theorem full_entry_25_48 :
    IntegerResidualGenerated.K0.EntryIdentity 25 48 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 25 48
    172142765725633560 (-16723857034368) 23843240286016
    (full_gram_row25_query 48) (full_residual_row25_query 48)
    complete_dot_25_48 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
