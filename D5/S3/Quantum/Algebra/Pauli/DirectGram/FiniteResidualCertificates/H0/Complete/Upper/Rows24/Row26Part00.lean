/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Upper/Rows24/Row26Part00
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_entry_26_26 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Upper/Rows24/Row26Part00.full_entry_26_26
   digest: Exact full_entry_26_26 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row26
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row27
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row28
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row29
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row30
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row31
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row32
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row33
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row34
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row35
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row36
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row37
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row38
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row39
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row40
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row41
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row42
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row43
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row44
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row45
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row46
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row47
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row48
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row49
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Gram.Row26
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Residual.Row26
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Pilot

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_dot_26_26 :
    (∑ k, IntegerResidualGenerated.H0.cnum 26 k * IntegerResidualGenerated.H0.cnum 26 k) = 538254956650310 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 26 26
    fullFactorRow26 fullFactorRow26 full_factor_row26_query full_factor_row26_query).trans
    (by decide +kernel)

theorem full_entry_26_26 :
    IntegerResidualGenerated.H0.EntryIdentity 26 26 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 26 26
    1033860157683250755 1917216538319772690 538254956650310
    (full_gram_row26_query 26) (full_residual_row26_query 26)
    complete_dot_26_26 (by decide +kernel)

theorem complete_dot_26_27 :
    (∑ k, IntegerResidualGenerated.H0.cnum 26 k * IntegerResidualGenerated.H0.cnum 27 k) = (-45535408704248) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 26 27
    fullFactorRow26 fullFactorRow27 full_factor_row26_query full_factor_row27_query).trans
    (by decide +kernel)

theorem full_entry_26_27 :
    IntegerResidualGenerated.H0.EntryIdentity 26 27 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 26 27
    (-87300526805747190) 4297445779848 (-45535408704248)
    (full_gram_row26_query 27) (full_residual_row26_query 27)
    complete_dot_26_27 (by decide +kernel)

theorem complete_dot_26_28 :
    (∑ k, IntegerResidualGenerated.H0.cnum 26 k * IntegerResidualGenerated.H0.cnum 28 k) = (-45535407175932) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 26 28
    fullFactorRow26 fullFactorRow28 full_factor_row26_query full_factor_row28_query).trans
    (by decide +kernel)

theorem full_entry_26_28 :
    IntegerResidualGenerated.H0.EntryIdentity 26 28 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 26 28
    (-87300526805747190) 1367356816332 (-45535407175932)
    (full_gram_row26_query 28) (full_residual_row26_query 28)
    complete_dot_26_28 (by decide +kernel)

theorem complete_dot_26_29 :
    (∑ k, IntegerResidualGenerated.H0.cnum 26 k * IntegerResidualGenerated.H0.cnum 29 k) = (-45535405396082) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 26 29
    fullFactorRow26 fullFactorRow29 full_factor_row26_query full_factor_row29_query).trans
    (by decide +kernel)

theorem full_entry_26_29 :
    IntegerResidualGenerated.H0.EntryIdentity 26 29 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 26 29
    (-87300526805747190) (-2044973383518) (-45535405396082)
    (full_gram_row26_query 29) (full_residual_row26_query 29)
    complete_dot_26_29 (by decide +kernel)

theorem complete_dot_26_30 :
    (∑ k, IntegerResidualGenerated.H0.cnum 26 k * IntegerResidualGenerated.H0.cnum 30 k) = 18031313804567 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 26 30
    fullFactorRow26 fullFactorRow30 full_factor_row26_query full_factor_row30_query).trans
    (by decide +kernel)

theorem full_entry_26_30 :
    IntegerResidualGenerated.H0.EntryIdentity 26 30 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 26 30
    34569671460686817 18603257160033 18031313804567
    (full_gram_row26_query 30) (full_residual_row26_query 30)
    complete_dot_26_30 (by decide +kernel)

theorem complete_dot_26_31 :
    (∑ k, IntegerResidualGenerated.H0.cnum 26 k * IntegerResidualGenerated.H0.cnum 31 k) = 164242036413309 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 26 31
    fullFactorRow26 fullFactorRow31 full_factor_row26_query full_factor_row31_query).trans
    (by decide +kernel)

theorem full_entry_26_31 :
    IntegerResidualGenerated.H0.EntryIdentity 26 31 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 26 31
    314885014005015168 17551382739891 164242036413309
    (full_gram_row26_query 31) (full_residual_row26_query 31)
    complete_dot_26_31 (by decide +kernel)

theorem complete_dot_26_32 :
    (∑ k, IntegerResidualGenerated.H0.cnum 26 k * IntegerResidualGenerated.H0.cnum 32 k) = 164242042248996 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 26 32
    fullFactorRow26 fullFactorRow32 full_factor_row26_query full_factor_row32_query).trans
    (by decide +kernel)

theorem full_entry_26_32 :
    IntegerResidualGenerated.H0.EntryIdentity 26 32 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 26 32
    314885014005015168 6363197787804 164242042248996
    (full_gram_row26_query 32) (full_residual_row26_query 32)
    complete_dot_26_32 (by decide +kernel)

theorem complete_dot_26_33 :
    (∑ k, IntegerResidualGenerated.H0.cnum 26 k * IntegerResidualGenerated.H0.cnum 33 k) = 345935811636741 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 26 33
    fullFactorRow26 fullFactorRow33 full_factor_row26_query full_factor_row33_query).trans
    (by decide +kernel)

theorem full_entry_26_33 :
    IntegerResidualGenerated.H0.EntryIdentity 26 33 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 26 33
    663228514322475860 30316704378059 345935811636741
    (full_gram_row26_query 33) (full_residual_row26_query 33)
    complete_dot_26_33 (by decide +kernel)

theorem complete_dot_26_34 :
    (∑ k, IntegerResidualGenerated.H0.cnum 26 k * IntegerResidualGenerated.H0.cnum 34 k) = 984639027270 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 26 34
    fullFactorRow26 fullFactorRow34 full_factor_row26_query full_factor_row34_query).trans
    (by decide +kernel)

theorem full_entry_26_34 :
    IntegerResidualGenerated.H0.EntryIdentity 26 34 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 26 34
    1887770547152490 19619431418730 984639027270
    (full_gram_row26_query 34) (full_residual_row26_query 34)
    complete_dot_26_34 (by decide +kernel)

theorem complete_dot_26_35 :
    (∑ k, IntegerResidualGenerated.H0.cnum 26 k * IntegerResidualGenerated.H0.cnum 35 k) = 984640555586 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 26 35
    fullFactorRow26 fullFactorRow35 full_factor_row26_query full_factor_row35_query).trans
    (by decide +kernel)

theorem full_entry_26_35 :
    IntegerResidualGenerated.H0.EntryIdentity 26 35 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 26 35
    1887770547152490 16689342455214 984640555586
    (full_gram_row26_query 35) (full_residual_row26_query 35)
    complete_dot_26_35 (by decide +kernel)

theorem complete_dot_26_36 :
    (∑ k, IntegerResidualGenerated.H0.cnum 26 k * IntegerResidualGenerated.H0.cnum 36 k) = 984642335436 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 26 36
    fullFactorRow26 fullFactorRow36 full_factor_row26_query full_factor_row36_query).trans
    (by decide +kernel)

theorem full_entry_26_36 :
    IntegerResidualGenerated.H0.EntryIdentity 26 36 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 26 36
    1887770547152490 13277012255364 984642335436
    (full_gram_row26_query 36) (full_residual_row26_query 36)
    complete_dot_26_36 (by decide +kernel)

theorem complete_dot_26_37 :
    (∑ k, IntegerResidualGenerated.H0.cnum 26 k * IntegerResidualGenerated.H0.cnum 37 k) = (-94683516767661) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 26 37
    fullFactorRow26 fullFactorRow37 full_factor_row26_query full_factor_row37_query).trans
    (by decide +kernel)

theorem full_entry_26_37 :
    IntegerResidualGenerated.H0.EntryIdentity 26 37 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 26 37
    (-181527332438635040) 591841396861 (-94683516767661)
    (full_gram_row26_query 37) (full_residual_row26_query 37)
    complete_dot_26_37 (by decide +kernel)

theorem complete_dot_26_38 :
    (∑ k, IntegerResidualGenerated.H0.cnum 26 k * IntegerResidualGenerated.H0.cnum 38 k) = 984648877228 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 26 38
    fullFactorRow26 fullFactorRow38 full_factor_row26_query full_factor_row38_query).trans
    (by decide +kernel)

theorem full_entry_26_38 :
    IntegerResidualGenerated.H0.EntryIdentity 26 38 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 26 38
    1887770547152490 735082091172 984648877228
    (full_gram_row26_query 38) (full_residual_row26_query 38)
    complete_dot_26_38 (by decide +kernel)

theorem complete_dot_26_39 :
    (∑ k, IntegerResidualGenerated.H0.cnum 26 k * IntegerResidualGenerated.H0.cnum 39 k) = 984658577772 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 26 39
    fullFactorRow26 fullFactorRow39 full_factor_row26_query full_factor_row39_query).trans
    (by decide +kernel)

theorem full_entry_26_39 :
    IntegerResidualGenerated.H0.EntryIdentity 26 39 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 26 39
    1887770547152490 (-17862810566172) 984658577772
    (full_gram_row26_query 39) (full_residual_row26_query 39)
    complete_dot_26_39 (by decide +kernel)

theorem complete_dot_26_40 :
    (∑ k, IntegerResidualGenerated.H0.cnum 26 k * IntegerResidualGenerated.H0.cnum 40 k) = (-45535396695806) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 26 40
    fullFactorRow26 fullFactorRow40 full_factor_row26_query full_factor_row40_query).trans
    (by decide +kernel)

theorem full_entry_26_40 :
    IntegerResidualGenerated.H0.EntryIdentity 26 40 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 26 40
    (-87300526805747190) (-18725151230994) (-45535396695806)
    (full_gram_row26_query 40) (full_residual_row26_query 40)
    complete_dot_26_40 (by decide +kernel)

theorem complete_dot_26_41 :
    (∑ k, IntegerResidualGenerated.H0.cnum 26 k * IntegerResidualGenerated.H0.cnum 41 k) = (-78723910452322) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 26 41
    fullFactorRow26 fullFactorRow41 full_factor_row26_query full_factor_row41_query).trans
    (by decide +kernel)

theorem full_entry_26_41 :
    IntegerResidualGenerated.H0.EntryIdentity 26 41 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 26 41
    (-150929568841545780) (-8998443589278) (-78723910452322)
    (full_gram_row26_query 41) (full_residual_row26_query 41)
    complete_dot_26_41 (by decide +kernel)

theorem complete_dot_26_42 :
    (∑ k, IntegerResidualGenerated.H0.cnum 26 k * IntegerResidualGenerated.H0.cnum 42 k) = (-78723910803938) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 26 42
    fullFactorRow26 fullFactorRow42 full_factor_row26_query full_factor_row42_query).trans
    (by decide +kernel)

theorem full_entry_26_42 :
    IntegerResidualGenerated.H0.EntryIdentity 26 42 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 26 42
    (-150929568841545780) (-8324325042462) (-78723910803938)
    (full_gram_row26_query 42) (full_residual_row26_query 42)
    complete_dot_26_42 (by decide +kernel)

theorem complete_dot_26_43 :
    (∑ k, IntegerResidualGenerated.H0.cnum 26 k * IntegerResidualGenerated.H0.cnum 43 k) = (-78723910112268) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 26 43
    fullFactorRow26 fullFactorRow43 full_factor_row26_query full_factor_row43_query).trans
    (by decide +kernel)

theorem full_entry_26_43 :
    IntegerResidualGenerated.H0.EntryIdentity 26 43 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 26 43
    (-150929568841545780) (-9650395458132) (-78723910112268)
    (full_gram_row26_query 43) (full_residual_row26_query 43)
    complete_dot_26_43 (by decide +kernel)

theorem complete_dot_26_44 :
    (∑ k, IntegerResidualGenerated.H0.cnum 26 k * IntegerResidualGenerated.H0.cnum 44 k) = 984653949106 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 26 44
    fullFactorRow26 fullFactorRow44 full_factor_row26_query full_factor_row44_query).trans
    (by decide +kernel)

theorem full_entry_26_44 :
    IntegerResidualGenerated.H0.EntryIdentity 26 44 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 26 44
    1887770547152490 (-8988727482306) 984653949106
    (full_gram_row26_query 44) (full_residual_row26_query 44)
    complete_dot_26_44 (by decide +kernel)

theorem complete_dot_26_45 :
    (∑ k, IntegerResidualGenerated.H0.cnum 26 k * IntegerResidualGenerated.H0.cnum 45 k) = (-45535398179791) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 26 45
    fullFactorRow26 fullFactorRow45 full_factor_row26_query full_factor_row45_query).trans
    (by decide +kernel)

theorem full_entry_26_45 :
    IntegerResidualGenerated.H0.EntryIdentity 26 45 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 26 45
    (-87300526805747190) (-15880053705009) (-45535398179791)
    (full_gram_row26_query 45) (full_residual_row26_query 45)
    complete_dot_26_45 (by decide +kernel)

theorem complete_dot_26_46 :
    (∑ k, IntegerResidualGenerated.H0.cnum 26 k * IntegerResidualGenerated.H0.cnum 46 k) = 984649551727 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 26 46
    fullFactorRow26 fullFactorRow46 full_factor_row26_query full_factor_row46_query).trans
    (by decide +kernel)

theorem full_entry_26_46 :
    IntegerResidualGenerated.H0.EntryIdentity 26 46 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 26 46
    1887770547152490 (-558068066127) 984649551727
    (full_gram_row26_query 46) (full_residual_row26_query 46)
    complete_dot_26_46 (by decide +kernel)

theorem complete_dot_26_47 :
    (∑ k, IntegerResidualGenerated.H0.cnum 26 k * IntegerResidualGenerated.H0.cnum 47 k) = (-94683516767661) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 26 47
    fullFactorRow26 fullFactorRow47 full_factor_row26_query full_factor_row47_query).trans
    (by decide +kernel)

theorem full_entry_26_47 :
    IntegerResidualGenerated.H0.EntryIdentity 26 47 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 26 47
    (-181527332438635040) 591841396861 (-94683516767661)
    (full_gram_row26_query 47) (full_residual_row26_query 47)
    complete_dot_26_47 (by decide +kernel)

theorem complete_dot_26_48 :
    (∑ k, IntegerResidualGenerated.H0.cnum 26 k * IntegerResidualGenerated.H0.cnum 48 k) = 984648877228 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 26 48
    fullFactorRow26 fullFactorRow48 full_factor_row26_query full_factor_row48_query).trans
    (by decide +kernel)

theorem full_entry_26_48 :
    IntegerResidualGenerated.H0.EntryIdentity 26 48 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 26 48
    1887770547152490 735082091172 984648877228
    (full_gram_row26_query 48) (full_residual_row26_query 48)
    complete_dot_26_48 (by decide +kernel)

theorem complete_dot_26_49 :
    (∑ k, IntegerResidualGenerated.H0.cnum 26 k * IntegerResidualGenerated.H0.cnum 49 k) = 984658577772 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 26 49
    fullFactorRow26 fullFactorRow49 full_factor_row26_query full_factor_row49_query).trans
    (by decide +kernel)

theorem full_entry_26_49 :
    IntegerResidualGenerated.H0.EntryIdentity 26 49 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 26 49
    1887770547152490 (-17862810566172) 984658577772
    (full_gram_row26_query 49) (full_residual_row26_query 49)
    complete_dot_26_49 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
