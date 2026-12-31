/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows00/Row21Part00
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows00/Row21Part00.PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.complete_dot_21_21
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row21
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row22
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row23
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row24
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Gram.Row21
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Residual.Row21
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Pilot

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_dot_21_21 :
    (∑ k, IntegerResidualGenerated.H0.cnum 21 k * IntegerResidualGenerated.H0.cnum 21 k) = 538254984267446 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 21 21
    fullFactorRow21 fullFactorRow21 full_factor_row21_query full_factor_row21_query).trans
    (by decide +kernel)

theorem full_entry_21_21 :
    IntegerResidualGenerated.H0.EntryIdentity 21 21 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 21 21
    1033860157683250755 1917163590719016354 538254984267446
    (full_gram_row21_query 21) (full_residual_row21_query 21)
    complete_dot_21_21 (by decide +kernel)

theorem complete_dot_21_22 :
    (∑ k, IntegerResidualGenerated.H0.cnum 21 k * IntegerResidualGenerated.H0.cnum 22 k) = 345935844386233 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 21 22
    fullFactorRow21 fullFactorRow22 full_factor_row21_query full_factor_row22_query).trans
    (by decide +kernel)

theorem full_entry_21_22 :
    IntegerResidualGenerated.H0.EntryIdentity 21 22 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 21 22
    663228514322475860 (-32470654433833) 345935844386233
    (full_gram_row21_query 22) (full_residual_row21_query 22)
    complete_dot_21_22 (by decide +kernel)

theorem complete_dot_21_23 :
    (∑ k, IntegerResidualGenerated.H0.cnum 21 k * IntegerResidualGenerated.H0.cnum 23 k) = 18031321220804 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 21 23
    fullFactorRow21 fullFactorRow23 full_factor_row21_query full_factor_row23_query).trans
    (by decide +kernel)

theorem full_entry_21_23 :
    IntegerResidualGenerated.H0.EntryIdentity 21 23 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 21 23
    34569671460686817 4384840167396 18031321220804
    (full_gram_row21_query 23) (full_residual_row21_query 23)
    complete_dot_21_23 (by decide +kernel)

theorem complete_dot_21_24 :
    (∑ k, IntegerResidualGenerated.H0.cnum 21 k * IntegerResidualGenerated.H0.cnum 24 k) = 984649282041 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 21 24
    fullFactorRow21 fullFactorRow24 full_factor_row21_query full_factor_row24_query).trans
    (by decide +kernel)

theorem full_entry_21_24 :
    IntegerResidualGenerated.H0.EntryIdentity 21 24 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 21 24
    1887770547152490 (-41025797241) 984649282041
    (full_gram_row21_query 24) (full_residual_row21_query 24)
    complete_dot_21_24 (by decide +kernel)

theorem complete_dot_21_25 :
    (∑ k, IntegerResidualGenerated.H0.cnum 21 k * IntegerResidualGenerated.H0.cnum 25 k) = 984649507025 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 21 25
    fullFactorRow21 fullFactorRow25 full_factor_row21_query full_factor_row25_query).trans
    (by decide +kernel)

theorem full_entry_21_25 :
    IntegerResidualGenerated.H0.EntryIdentity 21 25 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 21 25
    1887770547152490 (-472365347025) 984649507025
    (full_gram_row21_query 25) (full_residual_row21_query 25)
    complete_dot_21_25 (by decide +kernel)

theorem complete_dot_21_26 :
    (∑ k, IntegerResidualGenerated.H0.cnum 21 k * IntegerResidualGenerated.H0.cnum 26 k) = 984648920961 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 21 26
    fullFactorRow21 fullFactorRow26 full_factor_row21_query full_factor_row26_query).trans
    (by decide +kernel)

theorem full_entry_21_26 :
    IntegerResidualGenerated.H0.EntryIdentity 21 26 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 21 26
    1887770547152490 651237139839 984648920961
    (full_gram_row21_query 26) (full_residual_row21_query 26)
    complete_dot_21_26 (by decide +kernel)

theorem complete_dot_21_27 :
    (∑ k, IntegerResidualGenerated.H0.cnum 21 k * IntegerResidualGenerated.H0.cnum 27 k) = 164242054861824 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 21 27
    fullFactorRow21 fullFactorRow27 full_factor_row21_query full_factor_row27_query).trans
    (by decide +kernel)

theorem full_entry_21_27 :
    IntegerResidualGenerated.H0.EntryIdentity 21 27 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 21 27
    314885014005015168 (-17818128666624) 164242054861824
    (full_gram_row21_query 27) (full_residual_row21_query 27)
    complete_dot_21_27 (by decide +kernel)

theorem complete_dot_21_28 :
    (∑ k, IntegerResidualGenerated.H0.cnum 21 k * IntegerResidualGenerated.H0.cnum 28 k) = 345935822964462 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 21 28
    fullFactorRow21 fullFactorRow28 full_factor_row21_query full_factor_row28_query).trans
    (by decide +kernel)

theorem full_entry_21_28 :
    IntegerResidualGenerated.H0.EntryIdentity 21 28 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 21 28
    663228514322475860 8599186349138 345935822964462
    (full_gram_row21_query 28) (full_residual_row21_query 28)
    complete_dot_21_28 (by decide +kernel)

theorem complete_dot_21_29 :
    (∑ k, IntegerResidualGenerated.H0.cnum 21 k * IntegerResidualGenerated.H0.cnum 29 k) = 164242045679753 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 21 29
    fullFactorRow21 fullFactorRow29 full_factor_row21_query full_factor_row29_query).trans
    (by decide +kernel)

theorem full_entry_21_29 :
    IntegerResidualGenerated.H0.EntryIdentity 21 29 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 21 29
    314885014005015168 (-214252963353) 164242045679753
    (full_gram_row21_query 29) (full_residual_row21_query 29)
    complete_dot_21_29 (by decide +kernel)

theorem complete_dot_21_30 :
    (∑ k, IntegerResidualGenerated.H0.cnum 21 k * IntegerResidualGenerated.H0.cnum 30 k) = 18031321220804 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 21 30
    fullFactorRow21 fullFactorRow30 full_factor_row21_query full_factor_row30_query).trans
    (by decide +kernel)

theorem full_entry_21_30 :
    IntegerResidualGenerated.H0.EntryIdentity 21 30 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 21 30
    34569671460686817 4384840167396 18031321220804
    (full_gram_row21_query 30) (full_residual_row21_query 30)
    complete_dot_21_30 (by decide +kernel)

theorem complete_dot_21_31 :
    (∑ k, IntegerResidualGenerated.H0.cnum 21 k * IntegerResidualGenerated.H0.cnum 31 k) = 984649282041 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 21 31
    fullFactorRow21 fullFactorRow31 full_factor_row21_query full_factor_row31_query).trans
    (by decide +kernel)

theorem full_entry_21_31 :
    IntegerResidualGenerated.H0.EntryIdentity 21 31 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 21 31
    1887770547152490 (-41025797241) 984649282041
    (full_gram_row21_query 31) (full_residual_row21_query 31)
    complete_dot_21_31 (by decide +kernel)

theorem complete_dot_21_32 :
    (∑ k, IntegerResidualGenerated.H0.cnum 21 k * IntegerResidualGenerated.H0.cnum 32 k) = 984649507025 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 21 32
    fullFactorRow21 fullFactorRow32 full_factor_row21_query full_factor_row32_query).trans
    (by decide +kernel)

theorem full_entry_21_32 :
    IntegerResidualGenerated.H0.EntryIdentity 21 32 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 21 32
    1887770547152490 (-472365347025) 984649507025
    (full_gram_row21_query 32) (full_residual_row21_query 32)
    complete_dot_21_32 (by decide +kernel)

theorem complete_dot_21_33 :
    (∑ k, IntegerResidualGenerated.H0.cnum 21 k * IntegerResidualGenerated.H0.cnum 33 k) = 984648920961 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 21 33
    fullFactorRow21 fullFactorRow33 full_factor_row21_query full_factor_row33_query).trans
    (by decide +kernel)

theorem full_entry_21_33 :
    IntegerResidualGenerated.H0.EntryIdentity 21 33 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 21 33
    1887770547152490 651237139839 984648920961
    (full_gram_row21_query 33) (full_residual_row21_query 33)
    complete_dot_21_33 (by decide +kernel)

theorem complete_dot_21_34 :
    (∑ k, IntegerResidualGenerated.H0.cnum 21 k * IntegerResidualGenerated.H0.cnum 34 k) = 164242054861824 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 21 34
    fullFactorRow21 fullFactorRow34 full_factor_row21_query full_factor_row34_query).trans
    (by decide +kernel)

theorem full_entry_21_34 :
    IntegerResidualGenerated.H0.EntryIdentity 21 34 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 21 34
    314885014005015168 (-17818128666624) 164242054861824
    (full_gram_row21_query 34) (full_residual_row21_query 34)
    complete_dot_21_34 (by decide +kernel)

theorem complete_dot_21_35 :
    (∑ k, IntegerResidualGenerated.H0.cnum 21 k * IntegerResidualGenerated.H0.cnum 35 k) = 345935822964462 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 21 35
    fullFactorRow21 fullFactorRow35 full_factor_row21_query full_factor_row35_query).trans
    (by decide +kernel)

theorem full_entry_21_35 :
    IntegerResidualGenerated.H0.EntryIdentity 21 35 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 21 35
    663228514322475860 8599186349138 345935822964462
    (full_gram_row21_query 35) (full_residual_row21_query 35)
    complete_dot_21_35 (by decide +kernel)

theorem complete_dot_21_36 :
    (∑ k, IntegerResidualGenerated.H0.cnum 21 k * IntegerResidualGenerated.H0.cnum 36 k) = 164242045679753 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 21 36
    fullFactorRow21 fullFactorRow36 full_factor_row21_query full_factor_row36_query).trans
    (by decide +kernel)

theorem full_entry_21_36 :
    IntegerResidualGenerated.H0.EntryIdentity 21 36 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 21 36
    314885014005015168 (-214252963353) 164242045679753
    (full_gram_row21_query 36) (full_residual_row21_query 36)
    complete_dot_21_36 (by decide +kernel)

theorem complete_dot_21_37 :
    (∑ k, IntegerResidualGenerated.H0.cnum 21 k * IntegerResidualGenerated.H0.cnum 37 k) = (-94683535620443) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 21 37
    fullFactorRow21 fullFactorRow37 full_factor_row21_query full_factor_row37_query).trans
    (by decide +kernel)

theorem full_entry_21_37 :
    IntegerResidualGenerated.H0.EntryIdentity 21 37 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 21 37
    (-181527332438635040) 36736413900043 (-94683535620443)
    (full_gram_row21_query 37) (full_residual_row21_query 37)
    complete_dot_21_37 (by decide +kernel)

theorem complete_dot_21_38 :
    (∑ k, IntegerResidualGenerated.H0.cnum 21 k * IntegerResidualGenerated.H0.cnum 38 k) = (-78723915735025) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 21 38
    fullFactorRow21 fullFactorRow38 full_factor_row21_query full_factor_row38_query).trans
    (by decide +kernel)

theorem full_entry_21_38 :
    IntegerResidualGenerated.H0.EntryIdentity 21 38 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 21 38
    (-150929568841545780) 1129559885025 (-78723915735025)
    (full_gram_row21_query 38) (full_residual_row21_query 38)
    complete_dot_21_38 (by decide +kernel)

theorem complete_dot_21_39 :
    (∑ k, IntegerResidualGenerated.H0.cnum 21 k * IntegerResidualGenerated.H0.cnum 39 k) = (-78723916929515) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 21 39
    fullFactorRow21 fullFactorRow39 full_factor_row21_query full_factor_row39_query).trans
    (by decide +kernel)

theorem full_entry_21_39 :
    IntegerResidualGenerated.H0.EntryIdentity 21 39 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 21 39
    (-150929568841545780) 3419637307515 (-78723916929515)
    (full_gram_row21_query 39) (full_residual_row21_query 39)
    complete_dot_21_39 (by decide +kernel)

theorem complete_dot_21_40 :
    (∑ k, IntegerResidualGenerated.H0.cnum 21 k * IntegerResidualGenerated.H0.cnum 40 k) = (-78723918970459) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 21 40
    fullFactorRow21 fullFactorRow40 full_factor_row21_query full_factor_row40_query).trans
    (by decide +kernel)

theorem full_entry_21_40 :
    IntegerResidualGenerated.H0.EntryIdentity 21 40 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 21 40
    (-150929568841545780) 7332537185259 (-78723918970459)
    (full_gram_row21_query 40) (full_residual_row21_query 40)
    complete_dot_21_40 (by decide +kernel)

theorem complete_dot_21_41 :
    (∑ k, IntegerResidualGenerated.H0.cnum 21 k * IntegerResidualGenerated.H0.cnum 41 k) = 984649499334 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 21 41
    fullFactorRow21 fullFactorRow41 full_factor_row21_query full_factor_row41_query).trans
    (by decide +kernel)

theorem full_entry_21_41 :
    IntegerResidualGenerated.H0.EntryIdentity 21 41 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 21 41
    1887770547152490 (-457620154134) 984649499334
    (full_gram_row21_query 41) (full_residual_row21_query 41)
    complete_dot_21_41 (by decide +kernel)

theorem complete_dot_21_42 :
    (∑ k, IntegerResidualGenerated.H0.cnum 21 k * IntegerResidualGenerated.H0.cnum 42 k) = (-45535410791241) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 21 42
    fullFactorRow21 fullFactorRow42 full_factor_row21_query full_factor_row42_query).trans
    (by decide +kernel)

theorem full_entry_21_42 :
    IntegerResidualGenerated.H0.EntryIdentity 21 42 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 21 42
    (-87300526805747190) 8298630846441 (-45535410791241)
    (full_gram_row21_query 42) (full_residual_row21_query 42)
    complete_dot_21_42 (by decide +kernel)

theorem complete_dot_21_43 :
    (∑ k, IntegerResidualGenerated.H0.cnum 21 k * IntegerResidualGenerated.H0.cnum 43 k) = 984646729402 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 21 43
    fullFactorRow21 fullFactorRow43 full_factor_row21_query full_factor_row43_query).trans
    (by decide +kernel)

theorem full_entry_21_43 :
    IntegerResidualGenerated.H0.EntryIdentity 21 43 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 21 43
    1887770547152490 4852896246198 984646729402
    (full_gram_row21_query 43) (full_residual_row21_query 43)
    complete_dot_21_43 (by decide +kernel)

theorem complete_dot_21_44 :
    (∑ k, IntegerResidualGenerated.H0.cnum 21 k * IntegerResidualGenerated.H0.cnum 44 k) = (-45535407453403) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 21 44
    fullFactorRow21 fullFactorRow44 full_factor_row21_query full_factor_row44_query).trans
    (by decide +kernel)

theorem full_entry_21_44 :
    IntegerResidualGenerated.H0.EntryIdentity 21 44 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 21 44
    (-87300526805747190) 1899324495003 (-45535407453403)
    (full_gram_row21_query 44) (full_residual_row21_query 44)
    complete_dot_21_44 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_21_21 :
    (∑ k, IntegerResidualGenerated.K0.cnum 21 k * IntegerResidualGenerated.K0.cnum 21 k) = 159745028245924 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 21 21
    fullFactorRow21 fullFactorRow21 full_factor_row21_query full_factor_row21_query).trans
    (by decide +kernel)

theorem full_entry_21_21 :
    IntegerResidualGenerated.K0.EntryIdentity 21 21 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 21 21
    1160542665345899385 7219823531739929748 159745028245924
    (full_gram_row21_query 21) (full_residual_row21_query 21)
    complete_dot_21_21 (by decide +kernel)

theorem complete_dot_21_22 :
    (∑ k, IntegerResidualGenerated.K0.cnum 21 k * IntegerResidualGenerated.K0.cnum 22 k) = 90385126649417 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 21 22
    fullFactorRow21 fullFactorRow22 full_factor_row21_query full_factor_row22_query).trans
    (by decide +kernel)

theorem full_entry_21_22 :
    IntegerResidualGenerated.K0.EntryIdentity 21 22 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 21 22
    652560175251144105 78266102782659 90385126649417
    (full_gram_row21_query 22) (full_residual_row21_query 22)
    complete_dot_21_22 (by decide +kernel)

theorem complete_dot_21_23 :
    (∑ k, IntegerResidualGenerated.K0.cnum 21 k * IntegerResidualGenerated.K0.cnum 23 k) = (-65128771624957) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 21 23
    fullFactorRow21 fullFactorRow23 full_factor_row21_query full_factor_row23_query).trans
    (by decide +kernel)

theorem full_entry_21_23 :
    IntegerResidualGenerated.K0.EntryIdentity 21 23 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 21 23
    (-470215009082123910) (-62181093235239) (-65128771624957)
    (full_gram_row21_query 23) (full_residual_row21_query 23)
    complete_dot_21_23 (by decide +kernel)

theorem complete_dot_21_24 :
    (∑ k, IntegerResidualGenerated.K0.cnum 21 k * IntegerResidualGenerated.K0.cnum 24 k) = 23843240499447 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 21 24
    fullFactorRow21 fullFactorRow24 full_factor_row21_query full_factor_row24_query).trans
    (by decide +kernel)

theorem full_entry_21_24 :
    IntegerResidualGenerated.K0.EntryIdentity 21 24 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 21 24
    172142765725633560 (-18264780405531) 23843240499447
    (full_gram_row21_query 24) (full_residual_row21_query 24)
    complete_dot_21_24 (by decide +kernel)

theorem complete_dot_21_25 :
    (∑ k, IntegerResidualGenerated.K0.cnum 21 k * IntegerResidualGenerated.K0.cnum 25 k) = 23843245645155 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 21 25
    fullFactorRow21 fullFactorRow25 full_factor_row21_query full_factor_row25_query).trans
    (by decide +kernel)

theorem full_entry_21_25 :
    IntegerResidualGenerated.K0.EntryIdentity 21 25 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 21 25
    172142765725633560 (-55415624089815) 23843245645155
    (full_gram_row21_query 25) (full_residual_row21_query 25)
    complete_dot_21_25 (by decide +kernel)

theorem complete_dot_21_26 :
    (∑ k, IntegerResidualGenerated.K0.cnum 21 k * IntegerResidualGenerated.K0.cnum 26 k) = 23843248902628 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 21 26
    fullFactorRow21 fullFactorRow26 full_factor_row21_query full_factor_row26_query).trans
    (by decide +kernel)

theorem full_entry_21_26 :
    IntegerResidualGenerated.K0.EntryIdentity 21 26 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 21 26
    172142765725633560 (-78933839703444) 23843248902628
    (full_gram_row21_query 26) (full_residual_row21_query 26)
    complete_dot_21_26 (by decide +kernel)

theorem complete_dot_21_27 :
    (∑ k, IntegerResidualGenerated.K0.cnum 21 k * IntegerResidualGenerated.K0.cnum 27 k) = 30028037398548 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 21 27
    fullFactorRow21 fullFactorRow27 full_factor_row21_query full_factor_row27_query).trans
    (by decide +kernel)

theorem full_entry_21_27 :
    IntegerResidualGenerated.K0.EntryIdentity 21 27 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 21 27
    216795638824744320 25171717230396 30028037398548
    (full_gram_row21_query 27) (full_residual_row21_query 27)
    complete_dot_21_27 (by decide +kernel)

theorem complete_dot_21_28 :
    (∑ k, IntegerResidualGenerated.K0.cnum 21 k * IntegerResidualGenerated.K0.cnum 28 k) = 90385134292837 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 21 28
    fullFactorRow21 fullFactorRow28 full_factor_row21_query full_factor_row28_query).trans
    (by decide +kernel)

theorem full_entry_21_28 :
    IntegerResidualGenerated.K0.EntryIdentity 21 28 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 21 28
    652560175251144105 23082345438999 90385134292837
    (full_gram_row21_query 28) (full_residual_row21_query 28)
    complete_dot_21_28 (by decide +kernel)

theorem complete_dot_21_29 :
    (∑ k, IntegerResidualGenerated.K0.cnum 21 k * IntegerResidualGenerated.K0.cnum 29 k) = 30028035813666 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 21 29
    fullFactorRow21 fullFactorRow29 full_factor_row21_query full_factor_row29_query).trans
    (by decide +kernel)

theorem full_entry_21_29 :
    IntegerResidualGenerated.K0.EntryIdentity 21 29 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 21 29
    216795638824744320 36614205502182 30028035813666
    (full_gram_row21_query 29) (full_residual_row21_query 29)
    complete_dot_21_29 (by decide +kernel)

theorem complete_dot_21_30 :
    (∑ k, IntegerResidualGenerated.K0.cnum 21 k * IntegerResidualGenerated.K0.cnum 30 k) = (-65128771624957) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 21 30
    fullFactorRow21 fullFactorRow30 full_factor_row21_query full_factor_row30_query).trans
    (by decide +kernel)

theorem full_entry_21_30 :
    IntegerResidualGenerated.K0.EntryIdentity 21 30 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 21 30
    (-470215009082123910) (-62181093235239) (-65128771624957)
    (full_gram_row21_query 30) (full_residual_row21_query 30)
    complete_dot_21_30 (by decide +kernel)

theorem complete_dot_21_31 :
    (∑ k, IntegerResidualGenerated.K0.cnum 21 k * IntegerResidualGenerated.K0.cnum 31 k) = 23843240499447 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 21 31
    fullFactorRow21 fullFactorRow31 full_factor_row21_query full_factor_row31_query).trans
    (by decide +kernel)

theorem full_entry_21_31 :
    IntegerResidualGenerated.K0.EntryIdentity 21 31 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 21 31
    172142765725633560 (-18264780405531) 23843240499447
    (full_gram_row21_query 31) (full_residual_row21_query 31)
    complete_dot_21_31 (by decide +kernel)

theorem complete_dot_21_32 :
    (∑ k, IntegerResidualGenerated.K0.cnum 21 k * IntegerResidualGenerated.K0.cnum 32 k) = 23843245645155 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 21 32
    fullFactorRow21 fullFactorRow32 full_factor_row21_query full_factor_row32_query).trans
    (by decide +kernel)

theorem full_entry_21_32 :
    IntegerResidualGenerated.K0.EntryIdentity 21 32 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 21 32
    172142765725633560 (-55415624089815) 23843245645155
    (full_gram_row21_query 32) (full_residual_row21_query 32)
    complete_dot_21_32 (by decide +kernel)

theorem complete_dot_21_33 :
    (∑ k, IntegerResidualGenerated.K0.cnum 21 k * IntegerResidualGenerated.K0.cnum 33 k) = 23843248902628 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 21 33
    fullFactorRow21 fullFactorRow33 full_factor_row21_query full_factor_row33_query).trans
    (by decide +kernel)

theorem full_entry_21_33 :
    IntegerResidualGenerated.K0.EntryIdentity 21 33 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 21 33
    172142765725633560 (-78933839703444) 23843248902628
    (full_gram_row21_query 33) (full_residual_row21_query 33)
    complete_dot_21_33 (by decide +kernel)

theorem complete_dot_21_34 :
    (∑ k, IntegerResidualGenerated.K0.cnum 21 k * IntegerResidualGenerated.K0.cnum 34 k) = 30028037398548 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 21 34
    fullFactorRow21 fullFactorRow34 full_factor_row21_query full_factor_row34_query).trans
    (by decide +kernel)

theorem full_entry_21_34 :
    IntegerResidualGenerated.K0.EntryIdentity 21 34 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 21 34
    216795638824744320 25171717230396 30028037398548
    (full_gram_row21_query 34) (full_residual_row21_query 34)
    complete_dot_21_34 (by decide +kernel)

theorem complete_dot_21_35 :
    (∑ k, IntegerResidualGenerated.K0.cnum 21 k * IntegerResidualGenerated.K0.cnum 35 k) = 90385134292837 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 21 35
    fullFactorRow21 fullFactorRow35 full_factor_row21_query full_factor_row35_query).trans
    (by decide +kernel)

theorem full_entry_21_35 :
    IntegerResidualGenerated.K0.EntryIdentity 21 35 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 21 35
    652560175251144105 23082345438999 90385134292837
    (full_gram_row21_query 35) (full_residual_row21_query 35)
    complete_dot_21_35 (by decide +kernel)

theorem complete_dot_21_36 :
    (∑ k, IntegerResidualGenerated.K0.cnum 21 k * IntegerResidualGenerated.K0.cnum 36 k) = 30028035813666 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 21 36
    fullFactorRow21 fullFactorRow36 full_factor_row21_query full_factor_row36_query).trans
    (by decide +kernel)

theorem full_entry_21_36 :
    IntegerResidualGenerated.K0.EntryIdentity 21 36 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 21 36
    216795638824744320 36614205502182 30028035813666
    (full_gram_row21_query 36) (full_residual_row21_query 36)
    complete_dot_21_36 (by decide +kernel)

theorem complete_dot_21_37 :
    (∑ k, IntegerResidualGenerated.K0.cnum 21 k * IntegerResidualGenerated.K0.cnum 37 k) = (-88279385810150) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 21 37
    fullFactorRow21 fullFactorRow37 full_factor_row21_query full_factor_row37_query).trans
    (by decide +kernel)

theorem full_entry_21_37 :
    IntegerResidualGenerated.K0.EntryIdentity 21 37 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 21 37
    (-637357154710120020) (-28581415924050) (-88279385810150)
    (full_gram_row21_query 37) (full_residual_row21_query 37)
    complete_dot_21_37 (by decide +kernel)

theorem complete_dot_21_38 :
    (∑ k, IntegerResidualGenerated.K0.cnum 21 k * IntegerResidualGenerated.K0.cnum 38 k) = 57589057555951 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 21 38
    fullFactorRow21 fullFactorRow38 full_factor_row21_query full_factor_row38_query).trans
    (by decide +kernel)

theorem full_entry_21_38 :
    IntegerResidualGenerated.K0.EntryIdentity 21 38 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 21 38
    415779953383582884 30545681864877 57589057555951
    (full_gram_row21_query 38) (full_residual_row21_query 38)
    complete_dot_21_38 (by decide +kernel)

theorem complete_dot_21_39 :
    (∑ k, IntegerResidualGenerated.K0.cnum 21 k * IntegerResidualGenerated.K0.cnum 39 k) = 57589057646175 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 21 39
    fullFactorRow21 fullFactorRow39 full_factor_row21_query full_factor_row39_query).trans
    (by decide +kernel)

theorem full_entry_21_39 :
    IntegerResidualGenerated.K0.EntryIdentity 21 39 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 21 39
    415779953383582884 29894285065725 57589057646175
    (full_gram_row21_query 39) (full_residual_row21_query 39)
    complete_dot_21_39 (by decide +kernel)

theorem complete_dot_21_40 :
    (∑ k, IntegerResidualGenerated.K0.cnum 21 k * IntegerResidualGenerated.K0.cnum 40 k) = 57589058681008 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 21 40
    fullFactorRow21 fullFactorRow40 full_factor_row21_query full_factor_row40_query).trans
    (by decide +kernel)

theorem full_entry_21_40 :
    IntegerResidualGenerated.K0.EntryIdentity 21 40 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 21 40
    415779953383582884 22423025712816 57589058681008
    (full_gram_row21_query 40) (full_residual_row21_query 40)
    complete_dot_21_40 (by decide +kernel)

theorem complete_dot_21_41 :
    (∑ k, IntegerResidualGenerated.K0.cnum 21 k * IntegerResidualGenerated.K0.cnum 41 k) = 23843235675076 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 21 41
    fullFactorRow21 fullFactorRow41 full_factor_row21_query full_factor_row41_query).trans
    (by decide +kernel)

theorem full_entry_21_41 :
    IntegerResidualGenerated.K0.EntryIdentity 21 41 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 21 41
    172142765725633560 16566083082252 23843235675076
    (full_gram_row21_query 41) (full_residual_row21_query 41)
    complete_dot_21_41 (by decide +kernel)

theorem complete_dot_21_42 :
    (∑ k, IntegerResidualGenerated.K0.cnum 21 k * IntegerResidualGenerated.K0.cnum 42 k) = 17551929068894 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 21 42
    fullFactorRow21 fullFactorRow42 full_factor_row21_query full_factor_row42_query).trans
    (by decide +kernel)

theorem full_entry_21_42 :
    IntegerResidualGenerated.K0.EntryIdentity 21 42 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 21 42
    126720950987036340 7397520298938 17551929068894
    (full_gram_row21_query 42) (full_residual_row21_query 42)
    complete_dot_21_42 (by decide +kernel)

theorem complete_dot_21_43 :
    (∑ k, IntegerResidualGenerated.K0.cnum 21 k * IntegerResidualGenerated.K0.cnum 43 k) = 23843229722817 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 21 43
    fullFactorRow21 fullFactorRow43 full_factor_row21_query full_factor_row43_query).trans
    (by decide +kernel)

theorem full_entry_21_43 :
    IntegerResidualGenerated.K0.EntryIdentity 21 43 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 21 43
    172142765725633560 59540041899459 23843229722817
    (full_gram_row21_query 43) (full_residual_row21_query 43)
    complete_dot_21_43 (by decide +kernel)

theorem complete_dot_21_44 :
    (∑ k, IntegerResidualGenerated.K0.cnum 21 k * IntegerResidualGenerated.K0.cnum 44 k) = 17551925102417 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 21 44
    fullFactorRow21 fullFactorRow44 full_factor_row21_query full_factor_row44_query).trans
    (by decide +kernel)

theorem full_entry_21_44 :
    IntegerResidualGenerated.K0.EntryIdentity 21 44 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 21 44
    126720950987036340 36034583848659 17551925102417
    (full_gram_row21_query 44) (full_residual_row21_query 44)
    complete_dot_21_44 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
