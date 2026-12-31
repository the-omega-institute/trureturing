/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Upper/Rows48/Row48Part00
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_entry_48_48 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Upper/Rows48/Row48Part00.full_entry_48_48
   digest: Exact full_entry_48_48 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row48
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row49
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row50
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row51
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row52
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row53
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row54
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row55
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row56
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row57
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row58
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row59
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row60
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row61
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row62
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row63
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row64
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Gram.Row48
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Residual.Row48
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow66
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Pilot

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_dot_48_48 :
    (∑ k, IntegerResidualGenerated.H0.cnum 48 k * IntegerResidualGenerated.H0.cnum 48 k) = 538254951779646 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 48 48
    fullFactorRow48 fullFactorRow48 full_factor_row48_query full_factor_row48_query).trans
    (by decide +kernel)

theorem full_entry_48_48 :
    IntegerResidualGenerated.H0.EntryIdentity 48 48 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 48 48
    1033860157683250755 1917225876361664154 538254951779646
    (full_gram_row48_query 48) (full_residual_row48_query 48)
    complete_dot_48_48 (by decide +kernel)

theorem complete_dot_48_49 :
    (∑ k, IntegerResidualGenerated.H0.cnum 48 k * IntegerResidualGenerated.H0.cnum 49 k) = 345935807923052 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 48 49
    fullFactorRow48 fullFactorRow49 full_factor_row48_query full_factor_row49_query).trans
    (by decide +kernel)

theorem full_entry_48_49 :
    IntegerResidualGenerated.H0.EntryIdentity 48 49 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 48 49
    663228514322475860 37436592642548 345935807923052
    (full_gram_row48_query 49) (full_residual_row48_query 49)
    complete_dot_48_49 (by decide +kernel)

theorem complete_dot_48_50 :
    (∑ k, IntegerResidualGenerated.H0.cnum 48 k * IntegerResidualGenerated.H0.cnum 50 k) = 345935819540802 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 48 50
    fullFactorRow48 fullFactorRow50 full_factor_row48_query full_factor_row50_query).trans
    (by decide +kernel)

theorem full_entry_48_50 :
    IntegerResidualGenerated.H0.EntryIdentity 48 50 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 48 50
    663228514322475860 15163030724798 345935819540802
    (full_gram_row48_query 50) (full_residual_row48_query 50)
    complete_dot_48_50 (by decide +kernel)

theorem complete_dot_48_51 :
    (∑ k, IntegerResidualGenerated.H0.cnum 48 k * IntegerResidualGenerated.H0.cnum 51 k) = (-45535413139294) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 48 51
    fullFactorRow48 fullFactorRow51 full_factor_row48_query full_factor_row51_query).trans
    (by decide +kernel)

theorem full_entry_48_51 :
    IntegerResidualGenerated.H0.EntryIdentity 48 51 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 48 51
    (-87300526805747190) 12800320406094 (-45535413139294)
    (full_gram_row48_query 51) (full_residual_row48_query 51)
    complete_dot_48_51 (by decide +kernel)

theorem complete_dot_48_52 :
    (∑ k, IntegerResidualGenerated.H0.cnum 48 k * IntegerResidualGenerated.H0.cnum 52 k) = (-45535407241389) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 48 52
    fullFactorRow48 fullFactorRow52 full_factor_row48_query full_factor_row52_query).trans
    (by decide +kernel)

theorem full_entry_48_52 :
    IntegerResidualGenerated.H0.EntryIdentity 48 52 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 48 52
    (-87300526805747190) 1492851042189 (-45535407241389)
    (full_gram_row48_query 52) (full_residual_row48_query 52)
    complete_dot_48_52 (by decide +kernel)

theorem complete_dot_48_53 :
    (∑ k, IntegerResidualGenerated.H0.cnum 48 k * IntegerResidualGenerated.H0.cnum 53 k) = (-45535409324216) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 48 53
    fullFactorRow48 fullFactorRow53 full_factor_row48_query full_factor_row53_query).trans
    (by decide +kernel)

theorem full_entry_48_53 :
    IntegerResidualGenerated.H0.EntryIdentity 48 53 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 48 53
    (-87300526805747190) 5486049049416 (-45535409324216)
    (full_gram_row48_query 53) (full_residual_row48_query 53)
    complete_dot_48_53 (by decide +kernel)

theorem complete_dot_48_54 :
    (∑ k, IntegerResidualGenerated.H0.cnum 48 k * IntegerResidualGenerated.H0.cnum 54 k) = (-45535406602558) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 48 54
    fullFactorRow48 fullFactorRow54 full_factor_row48_query full_factor_row54_query).trans
    (by decide +kernel)

theorem full_entry_48_54 :
    IntegerResidualGenerated.H0.EntryIdentity 48 54 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 48 54
    (-87300526805747190) 268083610158 (-45535406602558)
    (full_gram_row48_query 54) (full_residual_row48_query 54)
    complete_dot_48_54 (by decide +kernel)

theorem complete_dot_48_55 :
    (∑ k, IntegerResidualGenerated.H0.cnum 48 k * IntegerResidualGenerated.H0.cnum 55 k) = (-45535407541522) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 48 55
    fullFactorRow48 fullFactorRow55 full_factor_row48_query full_factor_row55_query).trans
    (by decide +kernel)

theorem full_entry_48_55 :
    IntegerResidualGenerated.H0.EntryIdentity 48 55 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 48 55
    (-87300526805747190) 2068266329922 (-45535407541522)
    (full_gram_row48_query 55) (full_residual_row48_query 55)
    complete_dot_48_55 (by decide +kernel)

theorem complete_dot_48_56 :
    (∑ k, IntegerResidualGenerated.H0.cnum 48 k * IntegerResidualGenerated.H0.cnum 56 k) = (-45535408085721) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 48 56
    fullFactorRow48 fullFactorRow56 full_factor_row48_query full_factor_row56_query).trans
    (by decide +kernel)

theorem full_entry_48_56 :
    IntegerResidualGenerated.H0.EntryIdentity 48 56 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 48 56
    (-87300526805747190) 3111605196921 (-45535408085721)
    (full_gram_row48_query 56) (full_residual_row48_query 56)
    complete_dot_48_56 (by decide +kernel)

theorem complete_dot_48_57 :
    (∑ k, IntegerResidualGenerated.H0.cnum 48 k * IntegerResidualGenerated.H0.cnum 57 k) = 18031325107531 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 48 57
    fullFactorRow48 fullFactorRow57 full_factor_row48_query full_factor_row57_query).trans
    (by decide +kernel)

theorem full_entry_48_57 :
    IntegerResidualGenerated.H0.EntryIdentity 48 57 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 48 57
    34569671460686817 (-3066796723731) 18031325107531
    (full_gram_row48_query 57) (full_residual_row48_query 57)
    complete_dot_48_57 (by decide +kernel)

theorem complete_dot_48_58 :
    (∑ k, IntegerResidualGenerated.H0.cnum 48 k * IntegerResidualGenerated.H0.cnum 58 k) = 345935814054241 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 48 58
    fullFactorRow48 fullFactorRow58 full_factor_row48_query full_factor_row58_query).trans
    (by decide +kernel)

theorem full_entry_48_58 :
    IntegerResidualGenerated.H0.EntryIdentity 48 58 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 48 58
    663228514322475860 25681870960559 345935814054241
    (full_gram_row48_query 58) (full_residual_row48_query 58)
    complete_dot_48_58 (by decide +kernel)

theorem complete_dot_48_59 :
    (∑ k, IntegerResidualGenerated.H0.cnum 48 k * IntegerResidualGenerated.H0.cnum 59 k) = 164242033071456 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 48 59
    fullFactorRow48 fullFactorRow59 full_factor_row48_query full_factor_row59_query).trans
    (by decide +kernel)

theorem full_entry_48_59 :
    IntegerResidualGenerated.H0.EntryIdentity 48 59 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 48 59
    314885014005015168 23958386653344 164242033071456
    (full_gram_row48_query 59) (full_residual_row48_query 59)
    complete_dot_48_59 (by decide +kernel)

theorem complete_dot_48_60 :
    (∑ k, IntegerResidualGenerated.H0.cnum 48 k * IntegerResidualGenerated.H0.cnum 60 k) = 164242044689206 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 48 60
    fullFactorRow48 fullFactorRow60 full_factor_row48_query full_factor_row60_query).trans
    (by decide +kernel)

theorem full_entry_48_60 :
    IntegerResidualGenerated.H0.EntryIdentity 48 60 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 48 60
    314885014005015168 1684824735594 164242044689206
    (full_gram_row48_query 60) (full_residual_row48_query 60)
    complete_dot_48_60 (by decide +kernel)

theorem complete_dot_48_61 :
    (∑ k, IntegerResidualGenerated.H0.cnum 48 k * IntegerResidualGenerated.H0.cnum 61 k) = 984643041163 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 48 61
    fullFactorRow48 fullFactorRow61 full_factor_row48_query full_factor_row61_query).trans
    (by decide +kernel)

theorem full_entry_48_61 :
    IntegerResidualGenerated.H0.EntryIdentity 48 61 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 48 61
    1887770547152490 11923991745237 984643041163
    (full_gram_row48_query 61) (full_residual_row48_query 61)
    complete_dot_48_61 (by decide +kernel)

theorem complete_dot_48_62 :
    (∑ k, IntegerResidualGenerated.H0.cnum 48 k * IntegerResidualGenerated.H0.cnum 62 k) = 984648939068 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 48 62
    fullFactorRow48 fullFactorRow62 full_factor_row48_query full_factor_row62_query).trans
    (by decide +kernel)

theorem full_entry_48_62 :
    IntegerResidualGenerated.H0.EntryIdentity 48 62 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 48 62
    1887770547152490 616522381332 984648939068
    (full_gram_row48_query 62) (full_residual_row48_query 62)
    complete_dot_48_62 (by decide +kernel)

theorem complete_dot_48_63 :
    (∑ k, IntegerResidualGenerated.H0.cnum 48 k * IntegerResidualGenerated.H0.cnum 63 k) = 984646856241 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 48 63
    fullFactorRow48 fullFactorRow63 full_factor_row48_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_48_63 :
    IntegerResidualGenerated.H0.EntryIdentity 48 63 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 48 63
    1887770547152490 4609720388559 984646856241
    (full_gram_row48_query 63) (full_residual_row48_query 63)
    complete_dot_48_63 (by decide +kernel)

theorem complete_dot_48_64 :
    (∑ k, IntegerResidualGenerated.H0.cnum 48 k * IntegerResidualGenerated.H0.cnum 64 k) = 984649577899 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 48 64
    fullFactorRow48 fullFactorRow64 full_factor_row48_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_48_64 :
    IntegerResidualGenerated.H0.EntryIdentity 48 64 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 48 64
    1887770547152490 (-608245050699) 984649577899
    (full_gram_row48_query 64) (full_residual_row48_query 64)
    complete_dot_48_64 (by decide +kernel)

theorem complete_dot_48_65 :
    (∑ k, IntegerResidualGenerated.H0.cnum 48 k * IntegerResidualGenerated.H0.cnum 65 k) = 984648638935 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 48 65
    fullFactorRow48 factorRow65 full_factor_row48_query factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_48_65 :
    IntegerResidualGenerated.H0.EntryIdentity 48 65 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 48 65
    1887770547152490 1191937669065 984648638935
    (full_gram_row48_query 65) (full_residual_row48_query 65)
    complete_dot_48_65 (by decide +kernel)

theorem complete_dot_48_66 :
    (∑ k, IntegerResidualGenerated.H0.cnum 48 k * IntegerResidualGenerated.H0.cnum 66 k) = 984648094736 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 48 66
    fullFactorRow48 factorRow66 full_factor_row48_query factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_48_66 :
    IntegerResidualGenerated.H0.EntryIdentity 48 66 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 48 66
    1887770547152490 2235276536064 984648094736
    (full_gram_row48_query 66) (full_residual_row48_query 66)
    complete_dot_48_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
