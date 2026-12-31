/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row07
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row07_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row07.full_residual_row07_query
   digest: Exact full_residual_row07_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.RowSliceSupport
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Correspondence.ResidualAll
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.PilotEntryQueries

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def fullResidualRow07 : Index → Int :=
  ![(-12811129236750), (-5084096705142), 8574718073610,
    10905635095080, 4052011539873, 20821371482153,
    (-4850348685655), 1917230163433992264, (-10505030462667),
    23566976648787, (-12395212523265), 9286408964789,
    (-10505030462667), 23566976648787, (-12395212523265),
    9286408964789, 8828190574489, 7785464150607,
    880375251756, (-20643119111394), (-31454894239548),
    (-980657510547), (-980657510547), 8828190574489,
    7785464150607, 880375251756, (-20643119111394),
    (-31454894239548), (-980657510547), (-980657510547),
    8828190574489, 7785464150607, 880375251756,
    (-20643119111394), (-31454894239548), (-980657510547),
    (-980657510547), 8828190574489, 7785464150607,
    880375251756, (-20643119111394), (-31454894239548),
    (-980657510547), (-980657510547), (-17323904269386),
    (-17323904269386), (-17323904269386), 8828190574489,
    7785464150607, 880375251756, (-20643119111394),
    (-31454894239548), (-980657510547), (-980657510547),
    (-17323904269386), (-17323904269386), (-17323904269386),
    8828190574489, 7785464150607, 880375251756,
    (-20643119111394), (-31454894239548), (-980657510547),
    (-980657510547), (-17323904269386), (-17323904269386),
    (-17323904269386)]

def fullResidualRow07List : List Int :=
  [(-12811129236750), (-5084096705142), 8574718073610,
    10905635095080, 4052011539873, 20821371482153,
    (-4850348685655), 1917230163433992264, (-10505030462667),
    23566976648787, (-12395212523265), 9286408964789,
    (-10505030462667), 23566976648787, (-12395212523265),
    9286408964789, 8828190574489, 7785464150607,
    880375251756, (-20643119111394), (-31454894239548),
    (-980657510547), (-980657510547), 8828190574489,
    7785464150607, 880375251756, (-20643119111394),
    (-31454894239548), (-980657510547), (-980657510547),
    8828190574489, 7785464150607, 880375251756,
    (-20643119111394), (-31454894239548), (-980657510547),
    (-980657510547), 8828190574489, 7785464150607,
    880375251756, (-20643119111394), (-31454894239548),
    (-980657510547), (-980657510547), (-17323904269386),
    (-17323904269386), (-17323904269386), 8828190574489,
    7785464150607, 880375251756, (-20643119111394),
    (-31454894239548), (-980657510547), (-980657510547),
    (-17323904269386), (-17323904269386), (-17323904269386),
    8828190574489, 7785464150607, 880375251756,
    (-20643119111394), (-31454894239548), (-980657510547),
    (-980657510547), (-17323904269386), (-17323904269386),
    (-17323904269386)]

theorem full_residual_row07_slice :
    (completeResidualFlat.drop 469).take 67 = fullResidualRow07List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row07_query (j : Index) :
    IntegerResidualGenerated.H0.rnum 7 j = fullResidualRow07 j := by
  change IntegerResidualGenerated.H0.residualNumerators[469 + j.val]! = fullResidualRow07 j
  refine array_entry_of_cached_list_row
    IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow07List
    469 67 j (fullResidualRow07 j) complete_residual_actual_toList full_residual_row07_slice ?_
  fin_cases j <;> decide +kernel
end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
