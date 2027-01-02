/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row28
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row28_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row28.full_residual_row28_query
   digest: Exact full_residual_row28_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.RowSliceSupport
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Correspondence.ResidualAll
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.PilotEntryQueries

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def fullResidualRow28 : Index → Int :=
  ![(-12811129236750), (-5052680175686), 3791858840770,
    8893722421870, 23391278771835, 6658945601022,
    2675743879809, (-980657510547), 8558440420398,
    (-3614252249244), (-8611860357165), (-12615808110399),
    (-2286273521415), (-6719827462062), (-3263647040940),
    (-9609948536331), 11582718251364, (-11331526015095),
    (-16760153500233), (-3460601099670), 1242599318532,
    8599186349138, (-3572332126506), 21865489076871,
    (-6422629624476), (-10015343514813), 1367356816332,
    1377709438061, 1917242838912543714, 11275148402903,
    14025550580730, (-8131351360704), (-12475111487982),
    (-1270860391515), 7532745996633, 32115817299665,
    15119043251598, 33774324934636, 1511468241426,
    7014371927706, 2100250254531, (-14170845097266),
    (-14350909525017), (-8898649710522), (-8459300094960),
    793659340695, (-751803144378), 33774324934636,
    1511468241426, 7014371927706, 2100250254531,
    (-14170845097266), (-14350909525017), (-8898649710522),
    (-8459300094960), 793659340695, (-751803144378),
    33774324934636, 1511468241426, 7014371927706,
    2100250254531, (-14170845097266), (-14350909525017),
    (-8898649710522), (-8459300094960), 793659340695,
    (-751803144378)]

def fullResidualRow28List : List Int :=
  [(-12811129236750), (-5052680175686), 3791858840770,
    8893722421870, 23391278771835, 6658945601022,
    2675743879809, (-980657510547), 8558440420398,
    (-3614252249244), (-8611860357165), (-12615808110399),
    (-2286273521415), (-6719827462062), (-3263647040940),
    (-9609948536331), 11582718251364, (-11331526015095),
    (-16760153500233), (-3460601099670), 1242599318532,
    8599186349138, (-3572332126506), 21865489076871,
    (-6422629624476), (-10015343514813), 1367356816332,
    1377709438061, 1917242838912543714, 11275148402903,
    14025550580730, (-8131351360704), (-12475111487982),
    (-1270860391515), 7532745996633, 32115817299665,
    15119043251598, 33774324934636, 1511468241426,
    7014371927706, 2100250254531, (-14170845097266),
    (-14350909525017), (-8898649710522), (-8459300094960),
    793659340695, (-751803144378), 33774324934636,
    1511468241426, 7014371927706, 2100250254531,
    (-14170845097266), (-14350909525017), (-8898649710522),
    (-8459300094960), 793659340695, (-751803144378),
    33774324934636, 1511468241426, 7014371927706,
    2100250254531, (-14170845097266), (-14350909525017),
    (-8898649710522), (-8459300094960), 793659340695,
    (-751803144378)]

theorem full_residual_row28_slice :
    (completeResidualFlat.drop 1876).take 67 = fullResidualRow28List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row28_query (j : Index) :
    IntegerResidualGenerated.H0.rnum 28 j = fullResidualRow28 j := by
  change IntegerResidualGenerated.H0.residualNumerators[1876 + j.val]! = fullResidualRow28 j
  refine array_entry_of_cached_list_row
    IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow28List
    1876 67 j (fullResidualRow28 j) complete_residual_actual_toList full_residual_row28_slice ?_
  fin_cases j <;> decide +kernel
end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
