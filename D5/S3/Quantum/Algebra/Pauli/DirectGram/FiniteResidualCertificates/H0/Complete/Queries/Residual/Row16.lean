/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row16
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row16_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row16.full_residual_row16_query
   digest: Exact full_residual_row16_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.RowSliceSupport
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Correspondence.ResidualAll
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.PilotEntryQueries

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def fullResidualRow16 : Index → Int :=
  ![8343964766775, (-7262953463220), 11558546181156,
    (-9346724720502), (-7525709694672), (-435684396290),
    8061912175603, 8828190574489, 514193482491,
    (-265285488611), 13081690795888, 14799987943741,
    (-1179492556125), 818086452469, 12159733758601,
    19533169938139, 1917200857762857810, 14330530630284,
    3360977528634, 10861740778185, 15850466493873,
    6908324691708, 4780089708834, 7404227017506,
    19004924189940, 8035371088290, 15536134337841,
    20524860053529, 11582718251364, 9454483268490,
    7404227017506, 19004924189940, 8035371088290,
    15536134337841, 20524860053529, 11582718251364,
    9454483268490, (-16960758122334), 3404219970580,
    (-7565333131070), (-64569881519), 4924155834169,
    (-4017985967996), (-6146220950870), 14570267029329,
    19244660588985, 19244660588985, (-16960758122334),
    3404219970580, (-7565333131070), (-64569881519),
    4924155834169, (-4017985967996), (-6146220950870),
    14570267029329, 19244660588985, 19244660588985,
    (-16960758122334), 3404219970580, (-7565333131070),
    (-64569881519), 4924155834169, (-4017985967996),
    (-6146220950870), 14570267029329, 19244660588985,
    19244660588985]

def fullResidualRow16List : List Int :=
  [8343964766775, (-7262953463220), 11558546181156,
    (-9346724720502), (-7525709694672), (-435684396290),
    8061912175603, 8828190574489, 514193482491,
    (-265285488611), 13081690795888, 14799987943741,
    (-1179492556125), 818086452469, 12159733758601,
    19533169938139, 1917200857762857810, 14330530630284,
    3360977528634, 10861740778185, 15850466493873,
    6908324691708, 4780089708834, 7404227017506,
    19004924189940, 8035371088290, 15536134337841,
    20524860053529, 11582718251364, 9454483268490,
    7404227017506, 19004924189940, 8035371088290,
    15536134337841, 20524860053529, 11582718251364,
    9454483268490, (-16960758122334), 3404219970580,
    (-7565333131070), (-64569881519), 4924155834169,
    (-4017985967996), (-6146220950870), 14570267029329,
    19244660588985, 19244660588985, (-16960758122334),
    3404219970580, (-7565333131070), (-64569881519),
    4924155834169, (-4017985967996), (-6146220950870),
    14570267029329, 19244660588985, 19244660588985,
    (-16960758122334), 3404219970580, (-7565333131070),
    (-64569881519), 4924155834169, (-4017985967996),
    (-6146220950870), 14570267029329, 19244660588985,
    19244660588985]

theorem full_residual_row16_slice :
    (completeResidualFlat.drop 1072).take 67 = fullResidualRow16List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row16_query (j : Index) :
    IntegerResidualGenerated.H0.rnum 16 j = fullResidualRow16 j := by
  change IntegerResidualGenerated.H0.residualNumerators[1072 + j.val]! = fullResidualRow16 j
  refine array_entry_of_cached_list_row
    IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow16List
    1072 67 j (fullResidualRow16 j) complete_residual_actual_toList full_residual_row16_slice ?_
  fin_cases j <;> decide +kernel
end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
