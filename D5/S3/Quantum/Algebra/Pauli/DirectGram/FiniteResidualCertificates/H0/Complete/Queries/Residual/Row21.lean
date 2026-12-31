/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row21
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row21_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row21.full_residual_row21_query
   digest: Exact full_residual_row21_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.RowSliceSupport
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Correspondence.ResidualAll
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.PilotEntryQueries

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def fullResidualRow21 : Index → Int :=
  ![(-12811129236750), (-5052680175686), 3791858840770,
    8893722421870, 23391278771835, 6658945601022,
    2675743879809, (-980657510547), 8558440420398,
    (-3614252249244), (-8611860357165), (-12615808110399),
    (-2286273521415), (-6719827462062), (-3263647040940),
    (-9609948536331), 6908324691708, (-16860468117987),
    (-18003852284769), (-16683242057547), (-27296650413505),
    1917163590719016354, (-32470654433833), 4384840167396,
    (-41025797241), (-472365347025), 651237139839,
    (-17818128666624), 8599186349138, (-214252963353),
    4384840167396, (-41025797241), (-472365347025),
    651237139839, (-17818128666624), 8599186349138,
    (-214252963353), 36736413900043, 1129559885025,
    3419637307515, 7332537185259, (-457620154134),
    8298630846441, 4852896246198, 1899324495003,
    2350425545325, 2350425545325, 36736413900043,
    1129559885025, 3419637307515, 7332537185259,
    (-457620154134), 8298630846441, 4852896246198,
    1899324495003, 2350425545325, 2350425545325,
    36736413900043, 1129559885025, 3419637307515,
    7332537185259, (-457620154134), 8298630846441,
    4852896246198, 1899324495003, 2350425545325,
    2350425545325]

def fullResidualRow21List : List Int :=
  [(-12811129236750), (-5052680175686), 3791858840770,
    8893722421870, 23391278771835, 6658945601022,
    2675743879809, (-980657510547), 8558440420398,
    (-3614252249244), (-8611860357165), (-12615808110399),
    (-2286273521415), (-6719827462062), (-3263647040940),
    (-9609948536331), 6908324691708, (-16860468117987),
    (-18003852284769), (-16683242057547), (-27296650413505),
    1917163590719016354, (-32470654433833), 4384840167396,
    (-41025797241), (-472365347025), 651237139839,
    (-17818128666624), 8599186349138, (-214252963353),
    4384840167396, (-41025797241), (-472365347025),
    651237139839, (-17818128666624), 8599186349138,
    (-214252963353), 36736413900043, 1129559885025,
    3419637307515, 7332537185259, (-457620154134),
    8298630846441, 4852896246198, 1899324495003,
    2350425545325, 2350425545325, 36736413900043,
    1129559885025, 3419637307515, 7332537185259,
    (-457620154134), 8298630846441, 4852896246198,
    1899324495003, 2350425545325, 2350425545325,
    36736413900043, 1129559885025, 3419637307515,
    7332537185259, (-457620154134), 8298630846441,
    4852896246198, 1899324495003, 2350425545325,
    2350425545325]

theorem full_residual_row21_slice :
    (completeResidualFlat.drop 1407).take 67 = fullResidualRow21List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row21_query (j : Index) :
    IntegerResidualGenerated.H0.rnum 21 j = fullResidualRow21 j := by
  change IntegerResidualGenerated.H0.residualNumerators[1407 + j.val]! = fullResidualRow21 j
  refine array_entry_of_cached_list_row
    IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow21List
    1407 67 j (fullResidualRow21 j) complete_residual_actual_toList full_residual_row21_slice ?_
  fin_cases j <;> decide +kernel
end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
