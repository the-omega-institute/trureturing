/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row14
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row14_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row14.full_residual_row14_query
   digest: Exact full_residual_row14_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.RowSliceSupport
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Correspondence.ResidualAll
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.PilotEntryQueries

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def fullResidualRow14 : Index → Int :=
  ![(-12811129236750), (-5084096705142), 7723253983170,
    15333649154226, 4550129734410, 17147942299059,
    (-12824846550703), (-12395212523265), 14271071175192,
    297045371337, (-24496737480688), (-25738057239609),
    (-4753008212370), 12667762948082, 1917189542659199523,
    (-24426751975384), 12159733758601, 19215845270622,
    3181333797291, 8258832580713, (-8042186176596),
    (-3263647040940), (-2896722520185), 12159733758601,
    19215845270622, 3181333797291, 8258832580713,
    (-8042186176596), (-3263647040940), (-2896722520185),
    12159733758601, 19215845270622, 3181333797291,
    8258832580713, (-8042186176596), (-3263647040940),
    (-2896722520185), 12159733758601, 19215845270622,
    3181333797291, 8258832580713, (-8042186176596),
    (-3263647040940), (-2896722520185), 11400302808180,
    11400302808180, 11400302808180, 12159733758601,
    19215845270622, 3181333797291, 8258832580713,
    (-8042186176596), (-3263647040940), (-2896722520185),
    11400302808180, 11400302808180, 11400302808180,
    12159733758601, 19215845270622, 3181333797291,
    8258832580713, (-8042186176596), (-3263647040940),
    (-2896722520185), 11400302808180, 11400302808180,
    11400302808180]

def fullResidualRow14List : List Int :=
  [(-12811129236750), (-5084096705142), 7723253983170,
    15333649154226, 4550129734410, 17147942299059,
    (-12824846550703), (-12395212523265), 14271071175192,
    297045371337, (-24496737480688), (-25738057239609),
    (-4753008212370), 12667762948082, 1917189542659199523,
    (-24426751975384), 12159733758601, 19215845270622,
    3181333797291, 8258832580713, (-8042186176596),
    (-3263647040940), (-2896722520185), 12159733758601,
    19215845270622, 3181333797291, 8258832580713,
    (-8042186176596), (-3263647040940), (-2896722520185),
    12159733758601, 19215845270622, 3181333797291,
    8258832580713, (-8042186176596), (-3263647040940),
    (-2896722520185), 12159733758601, 19215845270622,
    3181333797291, 8258832580713, (-8042186176596),
    (-3263647040940), (-2896722520185), 11400302808180,
    11400302808180, 11400302808180, 12159733758601,
    19215845270622, 3181333797291, 8258832580713,
    (-8042186176596), (-3263647040940), (-2896722520185),
    11400302808180, 11400302808180, 11400302808180,
    12159733758601, 19215845270622, 3181333797291,
    8258832580713, (-8042186176596), (-3263647040940),
    (-2896722520185), 11400302808180, 11400302808180,
    11400302808180]

theorem full_residual_row14_slice :
    (completeResidualFlat.drop 938).take 67 = fullResidualRow14List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row14_query (j : Index) :
    IntegerResidualGenerated.H0.rnum 14 j = fullResidualRow14 j := by
  change IntegerResidualGenerated.H0.residualNumerators[938 + j.val]! = fullResidualRow14 j
  refine array_entry_of_cached_list_row
    IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow14List
    938 67 j (fullResidualRow14 j) complete_residual_actual_toList full_residual_row14_slice ?_
  fin_cases j <;> decide +kernel
end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
