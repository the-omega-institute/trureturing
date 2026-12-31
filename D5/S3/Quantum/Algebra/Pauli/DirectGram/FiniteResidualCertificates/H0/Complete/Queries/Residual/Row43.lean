/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row43
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row43_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row43.full_residual_row43_query
   digest: Exact full_residual_row43_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.RowSliceSupport
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Correspondence.ResidualAll
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.PilotEntryQueries

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def fullResidualRow43 : Index → Int :=
  ![(-12811129236750), (-5052680175686), 3791858840770,
    8893722421870, 23391278771835, 6658945601022,
    2675743879809, (-980657510547), (-5987642861226),
    19712013055020, 12382862301381, 9131872234485,
    (-1196073127095), 7490908313538, (-2896722520185),
    (-3374084479974), (-6146220950870), 4479316478637,
    14246957101377, 2071745310063, (-20321850912792),
    4852896246198, 3074566790802, 11732809522720,
    (-13414135180875), 481714660713, (-9650395458132),
    (-29098168248864), (-8898649710522), (-652786374162),
    3417141905320, 4382394299283, 11880854990433,
    2379703389492, (-18076118349432), (-525063450912),
    15838297938684, 6242954333055, 4207354587657,
    (-1210728291981), 5177755459812, (-7574534096173),
    (-21815949832006), 1917203222239182306, (-23479119518634),
    (-15173269887555), (-34577144259294), 13892677048224,
    2820899001921, (-10372289004363), (-3828669182052),
    3126663416448, (-22694437384476), 5598107266994,
    (-21787198312308), (-13481348681229), (-32885223052968),
    13892677048224, 2820899001921, (-10372289004363),
    (-3828669182052), 3126663416448, (-22694437384476),
    5598107266994, (-21787198312308), (-13481348681229),
    (-32885223052968)]

def fullResidualRow43List : List Int :=
  [(-12811129236750), (-5052680175686), 3791858840770,
    8893722421870, 23391278771835, 6658945601022,
    2675743879809, (-980657510547), (-5987642861226),
    19712013055020, 12382862301381, 9131872234485,
    (-1196073127095), 7490908313538, (-2896722520185),
    (-3374084479974), (-6146220950870), 4479316478637,
    14246957101377, 2071745310063, (-20321850912792),
    4852896246198, 3074566790802, 11732809522720,
    (-13414135180875), 481714660713, (-9650395458132),
    (-29098168248864), (-8898649710522), (-652786374162),
    3417141905320, 4382394299283, 11880854990433,
    2379703389492, (-18076118349432), (-525063450912),
    15838297938684, 6242954333055, 4207354587657,
    (-1210728291981), 5177755459812, (-7574534096173),
    (-21815949832006), 1917203222239182306, (-23479119518634),
    (-15173269887555), (-34577144259294), 13892677048224,
    2820899001921, (-10372289004363), (-3828669182052),
    3126663416448, (-22694437384476), 5598107266994,
    (-21787198312308), (-13481348681229), (-32885223052968),
    13892677048224, 2820899001921, (-10372289004363),
    (-3828669182052), 3126663416448, (-22694437384476),
    5598107266994, (-21787198312308), (-13481348681229),
    (-32885223052968)]

theorem full_residual_row43_slice :
    (completeResidualFlat.drop 2881).take 67 = fullResidualRow43List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row43_query (j : Index) :
    IntegerResidualGenerated.H0.rnum 43 j = fullResidualRow43 j := by
  change IntegerResidualGenerated.H0.residualNumerators[2881 + j.val]! = fullResidualRow43 j
  refine array_entry_of_cached_list_row
    IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow43List
    2881 67 j (fullResidualRow43 j) complete_residual_actual_toList full_residual_row43_slice ?_
  fin_cases j <;> decide +kernel
end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
