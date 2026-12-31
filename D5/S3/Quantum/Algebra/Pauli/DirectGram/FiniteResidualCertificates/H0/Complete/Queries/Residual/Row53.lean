/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row53
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row53_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row53.full_residual_row53_query
   digest: Exact full_residual_row53_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.RowSliceSupport
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Correspondence.ResidualAll
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.PilotEntryQueries

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def fullResidualRow53 : Index → Int :=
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
    15838297938684, 449938490976, (-5050160117574),
    (-6730644310104), 1041450810972, (-11190836441070),
    (-13021916772150), 5598107266994, (-4873846644810),
    (-4083469029354), (-24636989146341), 5376070811694,
    5486049049416, (-5925393959121), 2206927892247,
    3158804504669, (-15499788653536), 1917202563228179370,
    (-10654950526428), (-6881329549731), (-27000085995948),
    9022442023140, (-4418810490666), (-8086621144173),
    (-5524986324), (-16518191617785), (-25371338866731),
    (-7551230518018), (-9387691258803), (-5614070282106),
    (-25732826728323)]

def fullResidualRow53List : List Int :=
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
    15838297938684, 449938490976, (-5050160117574),
    (-6730644310104), 1041450810972, (-11190836441070),
    (-13021916772150), 5598107266994, (-4873846644810),
    (-4083469029354), (-24636989146341), 5376070811694,
    5486049049416, (-5925393959121), 2206927892247,
    3158804504669, (-15499788653536), 1917202563228179370,
    (-10654950526428), (-6881329549731), (-27000085995948),
    9022442023140, (-4418810490666), (-8086621144173),
    (-5524986324), (-16518191617785), (-25371338866731),
    (-7551230518018), (-9387691258803), (-5614070282106),
    (-25732826728323)]

theorem full_residual_row53_slice :
    (completeResidualFlat.drop 3551).take 67 = fullResidualRow53List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row53_query (j : Index) :
    IntegerResidualGenerated.H0.rnum 53 j = fullResidualRow53 j := by
  change IntegerResidualGenerated.H0.residualNumerators[3551 + j.val]! = fullResidualRow53 j
  refine array_entry_of_cached_list_row
    IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow53List
    3551 67 j (fullResidualRow53 j) complete_residual_actual_toList full_residual_row53_slice ?_
  fin_cases j <;> decide +kernel
end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
