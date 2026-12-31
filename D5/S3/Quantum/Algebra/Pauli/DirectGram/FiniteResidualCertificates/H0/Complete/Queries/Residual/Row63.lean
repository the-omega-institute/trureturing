/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row63
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row63_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row63.full_residual_row63_query
   digest: Exact full_residual_row63_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.RowSliceSupport
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Correspondence.ResidualAll
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.PilotEntryQueries

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def fullResidualRow63 : Index → Int :=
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
    (-4083469029354), (-24636989146341), 11925268388436,
    4609720388559, 378296736675, 4515369175746,
    (-18556617237015), (-30008733664767), (-7551230518018),
    (-15437652912825), (-10426423091799), (-26569638951999),
    (-881953163652), (-12386288475483), (-7720267949316),
    4215805609665, 8274412499738, 10954111178252,
    1917230517820928310, 6921288724428, 11151209290728,
    (-7461961541385)]

def fullResidualRow63List : List Int :=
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
    (-4083469029354), (-24636989146341), 11925268388436,
    4609720388559, 378296736675, 4515369175746,
    (-18556617237015), (-30008733664767), (-7551230518018),
    (-15437652912825), (-10426423091799), (-26569638951999),
    (-881953163652), (-12386288475483), (-7720267949316),
    4215805609665, 8274412499738, 10954111178252,
    1917230517820928310, 6921288724428, 11151209290728,
    (-7461961541385)]

theorem full_residual_row63_slice :
    (completeResidualFlat.drop 4221).take 67 = fullResidualRow63List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row63_query (j : Index) :
    IntegerResidualGenerated.H0.rnum 63 j = fullResidualRow63 j := by
  change IntegerResidualGenerated.H0.residualNumerators[4221 + j.val]! = fullResidualRow63 j
  refine array_entry_of_cached_list_row
    IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow63List
    4221 67 j (fullResidualRow63 j) complete_residual_actual_toList full_residual_row63_slice ?_
  fin_cases j <;> decide +kernel
end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
