/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row22
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row22_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row22.full_residual_row22_query
   digest: Exact full_residual_row22_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.RowSliceSupport
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Correspondence.ResidualAll
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.PilotEntryQueries

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def fullResidualRow22 : Index → Int :=
  ![(-12811129236750), (-5052680175686), 3791858840770,
    8893722421870, 23391278771835, 6658945601022,
    2675743879809, (-980657510547), (-5987642861226),
    19712013055020, 12382862301381, 9131872234485,
    (-1196073127095), 7490908313538, (-2896722520185),
    (-3374084479974), 4780089708834, (-16643093951406),
    (-18947289642060), (-18790012058025), (-23201836918876),
    (-32470654433833), 1917203923321243986, (-7336643000856),
    307557771378, (-1284593302278), (-1324323458601),
    (-14193042837402), (-3572332126506), 9238358156126,
    (-7336643000856), 307557771378, (-1284593302278),
    (-1324323458601), (-14193042837402), (-3572332126506),
    9238358156126, 18946186259572, (-7854495765402),
    (-6725229866784), (-3975662632227), 5889822075852,
    6198115665456, 3074566790802, 16510643074575,
    8037848324649, 8037848324649, 18946186259572,
    (-7854495765402), (-6725229866784), (-3975662632227),
    5889822075852, 6198115665456, 3074566790802,
    16510643074575, 8037848324649, 8037848324649,
    18946186259572, (-7854495765402), (-6725229866784),
    (-3975662632227), 5889822075852, 6198115665456,
    3074566790802, 16510643074575, 8037848324649,
    8037848324649]

def fullResidualRow22List : List Int :=
  [(-12811129236750), (-5052680175686), 3791858840770,
    8893722421870, 23391278771835, 6658945601022,
    2675743879809, (-980657510547), (-5987642861226),
    19712013055020, 12382862301381, 9131872234485,
    (-1196073127095), 7490908313538, (-2896722520185),
    (-3374084479974), 4780089708834, (-16643093951406),
    (-18947289642060), (-18790012058025), (-23201836918876),
    (-32470654433833), 1917203923321243986, (-7336643000856),
    307557771378, (-1284593302278), (-1324323458601),
    (-14193042837402), (-3572332126506), 9238358156126,
    (-7336643000856), 307557771378, (-1284593302278),
    (-1324323458601), (-14193042837402), (-3572332126506),
    9238358156126, 18946186259572, (-7854495765402),
    (-6725229866784), (-3975662632227), 5889822075852,
    6198115665456, 3074566790802, 16510643074575,
    8037848324649, 8037848324649, 18946186259572,
    (-7854495765402), (-6725229866784), (-3975662632227),
    5889822075852, 6198115665456, 3074566790802,
    16510643074575, 8037848324649, 8037848324649,
    18946186259572, (-7854495765402), (-6725229866784),
    (-3975662632227), 5889822075852, 6198115665456,
    3074566790802, 16510643074575, 8037848324649,
    8037848324649]

theorem full_residual_row22_slice :
    (completeResidualFlat.drop 1474).take 67 = fullResidualRow22List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row22_query (j : Index) :
    IntegerResidualGenerated.H0.rnum 22 j = fullResidualRow22 j := by
  change IntegerResidualGenerated.H0.residualNumerators[1474 + j.val]! = fullResidualRow22 j
  refine array_entry_of_cached_list_row
    IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow22List
    1474 67 j (fullResidualRow22 j) complete_residual_actual_toList full_residual_row22_slice ?_
  fin_cases j <;> decide +kernel
end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
