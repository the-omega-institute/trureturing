/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row35
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row35_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row35.full_residual_row35_query
   digest: Exact full_residual_row35_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.RowSliceSupport
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Correspondence.ResidualAll
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.PilotEntryQueries

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def fullResidualRow35 : Index → Int :=
  ![(-12811129236750), (-5052680175686), 3791858840770,
    8893722421870, 23391278771835, 6658945601022,
    2675743879809, (-980657510547), 8558440420398,
    (-3614252249244), (-8611860357165), (-12615808110399),
    (-2286273521415), (-6719827462062), (-3263647040940),
    (-9609948536331), 11582718251364, (-11331526015095),
    (-16760153500233), (-3460601099670), 1242599318532,
    8599186349138, (-3572332126506), 6865420267251,
    10753607636772, 6583511410476, 16689342455214,
    (-321894213498), 32115817299665, 14514752999604,
    22162927474413, 10097049741285, 7639642849917,
    19574899681272, (-12448622695267), 1917198435546190797,
    (-12992319809656), 11644365206188, (-11657936886453),
    (-4728246464370), (-9793259525049), (-21349269342687),
    (-1910226745635), (-525063450912), (-2685455646159),
    3296980271442, (-2808477592557), 11644365206188,
    (-11657936886453), (-4728246464370), (-9793259525049),
    (-21349269342687), (-1910226745635), (-525063450912),
    (-2685455646159), 3296980271442, (-2808477592557),
    11644365206188, (-11657936886453), (-4728246464370),
    (-9793259525049), (-21349269342687), (-1910226745635),
    (-525063450912), (-2685455646159), 3296980271442,
    (-2808477592557)]

def fullResidualRow35List : List Int :=
  [(-12811129236750), (-5052680175686), 3791858840770,
    8893722421870, 23391278771835, 6658945601022,
    2675743879809, (-980657510547), 8558440420398,
    (-3614252249244), (-8611860357165), (-12615808110399),
    (-2286273521415), (-6719827462062), (-3263647040940),
    (-9609948536331), 11582718251364, (-11331526015095),
    (-16760153500233), (-3460601099670), 1242599318532,
    8599186349138, (-3572332126506), 6865420267251,
    10753607636772, 6583511410476, 16689342455214,
    (-321894213498), 32115817299665, 14514752999604,
    22162927474413, 10097049741285, 7639642849917,
    19574899681272, (-12448622695267), 1917198435546190797,
    (-12992319809656), 11644365206188, (-11657936886453),
    (-4728246464370), (-9793259525049), (-21349269342687),
    (-1910226745635), (-525063450912), (-2685455646159),
    3296980271442, (-2808477592557), 11644365206188,
    (-11657936886453), (-4728246464370), (-9793259525049),
    (-21349269342687), (-1910226745635), (-525063450912),
    (-2685455646159), 3296980271442, (-2808477592557),
    11644365206188, (-11657936886453), (-4728246464370),
    (-9793259525049), (-21349269342687), (-1910226745635),
    (-525063450912), (-2685455646159), 3296980271442,
    (-2808477592557)]

theorem full_residual_row35_slice :
    (completeResidualFlat.drop 2345).take 67 = fullResidualRow35List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row35_query (j : Index) :
    IntegerResidualGenerated.H0.rnum 35 j = fullResidualRow35 j := by
  change IntegerResidualGenerated.H0.residualNumerators[2345 + j.val]! = fullResidualRow35 j
  refine array_entry_of_cached_list_row
    IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow35List
    2345 67 j (fullResidualRow35 j) complete_residual_actual_toList full_residual_row35_slice ?_
  fin_cases j <;> decide +kernel
end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
