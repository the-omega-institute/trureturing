/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row48
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row48_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row48.full_residual_row48_query
   digest: Exact full_residual_row48_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Correspondence.ResidualAll

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def fullResidualRow48 : Index → Int :=
  ![(-5611028577264), (-53237364063356), 17619252667632,
    (-24282865869768), (-65960158962852), 32000716179234,
    (-17554506357564), 9945681197166, 5361184451997,
    35882809780653, (-48392106179274), (-10813794175206),
    (-1528370570529), 31631605284609, (-32016643027281),
    (-2704790613888), (-15542729699013), 8602753104693,
    (-19452447503577), (-29071055060784), 49400133493923,
    30545681864877, 53815862177091, (-5064846418665),
    11987693137332, (-16723857034368), (-39476776709997),
    5785217669322, (-24791762786634), (-12434897484171),
    (-36950937774300), 16612087699746, 2159668620549,
    (-6335311225122), 19516669992801, (-18067937653323),
    11529377364717, (-89518980292929), 27619799494947,
    1489027968054, 26634443240196, 2559940055442,
    (-4079724184008), (-11126691917253), 7010598000384,
    13302709587387, 17198643493647, (-47617131771506),
    7219780024499799669, (-23971954726434), 5522695119546,
    12576227372973, 5778724456197, 555789052764,
    (-31626255237687), (-20578053208977), (-21077805896037),
    (-38238932551050), 7498819187376, (-6466093351542),
    23028556494438, 42799741958457, 36002239041681,
    30779303638248, (-1402740652203), 9645461376507,
    9145708689447]

def fullResidualRow48List : List Int :=
  [(-5611028577264), (-53237364063356), 17619252667632,
    (-24282865869768), (-65960158962852), 32000716179234,
    (-17554506357564), 9945681197166, 5361184451997,
    35882809780653, (-48392106179274), (-10813794175206),
    (-1528370570529), 31631605284609, (-32016643027281),
    (-2704790613888), (-15542729699013), 8602753104693,
    (-19452447503577), (-29071055060784), 49400133493923,
    30545681864877, 53815862177091, (-5064846418665),
    11987693137332, (-16723857034368), (-39476776709997),
    5785217669322, (-24791762786634), (-12434897484171),
    (-36950937774300), 16612087699746, 2159668620549,
    (-6335311225122), 19516669992801, (-18067937653323),
    11529377364717, (-89518980292929), 27619799494947,
    1489027968054, 26634443240196, 2559940055442,
    (-4079724184008), (-11126691917253), 7010598000384,
    13302709587387, 17198643493647, (-47617131771506),
    7219780024499799669, (-23971954726434), 5522695119546,
    12576227372973, 5778724456197, 555789052764,
    (-31626255237687), (-20578053208977), (-21077805896037),
    (-38238932551050), 7498819187376, (-6466093351542),
    23028556494438, 42799741958457, 36002239041681,
    30779303638248, (-1402740652203), 9645461376507,
    9145708689447]

theorem full_residual_row48_slice :
    (completeResidualFlat.drop 3216).take 67 = fullResidualRow48List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row48_query (j : Index) :
    IntegerResidualGenerated.K0.rnum 48 j = fullResidualRow48 j := by
  change IntegerResidualGenerated.K0.residualNumerators[3216 + j.val]! = fullResidualRow48 j
  refine H0Queries.array_entry_of_cached_list_row
    IntegerResidualGenerated.K0.residualNumerators completeResidualFlat fullResidualRow48List
    3216 67 j (fullResidualRow48 j) complete_residual_actual_toList full_residual_row48_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
