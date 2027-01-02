/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row58
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row58_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row58.full_residual_row58_query
   digest: Exact full_residual_row58_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Correspondence.ResidualAll

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def fullResidualRow58 : Index → Int :=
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
    13302709587387, 17198643493647, (-77915209512096),
    7498819187376, (-18548267950674), 26999742094677,
    11973477180357, 21187214307270, 13821045970149,
    (-42602794023537), (-38679641573067), (-26028187872885),
    (-32708647075610), 7219757192371994457, (-69764563461252),
    (-24738001520826), 1261991148759, 491749666254,
    (-5502048120162), (-33348618724113), (-24509739431133),
    (-20249228647692)]

def fullResidualRow58List : List Int :=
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
    13302709587387, 17198643493647, (-77915209512096),
    7498819187376, (-18548267950674), 26999742094677,
    11973477180357, 21187214307270, 13821045970149,
    (-42602794023537), (-38679641573067), (-26028187872885),
    (-32708647075610), 7219757192371994457, (-69764563461252),
    (-24738001520826), 1261991148759, 491749666254,
    (-5502048120162), (-33348618724113), (-24509739431133),
    (-20249228647692)]

theorem full_residual_row58_slice :
    (completeResidualFlat.drop 3886).take 67 = fullResidualRow58List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row58_query (j : Index) :
    IntegerResidualGenerated.K0.rnum 58 j = fullResidualRow58 j := by
  change IntegerResidualGenerated.K0.residualNumerators[3886 + j.val]! = fullResidualRow58 j
  refine H0Queries.array_entry_of_cached_list_row
    IntegerResidualGenerated.K0.residualNumerators completeResidualFlat fullResidualRow58List
    3886 67 j (fullResidualRow58 j) complete_residual_actual_toList full_residual_row58_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
