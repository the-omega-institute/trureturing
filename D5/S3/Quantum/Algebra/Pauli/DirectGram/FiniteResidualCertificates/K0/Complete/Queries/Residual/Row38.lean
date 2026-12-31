/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row38
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row38_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row38.full_residual_row38_query
   digest: Exact full_residual_row38_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Correspondence.ResidualAll

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def fullResidualRow38 : Index → Int :=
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
    11529377364717, (-62533673734070), 7219853000117021781,
    (-8955476666004), 16657722138354, 11702930850666,
    3069049792248, 1362750300747, (-28707438189474),
    (-6509964529827), (-14395602754071), (-46796413971582),
    27619799494947, (-18508328166438), 7104870637920,
    48072508235136, 39438627176718, 37732327685217,
    7662139194996, 29859612854643, 21973974630399,
    (-46796413971582), 27619799494947, (-18508328166438),
    7104870637920, 48072508235136, 39438627176718,
    37732327685217, 7662139194996, 29859612854643,
    21973974630399]

def fullResidualRow38List : List Int :=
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
    11529377364717, (-62533673734070), 7219853000117021781,
    (-8955476666004), 16657722138354, 11702930850666,
    3069049792248, 1362750300747, (-28707438189474),
    (-6509964529827), (-14395602754071), (-46796413971582),
    27619799494947, (-18508328166438), 7104870637920,
    48072508235136, 39438627176718, 37732327685217,
    7662139194996, 29859612854643, 21973974630399,
    (-46796413971582), 27619799494947, (-18508328166438),
    7104870637920, 48072508235136, 39438627176718,
    37732327685217, 7662139194996, 29859612854643,
    21973974630399]

theorem full_residual_row38_slice :
    (completeResidualFlat.drop 2546).take 67 = fullResidualRow38List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row38_query (j : Index) :
    IntegerResidualGenerated.K0.rnum 38 j = fullResidualRow38 j := by
  change IntegerResidualGenerated.K0.residualNumerators[2546 + j.val]! = fullResidualRow38 j
  refine H0Queries.array_entry_of_cached_list_row
    IntegerResidualGenerated.K0.residualNumerators completeResidualFlat fullResidualRow38List
    2546 67 j (fullResidualRow38 j) complete_residual_actual_toList full_residual_row38_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
