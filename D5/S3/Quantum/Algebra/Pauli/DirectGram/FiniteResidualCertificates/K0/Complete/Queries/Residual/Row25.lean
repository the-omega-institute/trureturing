/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row25
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row25_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row25.full_residual_row25_query
   digest: Exact full_residual_row25_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Correspondence.ResidualAll

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def fullResidualRow25 : Index → Int :=
  ![(-5611028577264), (-3236390081100), (-55165346684822),
    (-26563722116382), (-45253842779079), 8398635458499,
    77646936796704, 12714500241531, 35072817355719,
    (-11672080789446), 44174018753172, 14359568838219,
    31687292521467, (-25369383586635), 18577634800131,
    (-4622781069522), 21478741159788, (-6589111063689),
    (-17544328000221), (-3976657862958), (-23433993478071),
    (-55415624089815), (-9794073436686), (-14991591265211),
    (-13765000647684), 7219771252396187166, 12776848678572,
    20817410538375, (-12113006542164), 28416698125893,
    (-13542320027907), 23586356156418, (-35624567271612),
    967688159724, 48007003234707, 15076586154168,
    55606290822225, 22945085988957, (-16723857034368),
    (-37784678288049), (-55536042683682), 8605340420625,
    (-28174219217361), (-26198578874322), 31844971012140,
    (-14157155311200), 51692661252342, 22945085988957,
    (-16723857034368), (-37784678288049), (-55536042683682),
    8605340420625, (-28174219217361), (-26198578874322),
    31844971012140, (-14157155311200), 51692661252342,
    22945085988957, (-16723857034368), (-37784678288049),
    (-55536042683682), 8605340420625, (-28174219217361),
    (-26198578874322), 31844971012140, (-14157155311200),
    51692661252342]

def fullResidualRow25List : List Int :=
  [(-5611028577264), (-3236390081100), (-55165346684822),
    (-26563722116382), (-45253842779079), 8398635458499,
    77646936796704, 12714500241531, 35072817355719,
    (-11672080789446), 44174018753172, 14359568838219,
    31687292521467, (-25369383586635), 18577634800131,
    (-4622781069522), 21478741159788, (-6589111063689),
    (-17544328000221), (-3976657862958), (-23433993478071),
    (-55415624089815), (-9794073436686), (-14991591265211),
    (-13765000647684), 7219771252396187166, 12776848678572,
    20817410538375, (-12113006542164), 28416698125893,
    (-13542320027907), 23586356156418, (-35624567271612),
    967688159724, 48007003234707, 15076586154168,
    55606290822225, 22945085988957, (-16723857034368),
    (-37784678288049), (-55536042683682), 8605340420625,
    (-28174219217361), (-26198578874322), 31844971012140,
    (-14157155311200), 51692661252342, 22945085988957,
    (-16723857034368), (-37784678288049), (-55536042683682),
    8605340420625, (-28174219217361), (-26198578874322),
    31844971012140, (-14157155311200), 51692661252342,
    22945085988957, (-16723857034368), (-37784678288049),
    (-55536042683682), 8605340420625, (-28174219217361),
    (-26198578874322), 31844971012140, (-14157155311200),
    51692661252342]

theorem full_residual_row25_slice :
    (completeResidualFlat.drop 1675).take 67 = fullResidualRow25List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row25_query (j : Index) :
    IntegerResidualGenerated.K0.rnum 25 j = fullResidualRow25 j := by
  change IntegerResidualGenerated.K0.residualNumerators[1675 + j.val]! = fullResidualRow25 j
  refine H0Queries.array_entry_of_cached_list_row
    IntegerResidualGenerated.K0.residualNumerators completeResidualFlat fullResidualRow25List
    1675 67 j (fullResidualRow25 j) complete_residual_actual_toList full_residual_row25_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
