/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row40
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row40_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row40.full_residual_row40_query
   digest: Exact full_residual_row40_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Correspondence.ResidualAll

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def fullResidualRow40 : Index → Int :=
  ![(-5611028577264), (-3236390081100), 715684780008,
    (-68053060236656), (-64756160738280), 24292922399361,
    9277108558047, 34339359488940, (-2235280204278),
    19273902264540, (-21557097970353), 13377152890728,
    (-5709268917099), 12807151588440, (-29356214434965),
    15732921501990, (-11956155846030), (-39728804545881),
    (-23950178368479), 35597910318300, 55991822341788,
    22423025712816, 57307878663093, (-15492689452350),
    (-58082687653518), (-55536042683682), 8403472930347,
    21028692612645, (-24262632843237), (-291094902711),
    (-58233839469399), (-50274474274926), (-35378003281302),
    17375715870183, 43924672090269, (-8374280555781),
    32837707100322, (-23898423061667), 16657722138354,
    4784588846664, 7219832803632328176, 10941649106454,
    (-12406576951890), (-2498203805328), (-3969246993624),
    36727747034616, 38753629777962, (-15672153062907),
    26634443240196, 34736089852827, 53571995520747,
    29794569919686, 6446343861342, 16354717007904,
    14883673819608, 55580667847848, 57606550591194,
    (-15672153062907), 26634443240196, 34736089852827,
    53571995520747, 29794569919686, 6446343861342,
    16354717007904, 14883673819608, 55580667847848,
    57606550591194]

def fullResidualRow40List : List Int :=
  [(-5611028577264), (-3236390081100), 715684780008,
    (-68053060236656), (-64756160738280), 24292922399361,
    9277108558047, 34339359488940, (-2235280204278),
    19273902264540, (-21557097970353), 13377152890728,
    (-5709268917099), 12807151588440, (-29356214434965),
    15732921501990, (-11956155846030), (-39728804545881),
    (-23950178368479), 35597910318300, 55991822341788,
    22423025712816, 57307878663093, (-15492689452350),
    (-58082687653518), (-55536042683682), 8403472930347,
    21028692612645, (-24262632843237), (-291094902711),
    (-58233839469399), (-50274474274926), (-35378003281302),
    17375715870183, 43924672090269, (-8374280555781),
    32837707100322, (-23898423061667), 16657722138354,
    4784588846664, 7219832803632328176, 10941649106454,
    (-12406576951890), (-2498203805328), (-3969246993624),
    36727747034616, 38753629777962, (-15672153062907),
    26634443240196, 34736089852827, 53571995520747,
    29794569919686, 6446343861342, 16354717007904,
    14883673819608, 55580667847848, 57606550591194,
    (-15672153062907), 26634443240196, 34736089852827,
    53571995520747, 29794569919686, 6446343861342,
    16354717007904, 14883673819608, 55580667847848,
    57606550591194]

theorem full_residual_row40_slice :
    (completeResidualFlat.drop 2680).take 67 = fullResidualRow40List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row40_query (j : Index) :
    IntegerResidualGenerated.K0.rnum 40 j = fullResidualRow40 j := by
  change IntegerResidualGenerated.K0.residualNumerators[2680 + j.val]! = fullResidualRow40 j
  refine H0Queries.array_entry_of_cached_list_row
    IntegerResidualGenerated.K0.residualNumerators completeResidualFlat fullResidualRow40List
    2680 67 j (fullResidualRow40 j) complete_residual_actual_toList full_residual_row40_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
