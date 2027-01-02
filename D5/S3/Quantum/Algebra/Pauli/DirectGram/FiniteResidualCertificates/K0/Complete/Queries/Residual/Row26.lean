/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row26
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row26_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row26.full_residual_row26_query
   digest: Exact full_residual_row26_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Correspondence.ResidualAll

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def fullResidualRow26 : Index → Int :=
  ![(-5611028577264), (-3236390081100), 715684780008,
    (-68053060236656), (-64756160738280), 24292922399361,
    9277108558047, 34339359488940, (-2235280204278),
    19273902264540, (-21557097970353), 13377152890728,
    (-5709268917099), 12807151588440, (-29356214434965),
    15732921501990, (-915182523189), (-1399437154467),
    (-28574908198749), 50053049281455, (-52730345038833),
    (-78933839703444), (-35581925769687), (-32248899150743),
    (-644767086612), 12776848678572, 7219839735567418212,
    (-404043668721), (-27556324802127), 10703743146558,
    (-27902101975803), 24393454580088, (-26160782162328),
    59268779065716, 23568273783351, (-3584007350055),
    34676060598630, (-20885852663577), (-39476776709997),
    (-51798784948416), 8403472930347, 4620502229643,
    (-26380921461210), (-26674917837543), 19519381766313,
    (-15118735217751), 25664534873901, (-20885852663577),
    (-39476776709997), (-51798784948416), 8403472930347,
    4620502229643, (-26380921461210), (-26674917837543),
    19519381766313, (-15118735217751), 25664534873901,
    (-20885852663577), (-39476776709997), (-51798784948416),
    8403472930347, 4620502229643, (-26380921461210),
    (-26674917837543), 19519381766313, (-15118735217751),
    25664534873901]

def fullResidualRow26List : List Int :=
  [(-5611028577264), (-3236390081100), 715684780008,
    (-68053060236656), (-64756160738280), 24292922399361,
    9277108558047, 34339359488940, (-2235280204278),
    19273902264540, (-21557097970353), 13377152890728,
    (-5709268917099), 12807151588440, (-29356214434965),
    15732921501990, (-915182523189), (-1399437154467),
    (-28574908198749), 50053049281455, (-52730345038833),
    (-78933839703444), (-35581925769687), (-32248899150743),
    (-644767086612), 12776848678572, 7219839735567418212,
    (-404043668721), (-27556324802127), 10703743146558,
    (-27902101975803), 24393454580088, (-26160782162328),
    59268779065716, 23568273783351, (-3584007350055),
    34676060598630, (-20885852663577), (-39476776709997),
    (-51798784948416), 8403472930347, 4620502229643,
    (-26380921461210), (-26674917837543), 19519381766313,
    (-15118735217751), 25664534873901, (-20885852663577),
    (-39476776709997), (-51798784948416), 8403472930347,
    4620502229643, (-26380921461210), (-26674917837543),
    19519381766313, (-15118735217751), 25664534873901,
    (-20885852663577), (-39476776709997), (-51798784948416),
    8403472930347, 4620502229643, (-26380921461210),
    (-26674917837543), 19519381766313, (-15118735217751),
    25664534873901]

theorem full_residual_row26_slice :
    (completeResidualFlat.drop 1742).take 67 = fullResidualRow26List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row26_query (j : Index) :
    IntegerResidualGenerated.K0.rnum 26 j = fullResidualRow26 j := by
  change IntegerResidualGenerated.K0.residualNumerators[1742 + j.val]! = fullResidualRow26 j
  refine H0Queries.array_entry_of_cached_list_row
    IntegerResidualGenerated.K0.residualNumerators completeResidualFlat fullResidualRow26List
    1742 67 j (fullResidualRow26 j) complete_residual_actual_toList full_residual_row26_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
