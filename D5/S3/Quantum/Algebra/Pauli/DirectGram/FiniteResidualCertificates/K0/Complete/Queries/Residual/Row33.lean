/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row33
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row33_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row33.full_residual_row33_query
   digest: Exact full_residual_row33_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Correspondence.ResidualAll

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def fullResidualRow33 : Index → Int :=
  ![(-5611028577264), (-3236390081100), 715684780008,
    (-68053060236656), (-64756160738280), 24292922399361,
    9277108558047, 34339359488940, (-2235280204278),
    19273902264540, (-21557097970353), 13377152890728,
    (-5709268917099), 12807151588440, (-29356214434965),
    15732921501990, (-915182523189), (-1399437154467),
    (-28574908198749), 50053049281455, (-52730345038833),
    (-78933839703444), (-35581925769687), (-29965917406491),
    2110051182195, 967688159724, 59268779065716,
    15900232297554, (-328344572754), 36573857349183,
    (-29138931392582), 24270387965241, 36946121762022,
    7219878904648106235, 22214335537053, (-360436239801),
    36614136686688, (-28831429443267), (-6335311225122),
    (-19025982732240), 17375715870183, 26321630935086,
    (-9184945547313), (-9159943473414), 26397146899530,
    4981307524182, (-5876162317476), (-28831429443267),
    (-6335311225122), (-19025982732240), 17375715870183,
    26321630935086, (-9184945547313), (-9159943473414),
    26397146899530, 4981307524182, (-5876162317476),
    (-28831429443267), (-6335311225122), (-19025982732240),
    17375715870183, 26321630935086, (-9184945547313),
    (-9159943473414), 26397146899530, 4981307524182,
    (-5876162317476)]

def fullResidualRow33List : List Int :=
  [(-5611028577264), (-3236390081100), 715684780008,
    (-68053060236656), (-64756160738280), 24292922399361,
    9277108558047, 34339359488940, (-2235280204278),
    19273902264540, (-21557097970353), 13377152890728,
    (-5709268917099), 12807151588440, (-29356214434965),
    15732921501990, (-915182523189), (-1399437154467),
    (-28574908198749), 50053049281455, (-52730345038833),
    (-78933839703444), (-35581925769687), (-29965917406491),
    2110051182195, 967688159724, 59268779065716,
    15900232297554, (-328344572754), 36573857349183,
    (-29138931392582), 24270387965241, 36946121762022,
    7219878904648106235, 22214335537053, (-360436239801),
    36614136686688, (-28831429443267), (-6335311225122),
    (-19025982732240), 17375715870183, 26321630935086,
    (-9184945547313), (-9159943473414), 26397146899530,
    4981307524182, (-5876162317476), (-28831429443267),
    (-6335311225122), (-19025982732240), 17375715870183,
    26321630935086, (-9184945547313), (-9159943473414),
    26397146899530, 4981307524182, (-5876162317476),
    (-28831429443267), (-6335311225122), (-19025982732240),
    17375715870183, 26321630935086, (-9184945547313),
    (-9159943473414), 26397146899530, 4981307524182,
    (-5876162317476)]

theorem full_residual_row33_slice :
    (completeResidualFlat.drop 2211).take 67 = fullResidualRow33List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row33_query (j : Index) :
    IntegerResidualGenerated.K0.rnum 33 j = fullResidualRow33 j := by
  change IntegerResidualGenerated.K0.residualNumerators[2211 + j.val]! = fullResidualRow33 j
  refine H0Queries.array_entry_of_cached_list_row
    IntegerResidualGenerated.K0.residualNumerators completeResidualFlat fullResidualRow33List
    2211 67 j (fullResidualRow33 j) complete_residual_actual_toList full_residual_row33_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
