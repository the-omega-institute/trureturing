/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row60
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row60_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row60.full_residual_row60_query
   digest: Exact full_residual_row60_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Correspondence.ResidualAll

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def fullResidualRow60 : Index → Int :=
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
    32837707100322, (-50883729620526), 7104870637920,
    23172475449420, 53571995520747, (-10796228467497),
    (-32150237706873), (-27582532802055), 19153902417507,
    43945534373103, 57752989246953, (-43190621082873),
    23028556494438, 26600726900286, 37838110276626,
    (-2951649092304), (-8452256965317), (-4203752664375),
    (-32028447356136), (-9605774537073), 12957200130699,
    109668589558, (-24738001520826), (-15353848872021),
    7219747268209204344, (-32849992321641), (-48334578804072),
    (-42713703952425), (-41961129254451), (-14622729592878),
    (-450697841847)]

def fullResidualRow60List : List Int :=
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
    32837707100322, (-50883729620526), 7104870637920,
    23172475449420, 53571995520747, (-10796228467497),
    (-32150237706873), (-27582532802055), 19153902417507,
    43945534373103, 57752989246953, (-43190621082873),
    23028556494438, 26600726900286, 37838110276626,
    (-2951649092304), (-8452256965317), (-4203752664375),
    (-32028447356136), (-9605774537073), 12957200130699,
    109668589558, (-24738001520826), (-15353848872021),
    7219747268209204344, (-32849992321641), (-48334578804072),
    (-42713703952425), (-41961129254451), (-14622729592878),
    (-450697841847)]

theorem full_residual_row60_slice :
    (completeResidualFlat.drop 4020).take 67 = fullResidualRow60List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row60_query (j : Index) :
    IntegerResidualGenerated.K0.rnum 60 j = fullResidualRow60 j := by
  change IntegerResidualGenerated.K0.residualNumerators[4020 + j.val]! = fullResidualRow60 j
  refine H0Queries.array_entry_of_cached_list_row
    IntegerResidualGenerated.K0.residualNumerators completeResidualFlat fullResidualRow60List
    4020 67 j (fullResidualRow60 j) complete_residual_actual_toList full_residual_row60_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
