/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row50
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row50_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row50.full_residual_row50_query
   digest: Exact full_residual_row50_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Correspondence.ResidualAll

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def fullResidualRow50 : Index → Int :=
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
    43945534373103, 57752989246953, (-12892543342283),
    5522695119546, 1024032903927, 7219799862306170634,
    11948013264924, (-9563834651778), (-3172097417148),
    (-6754996405674), 22792725991629, 32204494272159,
    (-9669077868186), 26999742094677, 50211016278984,
    37838110276626, 20670531252525, (-841316664177),
    5550420570453, 1967521581927, 31515243979230,
    40927012259760]

def fullResidualRow50List : List Int :=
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
    43945534373103, 57752989246953, (-12892543342283),
    5522695119546, 1024032903927, 7219799862306170634,
    11948013264924, (-9563834651778), (-3172097417148),
    (-6754996405674), 22792725991629, 32204494272159,
    (-9669077868186), 26999742094677, 50211016278984,
    37838110276626, 20670531252525, (-841316664177),
    5550420570453, 1967521581927, 31515243979230,
    40927012259760]

theorem full_residual_row50_slice :
    (completeResidualFlat.drop 3350).take 67 = fullResidualRow50List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row50_query (j : Index) :
    IntegerResidualGenerated.K0.rnum 50 j = fullResidualRow50 j := by
  change IntegerResidualGenerated.K0.residualNumerators[3350 + j.val]! = fullResidualRow50 j
  refine H0Queries.array_entry_of_cached_list_row
    IntegerResidualGenerated.K0.residualNumerators completeResidualFlat fullResidualRow50List
    3350 67 j (fullResidualRow50 j) complete_residual_actual_toList full_residual_row50_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
