/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Correspondence/Factor064Leaves00
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite completeFactor064_segment00 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Correspondence/Factor064Leaves00.completeFactor064_segment00
   digest: Exact completeFactor064_segment00 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.QuerySupport

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def completeFactor064Leaf00 : List Int :=
  [2872310, (-3918744), (-3733585), (-3565138),
    (-3261693), (-3816642), (-1687177), (-1101503),
    (-2586829), (-1935670), (-390047), (-231291),
    (-2411563), (-1208489), (-230094), (-136056),
    (-2527517), (-4387229), (-1833301), (-1182070),
    (-4803482), (-2015153), (-1300405), 4629767,
    3040498, 633650, 376433, 4562292,
    1030800, 615392, 4553746, 1718920,
    333537, 197402, 2733858, 589204,
    350714, 1071646, (-2778717), (-629820),
    (-376084), (-4584460), (-1174256), (-707623),
    3540152, (-613462), (-421513), 1246268,
    (-1902275), (-374063), (-221533), (-3166746),
    (-706420), (-421386), 1907338, (-262723),
    (-177894), (-4564993), (-6589352), (-1250726),
    (-739454), (-10992552), (-2369164), (-1410206)]

theorem completeFactor064_segment00 :
    (IntegerResidualData.h0FactorRows064.toList.drop 0).take (64-0) = completeFactor064Leaf00 := by
  rw [List.take_eq_takeTR]
  decide +kernel

def completeFactor064Leaf01 : List Int :=
  [6021161, 0, 0, 2872310,
    (-3918744), (-3733585), (-3565138), (-3261693),
    (-3816642), (-1687177), (-1101503), (-2586829),
    (-1935670), (-390047), (-231291), (-2411563),
    (-1208489), (-230094), (-136056), 2902607,
    (-1512156), (-631888), (-407427), (-1655627),
    (-694568), (-448214), (-1888373), (-5219520),
    (-1087765), (-646210), (-7831933), (-1769539),
    (-1056423), 4553746, 1718920, 333537,
    197402, 2733858, 589204, 350714,
    1071646, (-2778717), (-629820), (-376084),
    (-4584460), (-1174256), (-707623), 1470539,
    3278189, (-421513), 1246268, (-1902275),
    (-374063), (-221533), (-3166746), (-706420),
    (-421386), 914347, 1694382, (-177894),
    (-4564993), (-6589352), (-1250726), (-739454)]

theorem completeFactor064_segment01 :
    (IntegerResidualData.h0FactorRows064.toList.drop 64).take (128-64) = completeFactor064Leaf01 := by
  rw [List.take_eq_takeTR]
  decide +kernel

def completeFactor064Leaf02 : List Int :=
  [(-10992552), (-2369164), (-1410206), 3592890,
    4831721, 0, 2872310, (-3918744),
    (-3733585), (-3565138), (-3261693), (-3816642),
    (-1687177), (-1101503), (-2586829), (-1935670),
    (-390047), (-231291), (-2411563), (-1208489),
    (-230094), (-136056), 2902607, (-1512156),
    (-631888), (-407427), (-1655627), (-694568),
    (-448214), 3699287, (-708474), (-147648),
    (-87714), (-1063071), (-240189), (-143394),
    (-1402402), (-5482254), (-1063770), (-629587),
    (-8719256), (-1879185), (-1118553), 1071646,
    (-2778717), (-629820), (-376084), (-4584460),
    (-1174256), (-707623), 1470539, 782045,
    3211324, 1246268, (-1902275), (-374063),
    (-221533), (-3166746), (-706420), (-421386),
    914347, 463919, 1639316, (-4564993)]

theorem completeFactor064_segment02 :
    (IntegerResidualData.h0FactorRows064.toList.drop 128).take (192-128) = completeFactor064Leaf02 := by
  rw [List.take_eq_takeTR]
  decide +kernel

def completeFactor064Leaf03 : List Int :=
  [(-6589352), (-1250726), (-739454), (-10992552),
    (-2369164), (-1410206), 3592890, 1805674,
    4481637]

theorem completeFactor064_segment03 :
    (IntegerResidualData.h0FactorRows064.toList.drop 192).take (201-192) = completeFactor064Leaf03 := by
  rw [List.take_eq_takeTR]
  decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
