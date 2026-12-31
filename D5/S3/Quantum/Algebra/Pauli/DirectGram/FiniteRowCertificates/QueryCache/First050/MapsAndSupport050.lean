/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First050/MapsAndSupport050
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite columns_query129 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First050/MapsAndSupport050.columns_query129
   digest: Exact columns_query129 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries

/-! Actual-query branch overlay. Generated source has not been kernel checked. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem holo_map129 :
    directData.holoMaps[129]!.representative = 2 := by
  decide +kernel

theorem holo_map137 :
    directData.holoMaps[137]!.representative = 2 := by
  decide +kernel

theorem holo_map009 :
    directData.holoMaps[9]!.representative = 2 := by
  decide +kernel

def columns129 : Array Nat :=
  #[40, 105, 169, 232, 482, 713, 928, 1127, 1436, 1696, 2081, 2099, 2116, 2132]

theorem columns_query129 :
    directData.holoPairsByXor[129]! = columns129 := by
  decide +kernel

def columns137 : Array Nat :=
  #[39, 106, 168, 233, 422, 657, 876, 1079, 1395, 1662, 2080, 2100, 2115, 2133]

theorem columns_query137 :
    directData.holoPairsByXor[137]! = columns137 := by
  decide +kernel

def columns009 : Array Nat :=
  #[38, 103, 171, 234, 361, 600, 823, 1030, 1353, 1627, 2079, 2097, 2118, 2134]

theorem columns_query009 :
    directData.holoPairsByXor[9]! = columns009 := by
  decide +kernel

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
