/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/FactorRow66
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite factor_row66_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/FactorRow66.factor_row66_query
   digest: Exact factor_row66_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.ArraySizes

/-! H0 source-only pilot using unchanged actual Gram, factor and residual arrays. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def factorRow66 : Index → Int :=
  ![2872310, (-3918744), (-3733585),
    (-3565138), (-3261693), (-3816642),
    (-1687177), (-1101503), (-2586829),
    (-1935670), (-390047), (-231291),
    (-2411563), (-1208489), (-230094),
    (-136056), 2902607, (-1512156),
    (-631888), (-407427), (-1655627),
    (-694568), (-448214), 3699287,
    (-708474), (-147648), (-87714),
    (-1063071), (-240189), (-143394),
    (-1402402), (-5482254), (-1063770),
    (-629587), (-8719256), (-1879185),
    (-1118553), 1071646, (-2778717),
    (-629820), (-376084), (-4584460),
    (-1174256), (-707623), 1470539,
    782045, 3211324, 1246268,
    (-1902275), (-374063), (-221533),
    (-3166746), (-706420), (-421386),
    914347, 463919, 1639316,
    (-4564993), (-6589352), (-1250726),
    (-739454), (-10992552), (-2369164),
    (-1410206), 3592890, 1805674,
    4481637]

theorem factor_row66_query (k : Index) :
    IntegerResidualGenerated.H0.cnum 66 k = factorRow66 k := by
  fin_cases k
  all_goals
    unfold IntegerResidualBlock.cnum
    apply Quartic.Generated.FiniteRowCertificates.row_array_entry_of_query
    simp only [IntegerResidualGenerated.H0, IntegerResidualData.h0Factor,
      Array.getElem?_append, Array.size_append, h0Factor_rows000_size, h0Factor_rows032_size]
    rw [← Array.getElem?_toList]
    decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
