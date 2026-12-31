/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Queries/Factor/Row33
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Queries/Factor/Row33.PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.full_factor_row33_slice
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.RowSliceSupport
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Correspondence.FactorAll
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.PilotEntryQueries

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def fullFactorRow33 : Index → Int :=
  ![2872310, 2692752, 2565520,
    (-2762073), (-4106252), (-506713),
    (-223997), (-5089133), (-3741779),
    (-549241), (-110675), (-946338),
    (-3635006), (-225305), (-42898),
    (-544819), 3007275, 6465481,
    2701745, 10474429, 2125928,
    891868, 575534, 1284760,
    4261642, 888140, 2303317,
    541713, 122394, 73070,
    (-4530019), 13644757, 2647613,
    4823538, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0]

def fullFactorRow33List : List Int :=
  [2872310, 2692752, 2565520,
    (-2762073), (-4106252), (-506713),
    (-223997), (-5089133), (-3741779),
    (-549241), (-110675), (-946338),
    (-3635006), (-225305), (-42898),
    (-544819), 3007275, 6465481,
    2701745, 10474429, 2125928,
    891868, 575534, 1284760,
    4261642, 888140, 2303317,
    541713, 122394, 73070,
    (-4530019), 13644757, 2647613,
    4823538, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0]

theorem full_factor_row33_slice :
    (completeFactorFlat.drop 2211).take 67 = fullFactorRow33List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_factor_row33_query (j : Index) :
    IntegerResidualGenerated.H0.cnum 33 j = fullFactorRow33 j := by
  change IntegerResidualGenerated.H0.factorNumerators[2211 + j.val]! = fullFactorRow33 j
  refine array_entry_of_cached_list_row
    IntegerResidualGenerated.H0.factorNumerators completeFactorFlat fullFactorRow33List
    2211 67 j (fullFactorRow33 j) complete_factor_actual_toList full_factor_row33_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def fullFactorRow33 : Index → Int :=
  ![5868668, 1526088, 2034922,
    (-1884070), (-611834), (-714675),
    (-417092), (-2798257), (-678519),
    (-972821), (-343614), (-937850),
    (-944341), (-738543), (-240620),
    (-589864), 1421987, 108235,
    61109, 4678803, (-388229),
    (-243479), (-178010), 1914265,
    802455, 289688, 1675457,
    (-488994), (-197372), (-126364),
    (-2186837), 6501307, 2154604,
    4334974, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0]

def fullFactorRow33List : List Int :=
  [5868668, 1526088, 2034922,
    (-1884070), (-611834), (-714675),
    (-417092), (-2798257), (-678519),
    (-972821), (-343614), (-937850),
    (-944341), (-738543), (-240620),
    (-589864), 1421987, 108235,
    61109, 4678803, (-388229),
    (-243479), (-178010), 1914265,
    802455, 289688, 1675457,
    (-488994), (-197372), (-126364),
    (-2186837), 6501307, 2154604,
    4334974, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0]

theorem full_factor_row33_slice :
    (completeFactorFlat.drop 2211).take 67 = fullFactorRow33List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_factor_row33_query (j : Index) :
    IntegerResidualGenerated.K0.cnum 33 j = fullFactorRow33 j := by
  change IntegerResidualGenerated.K0.factorNumerators[2211 + j.val]! = fullFactorRow33 j
  refine H0Queries.array_entry_of_cached_list_row
    IntegerResidualGenerated.K0.factorNumerators completeFactorFlat fullFactorRow33List
    2211 67 j (fullFactorRow33 j) complete_factor_actual_toList full_factor_row33_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
