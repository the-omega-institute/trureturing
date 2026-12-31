/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Queries/Factor/Row25
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Queries/Factor/Row25.PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.full_factor_row25_slice
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.RowSliceSupport
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Correspondence.FactorAll
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.PilotEntryQueries

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def fullFactorRow25 : Index → Int :=
  ![2872310, 2692752, (-2640776),
    2690212, (-4106252), (-506713),
    (-4749271), 1842248, (-3741779),
    (-549241), (-883439), 356846,
    (-3635006), (-225305), (-498064),
    224946, 3007275, 6465481,
    10655840, (-1861766), 2125928,
    891868, 575534, (-4302900),
    14340117, 6248437, 0,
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
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0]

def fullFactorRow25List : List Int :=
  [2872310, 2692752, (-2640776),
    2690212, (-4106252), (-506713),
    (-4749271), 1842248, (-3741779),
    (-549241), (-883439), 356846,
    (-3635006), (-225305), (-498064),
    224946, 3007275, 6465481,
    10655840, (-1861766), 2125928,
    891868, 575534, (-4302900),
    14340117, 6248437, 0,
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
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0]

theorem full_factor_row25_slice :
    (completeFactorFlat.drop 1675).take 67 = fullFactorRow25List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_factor_row25_query (j : Index) :
    IntegerResidualGenerated.H0.cnum 25 j = fullFactorRow25 j := by
  change IntegerResidualGenerated.H0.factorNumerators[1675 + j.val]! = fullFactorRow25 j
  refine array_entry_of_cached_list_row
    IntegerResidualGenerated.H0.factorNumerators completeFactorFlat fullFactorRow25List
    1675 67 j (fullFactorRow25 j) complete_factor_actual_toList full_factor_row25_slice ?_
  fin_cases j <;> decide +kernel
end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def fullFactorRow25 : Index → Int :=
  ![5868668, 1526088, (-2527273),
    1141718, (-611834), (-714675),
    (-2779311), 528812, (-678519),
    (-972821), (-993650), 101457,
    (-944341), (-738543), (-635214),
    48373, 1421987, 108235,
    4419833, (-1536234), (-388229),
    (-243479), (-178010), (-2775108),
    6449980, 5354770, 0,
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
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0]

def fullFactorRow25List : List Int :=
  [5868668, 1526088, (-2527273),
    1141718, (-611834), (-714675),
    (-2779311), 528812, (-678519),
    (-972821), (-993650), 101457,
    (-944341), (-738543), (-635214),
    48373, 1421987, 108235,
    4419833, (-1536234), (-388229),
    (-243479), (-178010), (-2775108),
    6449980, 5354770, 0,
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
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0]

theorem full_factor_row25_slice :
    (completeFactorFlat.drop 1675).take 67 = fullFactorRow25List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_factor_row25_query (j : Index) :
    IntegerResidualGenerated.K0.cnum 25 j = fullFactorRow25 j := by
  change IntegerResidualGenerated.K0.factorNumerators[1675 + j.val]! = fullFactorRow25 j
  refine H0Queries.array_entry_of_cached_list_row
    IntegerResidualGenerated.K0.factorNumerators completeFactorFlat fullFactorRow25List
    1675 67 j (fullFactorRow25 j) complete_factor_actual_toList full_factor_row25_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
