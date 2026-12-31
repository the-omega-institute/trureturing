/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Queries/Factor/Row35
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Queries/Factor/Row35.PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.full_factor_row35_slice
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.RowSliceSupport
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Correspondence.FactorAll
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.PilotEntryQueries

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def fullFactorRow35 : Index → Int :=
  ![2872310, (-3918744), (-3733585),
    (-3565138), 3385929, 541171,
    239229, 156185, (-2072894),
    (-4181646), (-842623), (-499660),
    3539326, 1998035, 380422,
    224946, 3007275, 1356962,
    567037, 365612, 6611354,
    10732354, (-1808811), 1284760,
    (-1237475), (-257894), (-153207),
    4083347, 2487696, (-292825),
    (-4530019), (-6131981), (-1189843),
    (-704202), 12121103, 5479217,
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

def fullFactorRow35List : List Int :=
  [2872310, (-3918744), (-3733585),
    (-3565138), 3385929, 541171,
    239229, 156185, (-2072894),
    (-4181646), (-842623), (-499660),
    3539326, 1998035, 380422,
    224946, 3007275, 1356962,
    567037, 365612, 6611354,
    10732354, (-1808811), 1284760,
    (-1237475), (-257894), (-153207),
    4083347, 2487696, (-292825),
    (-4530019), (-6131981), (-1189843),
    (-704202), 12121103, 5479217,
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

theorem full_factor_row35_slice :
    (completeFactorFlat.drop 2345).take 67 = fullFactorRow35List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_factor_row35_query (j : Index) :
    IntegerResidualGenerated.H0.cnum 35 j = fullFactorRow35 j := by
  change IntegerResidualGenerated.H0.factorNumerators[2345 + j.val]! = fullFactorRow35 j
  refine array_entry_of_cached_list_row
    IntegerResidualGenerated.H0.factorNumerators completeFactorFlat fullFactorRow35List
    2345 67 j (fullFactorRow35 j) complete_factor_actual_toList full_factor_row35_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def fullFactorRow35 : Index → Int :=
  ![5868668, (-596113), (-794871),
    (-1198484), 1655379, (-538176),
    (-314086), (-223001), (-2313205),
    (-2774799), (-980099), (-613004),
    1761134, 240148, 78241,
    48373, 1421987, (-982024),
    (-554441), (-388840), (-371783),
    4247079, (-1596705), 1914265,
    (-941566), (-339908), (-213327),
    409895, 1529742, (-522812),
    (-2186837), (-3244129), (-1075140),
    (-666243), 5543038, 4780363,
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

def fullFactorRow35List : List Int :=
  [5868668, (-596113), (-794871),
    (-1198484), 1655379, (-538176),
    (-314086), (-223001), (-2313205),
    (-2774799), (-980099), (-613004),
    1761134, 240148, 78241,
    48373, 1421987, (-982024),
    (-554441), (-388840), (-371783),
    4247079, (-1596705), 1914265,
    (-941566), (-339908), (-213327),
    409895, 1529742, (-522812),
    (-2186837), (-3244129), (-1075140),
    (-666243), 5543038, 4780363,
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

theorem full_factor_row35_slice :
    (completeFactorFlat.drop 2345).take 67 = fullFactorRow35List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_factor_row35_query (j : Index) :
    IntegerResidualGenerated.K0.cnum 35 j = fullFactorRow35 j := by
  change IntegerResidualGenerated.K0.factorNumerators[2345 + j.val]! = fullFactorRow35 j
  refine H0Queries.array_entry_of_cached_list_row
    IntegerResidualGenerated.K0.factorNumerators completeFactorFlat fullFactorRow35List
    2345 67 j (fullFactorRow35 j) complete_factor_actual_toList full_factor_row35_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
