/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Queries/Gram/Row66
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Queries/Gram/Row66.PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.full_gram_row66_slice
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.RowSliceSupport
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Correspondence.GramAll
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.PilotEntryQueries

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def fullGramRow66 : Index → Int :=
  ![105520791548988660, (-181527332438635040), (-181527332438635040),
    (-181527332438635040), (-181527332438635040), (-150929568841545780),
    (-150929568841545780), (-150929568841545780), (-181527332438635040),
    (-150929568841545780), (-150929568841545780), (-150929568841545780),
    (-181527332438635040), (-150929568841545780), (-150929568841545780),
    (-150929568841545780), 34569671460686817, 1887770547152490,
    1887770547152490, 1887770547152490, 1887770547152490,
    1887770547152490, 1887770547152490, 34569671460686817,
    1887770547152490, 1887770547152490, 1887770547152490,
    1887770547152490, 1887770547152490, 1887770547152490,
    (-135399175439062260), (-87300526805747190), (-87300526805747190),
    (-87300526805747190), (-87300526805747190), (-87300526805747190),
    (-87300526805747190), 34569671460686817, 1887770547152490,
    1887770547152490, 1887770547152490, 1887770547152490,
    1887770547152490, 1887770547152490, 314885014005015168,
    314885014005015168, 663228514322475860, 34569671460686817,
    1887770547152490, 1887770547152490, 1887770547152490,
    1887770547152490, 1887770547152490, 1887770547152490,
    314885014005015168, 314885014005015168, 663228514322475860,
    (-135399175439062260), (-87300526805747190), (-87300526805747190),
    (-87300526805747190), (-87300526805747190), (-87300526805747190),
    (-87300526805747190), 663228514322475860, 663228514322475860,
    1033860157683250755]

def fullGramRow66List : List Int :=
  [105520791548988660, (-181527332438635040), (-181527332438635040),
    (-181527332438635040), (-181527332438635040), (-150929568841545780),
    (-150929568841545780), (-150929568841545780), (-181527332438635040),
    (-150929568841545780), (-150929568841545780), (-150929568841545780),
    (-181527332438635040), (-150929568841545780), (-150929568841545780),
    (-150929568841545780), 34569671460686817, 1887770547152490,
    1887770547152490, 1887770547152490, 1887770547152490,
    1887770547152490, 1887770547152490, 34569671460686817,
    1887770547152490, 1887770547152490, 1887770547152490,
    1887770547152490, 1887770547152490, 1887770547152490,
    (-135399175439062260), (-87300526805747190), (-87300526805747190),
    (-87300526805747190), (-87300526805747190), (-87300526805747190),
    (-87300526805747190), 34569671460686817, 1887770547152490,
    1887770547152490, 1887770547152490, 1887770547152490,
    1887770547152490, 1887770547152490, 314885014005015168,
    314885014005015168, 663228514322475860, 34569671460686817,
    1887770547152490, 1887770547152490, 1887770547152490,
    1887770547152490, 1887770547152490, 1887770547152490,
    314885014005015168, 314885014005015168, 663228514322475860,
    (-135399175439062260), (-87300526805747190), (-87300526805747190),
    (-87300526805747190), (-87300526805747190), (-87300526805747190),
    (-87300526805747190), 663228514322475860, 663228514322475860,
    1033860157683250755]

theorem full_gram_row66_slice :
    (completeGramFlat.drop 4422).take 67 = fullGramRow66List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_gram_row66_query (j : Index) :
    IntegerResidualGenerated.H0.gnum 66 j = fullGramRow66 j := by
  fin_cases j
  · change IntegerResidualGenerated.H0.gramNumerators[4422 + ((0 : Index)).val]! = fullGramRow66 ((0 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow66List
      4422 67 ((0 : Index)) (fullGramRow66 ((0 : Index))) complete_gram_actual_toList full_gram_row66_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4422 + ((1 : Index)).val]! = fullGramRow66 ((1 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow66List
      4422 67 ((1 : Index)) (fullGramRow66 ((1 : Index))) complete_gram_actual_toList full_gram_row66_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4422 + ((2 : Index)).val]! = fullGramRow66 ((2 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow66List
      4422 67 ((2 : Index)) (fullGramRow66 ((2 : Index))) complete_gram_actual_toList full_gram_row66_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4422 + ((3 : Index)).val]! = fullGramRow66 ((3 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow66List
      4422 67 ((3 : Index)) (fullGramRow66 ((3 : Index))) complete_gram_actual_toList full_gram_row66_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4422 + ((4 : Index)).val]! = fullGramRow66 ((4 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow66List
      4422 67 ((4 : Index)) (fullGramRow66 ((4 : Index))) complete_gram_actual_toList full_gram_row66_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4422 + ((5 : Index)).val]! = fullGramRow66 ((5 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow66List
      4422 67 ((5 : Index)) (fullGramRow66 ((5 : Index))) complete_gram_actual_toList full_gram_row66_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4422 + ((6 : Index)).val]! = fullGramRow66 ((6 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow66List
      4422 67 ((6 : Index)) (fullGramRow66 ((6 : Index))) complete_gram_actual_toList full_gram_row66_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4422 + ((7 : Index)).val]! = fullGramRow66 ((7 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow66List
      4422 67 ((7 : Index)) (fullGramRow66 ((7 : Index))) complete_gram_actual_toList full_gram_row66_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4422 + ((8 : Index)).val]! = fullGramRow66 ((8 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow66List
      4422 67 ((8 : Index)) (fullGramRow66 ((8 : Index))) complete_gram_actual_toList full_gram_row66_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4422 + ((9 : Index)).val]! = fullGramRow66 ((9 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow66List
      4422 67 ((9 : Index)) (fullGramRow66 ((9 : Index))) complete_gram_actual_toList full_gram_row66_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4422 + ((10 : Index)).val]! = fullGramRow66 ((10 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow66List
      4422 67 ((10 : Index)) (fullGramRow66 ((10 : Index))) complete_gram_actual_toList full_gram_row66_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4422 + ((11 : Index)).val]! = fullGramRow66 ((11 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow66List
      4422 67 ((11 : Index)) (fullGramRow66 ((11 : Index))) complete_gram_actual_toList full_gram_row66_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4422 + ((12 : Index)).val]! = fullGramRow66 ((12 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow66List
      4422 67 ((12 : Index)) (fullGramRow66 ((12 : Index))) complete_gram_actual_toList full_gram_row66_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4422 + ((13 : Index)).val]! = fullGramRow66 ((13 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow66List
      4422 67 ((13 : Index)) (fullGramRow66 ((13 : Index))) complete_gram_actual_toList full_gram_row66_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4422 + ((14 : Index)).val]! = fullGramRow66 ((14 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow66List
      4422 67 ((14 : Index)) (fullGramRow66 ((14 : Index))) complete_gram_actual_toList full_gram_row66_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4422 + ((15 : Index)).val]! = fullGramRow66 ((15 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow66List
      4422 67 ((15 : Index)) (fullGramRow66 ((15 : Index))) complete_gram_actual_toList full_gram_row66_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4422 + ((16 : Index)).val]! = fullGramRow66 ((16 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow66List
      4422 67 ((16 : Index)) (fullGramRow66 ((16 : Index))) complete_gram_actual_toList full_gram_row66_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4422 + ((17 : Index)).val]! = fullGramRow66 ((17 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow66List
      4422 67 ((17 : Index)) (fullGramRow66 ((17 : Index))) complete_gram_actual_toList full_gram_row66_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4422 + ((18 : Index)).val]! = fullGramRow66 ((18 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow66List
      4422 67 ((18 : Index)) (fullGramRow66 ((18 : Index))) complete_gram_actual_toList full_gram_row66_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4422 + ((19 : Index)).val]! = fullGramRow66 ((19 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow66List
      4422 67 ((19 : Index)) (fullGramRow66 ((19 : Index))) complete_gram_actual_toList full_gram_row66_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4422 + ((20 : Index)).val]! = fullGramRow66 ((20 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow66List
      4422 67 ((20 : Index)) (fullGramRow66 ((20 : Index))) complete_gram_actual_toList full_gram_row66_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4422 + ((21 : Index)).val]! = fullGramRow66 ((21 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow66List
      4422 67 ((21 : Index)) (fullGramRow66 ((21 : Index))) complete_gram_actual_toList full_gram_row66_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4422 + ((22 : Index)).val]! = fullGramRow66 ((22 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow66List
      4422 67 ((22 : Index)) (fullGramRow66 ((22 : Index))) complete_gram_actual_toList full_gram_row66_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4422 + ((23 : Index)).val]! = fullGramRow66 ((23 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow66List
      4422 67 ((23 : Index)) (fullGramRow66 ((23 : Index))) complete_gram_actual_toList full_gram_row66_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4422 + ((24 : Index)).val]! = fullGramRow66 ((24 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow66List
      4422 67 ((24 : Index)) (fullGramRow66 ((24 : Index))) complete_gram_actual_toList full_gram_row66_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4422 + ((25 : Index)).val]! = fullGramRow66 ((25 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow66List
      4422 67 ((25 : Index)) (fullGramRow66 ((25 : Index))) complete_gram_actual_toList full_gram_row66_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4422 + ((26 : Index)).val]! = fullGramRow66 ((26 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow66List
      4422 67 ((26 : Index)) (fullGramRow66 ((26 : Index))) complete_gram_actual_toList full_gram_row66_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4422 + ((27 : Index)).val]! = fullGramRow66 ((27 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow66List
      4422 67 ((27 : Index)) (fullGramRow66 ((27 : Index))) complete_gram_actual_toList full_gram_row66_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4422 + ((28 : Index)).val]! = fullGramRow66 ((28 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow66List
      4422 67 ((28 : Index)) (fullGramRow66 ((28 : Index))) complete_gram_actual_toList full_gram_row66_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4422 + ((29 : Index)).val]! = fullGramRow66 ((29 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow66List
      4422 67 ((29 : Index)) (fullGramRow66 ((29 : Index))) complete_gram_actual_toList full_gram_row66_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4422 + ((30 : Index)).val]! = fullGramRow66 ((30 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow66List
      4422 67 ((30 : Index)) (fullGramRow66 ((30 : Index))) complete_gram_actual_toList full_gram_row66_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4422 + ((31 : Index)).val]! = fullGramRow66 ((31 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow66List
      4422 67 ((31 : Index)) (fullGramRow66 ((31 : Index))) complete_gram_actual_toList full_gram_row66_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4422 + ((32 : Index)).val]! = fullGramRow66 ((32 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow66List
      4422 67 ((32 : Index)) (fullGramRow66 ((32 : Index))) complete_gram_actual_toList full_gram_row66_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4422 + ((33 : Index)).val]! = fullGramRow66 ((33 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow66List
      4422 67 ((33 : Index)) (fullGramRow66 ((33 : Index))) complete_gram_actual_toList full_gram_row66_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4422 + ((34 : Index)).val]! = fullGramRow66 ((34 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow66List
      4422 67 ((34 : Index)) (fullGramRow66 ((34 : Index))) complete_gram_actual_toList full_gram_row66_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4422 + ((35 : Index)).val]! = fullGramRow66 ((35 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow66List
      4422 67 ((35 : Index)) (fullGramRow66 ((35 : Index))) complete_gram_actual_toList full_gram_row66_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4422 + ((36 : Index)).val]! = fullGramRow66 ((36 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow66List
      4422 67 ((36 : Index)) (fullGramRow66 ((36 : Index))) complete_gram_actual_toList full_gram_row66_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4422 + ((37 : Index)).val]! = fullGramRow66 ((37 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow66List
      4422 67 ((37 : Index)) (fullGramRow66 ((37 : Index))) complete_gram_actual_toList full_gram_row66_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4422 + ((38 : Index)).val]! = fullGramRow66 ((38 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow66List
      4422 67 ((38 : Index)) (fullGramRow66 ((38 : Index))) complete_gram_actual_toList full_gram_row66_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4422 + ((39 : Index)).val]! = fullGramRow66 ((39 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow66List
      4422 67 ((39 : Index)) (fullGramRow66 ((39 : Index))) complete_gram_actual_toList full_gram_row66_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4422 + ((40 : Index)).val]! = fullGramRow66 ((40 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow66List
      4422 67 ((40 : Index)) (fullGramRow66 ((40 : Index))) complete_gram_actual_toList full_gram_row66_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4422 + ((41 : Index)).val]! = fullGramRow66 ((41 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow66List
      4422 67 ((41 : Index)) (fullGramRow66 ((41 : Index))) complete_gram_actual_toList full_gram_row66_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4422 + ((42 : Index)).val]! = fullGramRow66 ((42 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow66List
      4422 67 ((42 : Index)) (fullGramRow66 ((42 : Index))) complete_gram_actual_toList full_gram_row66_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4422 + ((43 : Index)).val]! = fullGramRow66 ((43 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow66List
      4422 67 ((43 : Index)) (fullGramRow66 ((43 : Index))) complete_gram_actual_toList full_gram_row66_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4422 + ((44 : Index)).val]! = fullGramRow66 ((44 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow66List
      4422 67 ((44 : Index)) (fullGramRow66 ((44 : Index))) complete_gram_actual_toList full_gram_row66_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4422 + ((45 : Index)).val]! = fullGramRow66 ((45 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow66List
      4422 67 ((45 : Index)) (fullGramRow66 ((45 : Index))) complete_gram_actual_toList full_gram_row66_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4422 + ((46 : Index)).val]! = fullGramRow66 ((46 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow66List
      4422 67 ((46 : Index)) (fullGramRow66 ((46 : Index))) complete_gram_actual_toList full_gram_row66_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4422 + ((47 : Index)).val]! = fullGramRow66 ((47 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow66List
      4422 67 ((47 : Index)) (fullGramRow66 ((47 : Index))) complete_gram_actual_toList full_gram_row66_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4422 + ((48 : Index)).val]! = fullGramRow66 ((48 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow66List
      4422 67 ((48 : Index)) (fullGramRow66 ((48 : Index))) complete_gram_actual_toList full_gram_row66_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4422 + ((49 : Index)).val]! = fullGramRow66 ((49 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow66List
      4422 67 ((49 : Index)) (fullGramRow66 ((49 : Index))) complete_gram_actual_toList full_gram_row66_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4422 + ((50 : Index)).val]! = fullGramRow66 ((50 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow66List
      4422 67 ((50 : Index)) (fullGramRow66 ((50 : Index))) complete_gram_actual_toList full_gram_row66_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4422 + ((51 : Index)).val]! = fullGramRow66 ((51 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow66List
      4422 67 ((51 : Index)) (fullGramRow66 ((51 : Index))) complete_gram_actual_toList full_gram_row66_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4422 + ((52 : Index)).val]! = fullGramRow66 ((52 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow66List
      4422 67 ((52 : Index)) (fullGramRow66 ((52 : Index))) complete_gram_actual_toList full_gram_row66_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4422 + ((53 : Index)).val]! = fullGramRow66 ((53 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow66List
      4422 67 ((53 : Index)) (fullGramRow66 ((53 : Index))) complete_gram_actual_toList full_gram_row66_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4422 + ((54 : Index)).val]! = fullGramRow66 ((54 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow66List
      4422 67 ((54 : Index)) (fullGramRow66 ((54 : Index))) complete_gram_actual_toList full_gram_row66_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4422 + ((55 : Index)).val]! = fullGramRow66 ((55 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow66List
      4422 67 ((55 : Index)) (fullGramRow66 ((55 : Index))) complete_gram_actual_toList full_gram_row66_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4422 + ((56 : Index)).val]! = fullGramRow66 ((56 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow66List
      4422 67 ((56 : Index)) (fullGramRow66 ((56 : Index))) complete_gram_actual_toList full_gram_row66_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4422 + ((57 : Index)).val]! = fullGramRow66 ((57 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow66List
      4422 67 ((57 : Index)) (fullGramRow66 ((57 : Index))) complete_gram_actual_toList full_gram_row66_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4422 + ((58 : Index)).val]! = fullGramRow66 ((58 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow66List
      4422 67 ((58 : Index)) (fullGramRow66 ((58 : Index))) complete_gram_actual_toList full_gram_row66_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4422 + ((59 : Index)).val]! = fullGramRow66 ((59 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow66List
      4422 67 ((59 : Index)) (fullGramRow66 ((59 : Index))) complete_gram_actual_toList full_gram_row66_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4422 + ((60 : Index)).val]! = fullGramRow66 ((60 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow66List
      4422 67 ((60 : Index)) (fullGramRow66 ((60 : Index))) complete_gram_actual_toList full_gram_row66_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4422 + ((61 : Index)).val]! = fullGramRow66 ((61 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow66List
      4422 67 ((61 : Index)) (fullGramRow66 ((61 : Index))) complete_gram_actual_toList full_gram_row66_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4422 + ((62 : Index)).val]! = fullGramRow66 ((62 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow66List
      4422 67 ((62 : Index)) (fullGramRow66 ((62 : Index))) complete_gram_actual_toList full_gram_row66_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4422 + ((63 : Index)).val]! = fullGramRow66 ((63 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow66List
      4422 67 ((63 : Index)) (fullGramRow66 ((63 : Index))) complete_gram_actual_toList full_gram_row66_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4422 + ((64 : Index)).val]! = fullGramRow66 ((64 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow66List
      4422 67 ((64 : Index)) (fullGramRow66 ((64 : Index))) complete_gram_actual_toList full_gram_row66_slice ?_
    decide +kernel
  · exact gram_66_65
  · exact gram_66_66
end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def fullGramRow66 : Index → Int :=
  ![770653921371295500, (-637357154710120020), (-637357154710120020),
    (-637357154710120020), (-637357154710120020), 415779953383582884,
    415779953383582884, 415779953383582884, (-637357154710120020),
    415779953383582884, 415779953383582884, 415779953383582884,
    (-637357154710120020), 415779953383582884, 415779953383582884,
    415779953383582884, (-470215009082123910), 172142765725633560,
    172142765725633560, 172142765725633560, 172142765725633560,
    172142765725633560, 172142765725633560, (-470215009082123910),
    172142765725633560, 172142765725633560, 172142765725633560,
    172142765725633560, 172142765725633560, 172142765725633560,
    (-815149241816210840), 126720950987036340, 126720950987036340,
    126720950987036340, 126720950987036340, 126720950987036340,
    126720950987036340, (-470215009082123910), 172142765725633560,
    172142765725633560, 172142765725633560, 172142765725633560,
    172142765725633560, 172142765725633560, 216795638824744320,
    216795638824744320, 652560175251144105, (-470215009082123910),
    172142765725633560, 172142765725633560, 172142765725633560,
    172142765725633560, 172142765725633560, 172142765725633560,
    216795638824744320, 216795638824744320, 652560175251144105,
    (-815149241816210840), 126720950987036340, 126720950987036340,
    126720950987036340, 126720950987036340, 126720950987036340,
    126720950987036340, 652560175251144105, 652560175251144105,
    1160542665345899385]

def fullGramRow66List : List Int :=
  [770653921371295500, (-637357154710120020), (-637357154710120020),
    (-637357154710120020), (-637357154710120020), 415779953383582884,
    415779953383582884, 415779953383582884, (-637357154710120020),
    415779953383582884, 415779953383582884, 415779953383582884,
    (-637357154710120020), 415779953383582884, 415779953383582884,
    415779953383582884, (-470215009082123910), 172142765725633560,
    172142765725633560, 172142765725633560, 172142765725633560,
    172142765725633560, 172142765725633560, (-470215009082123910),
    172142765725633560, 172142765725633560, 172142765725633560,
    172142765725633560, 172142765725633560, 172142765725633560,
    (-815149241816210840), 126720950987036340, 126720950987036340,
    126720950987036340, 126720950987036340, 126720950987036340,
    126720950987036340, (-470215009082123910), 172142765725633560,
    172142765725633560, 172142765725633560, 172142765725633560,
    172142765725633560, 172142765725633560, 216795638824744320,
    216795638824744320, 652560175251144105, (-470215009082123910),
    172142765725633560, 172142765725633560, 172142765725633560,
    172142765725633560, 172142765725633560, 172142765725633560,
    216795638824744320, 216795638824744320, 652560175251144105,
    (-815149241816210840), 126720950987036340, 126720950987036340,
    126720950987036340, 126720950987036340, 126720950987036340,
    126720950987036340, 652560175251144105, 652560175251144105,
    1160542665345899385]

theorem full_gram_row66_slice :
    (completeGramFlat.drop 4422).take 67 = fullGramRow66List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_gram_row66_query (j : Index) :
    IntegerResidualGenerated.K0.gnum 66 j = fullGramRow66 j := by
  change IntegerResidualGenerated.K0.gramNumerators[4422 + j.val]! = fullGramRow66 j
  refine H0Queries.array_entry_of_cached_list_row
    IntegerResidualGenerated.K0.gramNumerators completeGramFlat fullGramRow66List
    4422 67 j (fullGramRow66 j) complete_gram_actual_toList full_gram_row66_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
