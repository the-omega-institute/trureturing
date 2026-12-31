/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Queries/Gram/Row65
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Queries/Gram/Row65.PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.full_gram_row65_slice
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.RowSliceSupport
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Correspondence.GramAll
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.PilotEntryQueries

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def fullGramRow65 : Index → Int :=
  ![105520791548988660, (-181527332438635040), (-181527332438635040),
    (-181527332438635040), (-181527332438635040), (-150929568841545780),
    (-150929568841545780), (-150929568841545780), (-181527332438635040),
    (-150929568841545780), (-150929568841545780), (-150929568841545780),
    (-181527332438635040), (-150929568841545780), (-150929568841545780),
    (-150929568841545780), 34569671460686817, 1887770547152490,
    1887770547152490, 1887770547152490, 1887770547152490,
    1887770547152490, 1887770547152490, (-135399175439062260),
    (-87300526805747190), (-87300526805747190), (-87300526805747190),
    (-87300526805747190), (-87300526805747190), (-87300526805747190),
    34569671460686817, 1887770547152490, 1887770547152490,
    1887770547152490, 1887770547152490, 1887770547152490,
    1887770547152490, 34569671460686817, 1887770547152490,
    1887770547152490, 1887770547152490, 1887770547152490,
    1887770547152490, 1887770547152490, 314885014005015168,
    663228514322475860, 314885014005015168, 34569671460686817,
    1887770547152490, 1887770547152490, 1887770547152490,
    1887770547152490, 1887770547152490, 1887770547152490,
    314885014005015168, 663228514322475860, 314885014005015168,
    (-135399175439062260), (-87300526805747190), (-87300526805747190),
    (-87300526805747190), (-87300526805747190), (-87300526805747190),
    (-87300526805747190), 663228514322475860, 1033860157683250755,
    663228514322475860]

def fullGramRow65List : List Int :=
  [105520791548988660, (-181527332438635040), (-181527332438635040),
    (-181527332438635040), (-181527332438635040), (-150929568841545780),
    (-150929568841545780), (-150929568841545780), (-181527332438635040),
    (-150929568841545780), (-150929568841545780), (-150929568841545780),
    (-181527332438635040), (-150929568841545780), (-150929568841545780),
    (-150929568841545780), 34569671460686817, 1887770547152490,
    1887770547152490, 1887770547152490, 1887770547152490,
    1887770547152490, 1887770547152490, (-135399175439062260),
    (-87300526805747190), (-87300526805747190), (-87300526805747190),
    (-87300526805747190), (-87300526805747190), (-87300526805747190),
    34569671460686817, 1887770547152490, 1887770547152490,
    1887770547152490, 1887770547152490, 1887770547152490,
    1887770547152490, 34569671460686817, 1887770547152490,
    1887770547152490, 1887770547152490, 1887770547152490,
    1887770547152490, 1887770547152490, 314885014005015168,
    663228514322475860, 314885014005015168, 34569671460686817,
    1887770547152490, 1887770547152490, 1887770547152490,
    1887770547152490, 1887770547152490, 1887770547152490,
    314885014005015168, 663228514322475860, 314885014005015168,
    (-135399175439062260), (-87300526805747190), (-87300526805747190),
    (-87300526805747190), (-87300526805747190), (-87300526805747190),
    (-87300526805747190), 663228514322475860, 1033860157683250755,
    663228514322475860]

theorem full_gram_row65_slice :
    (completeGramFlat.drop 4355).take 67 = fullGramRow65List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_gram_row65_query (j : Index) :
    IntegerResidualGenerated.H0.gnum 65 j = fullGramRow65 j := by
  fin_cases j
  · change IntegerResidualGenerated.H0.gramNumerators[4355 + ((0 : Index)).val]! = fullGramRow65 ((0 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow65List
      4355 67 ((0 : Index)) (fullGramRow65 ((0 : Index))) complete_gram_actual_toList full_gram_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4355 + ((1 : Index)).val]! = fullGramRow65 ((1 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow65List
      4355 67 ((1 : Index)) (fullGramRow65 ((1 : Index))) complete_gram_actual_toList full_gram_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4355 + ((2 : Index)).val]! = fullGramRow65 ((2 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow65List
      4355 67 ((2 : Index)) (fullGramRow65 ((2 : Index))) complete_gram_actual_toList full_gram_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4355 + ((3 : Index)).val]! = fullGramRow65 ((3 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow65List
      4355 67 ((3 : Index)) (fullGramRow65 ((3 : Index))) complete_gram_actual_toList full_gram_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4355 + ((4 : Index)).val]! = fullGramRow65 ((4 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow65List
      4355 67 ((4 : Index)) (fullGramRow65 ((4 : Index))) complete_gram_actual_toList full_gram_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4355 + ((5 : Index)).val]! = fullGramRow65 ((5 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow65List
      4355 67 ((5 : Index)) (fullGramRow65 ((5 : Index))) complete_gram_actual_toList full_gram_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4355 + ((6 : Index)).val]! = fullGramRow65 ((6 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow65List
      4355 67 ((6 : Index)) (fullGramRow65 ((6 : Index))) complete_gram_actual_toList full_gram_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4355 + ((7 : Index)).val]! = fullGramRow65 ((7 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow65List
      4355 67 ((7 : Index)) (fullGramRow65 ((7 : Index))) complete_gram_actual_toList full_gram_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4355 + ((8 : Index)).val]! = fullGramRow65 ((8 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow65List
      4355 67 ((8 : Index)) (fullGramRow65 ((8 : Index))) complete_gram_actual_toList full_gram_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4355 + ((9 : Index)).val]! = fullGramRow65 ((9 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow65List
      4355 67 ((9 : Index)) (fullGramRow65 ((9 : Index))) complete_gram_actual_toList full_gram_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4355 + ((10 : Index)).val]! = fullGramRow65 ((10 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow65List
      4355 67 ((10 : Index)) (fullGramRow65 ((10 : Index))) complete_gram_actual_toList full_gram_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4355 + ((11 : Index)).val]! = fullGramRow65 ((11 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow65List
      4355 67 ((11 : Index)) (fullGramRow65 ((11 : Index))) complete_gram_actual_toList full_gram_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4355 + ((12 : Index)).val]! = fullGramRow65 ((12 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow65List
      4355 67 ((12 : Index)) (fullGramRow65 ((12 : Index))) complete_gram_actual_toList full_gram_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4355 + ((13 : Index)).val]! = fullGramRow65 ((13 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow65List
      4355 67 ((13 : Index)) (fullGramRow65 ((13 : Index))) complete_gram_actual_toList full_gram_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4355 + ((14 : Index)).val]! = fullGramRow65 ((14 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow65List
      4355 67 ((14 : Index)) (fullGramRow65 ((14 : Index))) complete_gram_actual_toList full_gram_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4355 + ((15 : Index)).val]! = fullGramRow65 ((15 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow65List
      4355 67 ((15 : Index)) (fullGramRow65 ((15 : Index))) complete_gram_actual_toList full_gram_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4355 + ((16 : Index)).val]! = fullGramRow65 ((16 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow65List
      4355 67 ((16 : Index)) (fullGramRow65 ((16 : Index))) complete_gram_actual_toList full_gram_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4355 + ((17 : Index)).val]! = fullGramRow65 ((17 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow65List
      4355 67 ((17 : Index)) (fullGramRow65 ((17 : Index))) complete_gram_actual_toList full_gram_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4355 + ((18 : Index)).val]! = fullGramRow65 ((18 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow65List
      4355 67 ((18 : Index)) (fullGramRow65 ((18 : Index))) complete_gram_actual_toList full_gram_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4355 + ((19 : Index)).val]! = fullGramRow65 ((19 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow65List
      4355 67 ((19 : Index)) (fullGramRow65 ((19 : Index))) complete_gram_actual_toList full_gram_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4355 + ((20 : Index)).val]! = fullGramRow65 ((20 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow65List
      4355 67 ((20 : Index)) (fullGramRow65 ((20 : Index))) complete_gram_actual_toList full_gram_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4355 + ((21 : Index)).val]! = fullGramRow65 ((21 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow65List
      4355 67 ((21 : Index)) (fullGramRow65 ((21 : Index))) complete_gram_actual_toList full_gram_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4355 + ((22 : Index)).val]! = fullGramRow65 ((22 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow65List
      4355 67 ((22 : Index)) (fullGramRow65 ((22 : Index))) complete_gram_actual_toList full_gram_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4355 + ((23 : Index)).val]! = fullGramRow65 ((23 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow65List
      4355 67 ((23 : Index)) (fullGramRow65 ((23 : Index))) complete_gram_actual_toList full_gram_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4355 + ((24 : Index)).val]! = fullGramRow65 ((24 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow65List
      4355 67 ((24 : Index)) (fullGramRow65 ((24 : Index))) complete_gram_actual_toList full_gram_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4355 + ((25 : Index)).val]! = fullGramRow65 ((25 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow65List
      4355 67 ((25 : Index)) (fullGramRow65 ((25 : Index))) complete_gram_actual_toList full_gram_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4355 + ((26 : Index)).val]! = fullGramRow65 ((26 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow65List
      4355 67 ((26 : Index)) (fullGramRow65 ((26 : Index))) complete_gram_actual_toList full_gram_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4355 + ((27 : Index)).val]! = fullGramRow65 ((27 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow65List
      4355 67 ((27 : Index)) (fullGramRow65 ((27 : Index))) complete_gram_actual_toList full_gram_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4355 + ((28 : Index)).val]! = fullGramRow65 ((28 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow65List
      4355 67 ((28 : Index)) (fullGramRow65 ((28 : Index))) complete_gram_actual_toList full_gram_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4355 + ((29 : Index)).val]! = fullGramRow65 ((29 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow65List
      4355 67 ((29 : Index)) (fullGramRow65 ((29 : Index))) complete_gram_actual_toList full_gram_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4355 + ((30 : Index)).val]! = fullGramRow65 ((30 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow65List
      4355 67 ((30 : Index)) (fullGramRow65 ((30 : Index))) complete_gram_actual_toList full_gram_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4355 + ((31 : Index)).val]! = fullGramRow65 ((31 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow65List
      4355 67 ((31 : Index)) (fullGramRow65 ((31 : Index))) complete_gram_actual_toList full_gram_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4355 + ((32 : Index)).val]! = fullGramRow65 ((32 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow65List
      4355 67 ((32 : Index)) (fullGramRow65 ((32 : Index))) complete_gram_actual_toList full_gram_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4355 + ((33 : Index)).val]! = fullGramRow65 ((33 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow65List
      4355 67 ((33 : Index)) (fullGramRow65 ((33 : Index))) complete_gram_actual_toList full_gram_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4355 + ((34 : Index)).val]! = fullGramRow65 ((34 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow65List
      4355 67 ((34 : Index)) (fullGramRow65 ((34 : Index))) complete_gram_actual_toList full_gram_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4355 + ((35 : Index)).val]! = fullGramRow65 ((35 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow65List
      4355 67 ((35 : Index)) (fullGramRow65 ((35 : Index))) complete_gram_actual_toList full_gram_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4355 + ((36 : Index)).val]! = fullGramRow65 ((36 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow65List
      4355 67 ((36 : Index)) (fullGramRow65 ((36 : Index))) complete_gram_actual_toList full_gram_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4355 + ((37 : Index)).val]! = fullGramRow65 ((37 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow65List
      4355 67 ((37 : Index)) (fullGramRow65 ((37 : Index))) complete_gram_actual_toList full_gram_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4355 + ((38 : Index)).val]! = fullGramRow65 ((38 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow65List
      4355 67 ((38 : Index)) (fullGramRow65 ((38 : Index))) complete_gram_actual_toList full_gram_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4355 + ((39 : Index)).val]! = fullGramRow65 ((39 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow65List
      4355 67 ((39 : Index)) (fullGramRow65 ((39 : Index))) complete_gram_actual_toList full_gram_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4355 + ((40 : Index)).val]! = fullGramRow65 ((40 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow65List
      4355 67 ((40 : Index)) (fullGramRow65 ((40 : Index))) complete_gram_actual_toList full_gram_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4355 + ((41 : Index)).val]! = fullGramRow65 ((41 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow65List
      4355 67 ((41 : Index)) (fullGramRow65 ((41 : Index))) complete_gram_actual_toList full_gram_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4355 + ((42 : Index)).val]! = fullGramRow65 ((42 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow65List
      4355 67 ((42 : Index)) (fullGramRow65 ((42 : Index))) complete_gram_actual_toList full_gram_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4355 + ((43 : Index)).val]! = fullGramRow65 ((43 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow65List
      4355 67 ((43 : Index)) (fullGramRow65 ((43 : Index))) complete_gram_actual_toList full_gram_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4355 + ((44 : Index)).val]! = fullGramRow65 ((44 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow65List
      4355 67 ((44 : Index)) (fullGramRow65 ((44 : Index))) complete_gram_actual_toList full_gram_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4355 + ((45 : Index)).val]! = fullGramRow65 ((45 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow65List
      4355 67 ((45 : Index)) (fullGramRow65 ((45 : Index))) complete_gram_actual_toList full_gram_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4355 + ((46 : Index)).val]! = fullGramRow65 ((46 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow65List
      4355 67 ((46 : Index)) (fullGramRow65 ((46 : Index))) complete_gram_actual_toList full_gram_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4355 + ((47 : Index)).val]! = fullGramRow65 ((47 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow65List
      4355 67 ((47 : Index)) (fullGramRow65 ((47 : Index))) complete_gram_actual_toList full_gram_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4355 + ((48 : Index)).val]! = fullGramRow65 ((48 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow65List
      4355 67 ((48 : Index)) (fullGramRow65 ((48 : Index))) complete_gram_actual_toList full_gram_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4355 + ((49 : Index)).val]! = fullGramRow65 ((49 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow65List
      4355 67 ((49 : Index)) (fullGramRow65 ((49 : Index))) complete_gram_actual_toList full_gram_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4355 + ((50 : Index)).val]! = fullGramRow65 ((50 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow65List
      4355 67 ((50 : Index)) (fullGramRow65 ((50 : Index))) complete_gram_actual_toList full_gram_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4355 + ((51 : Index)).val]! = fullGramRow65 ((51 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow65List
      4355 67 ((51 : Index)) (fullGramRow65 ((51 : Index))) complete_gram_actual_toList full_gram_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4355 + ((52 : Index)).val]! = fullGramRow65 ((52 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow65List
      4355 67 ((52 : Index)) (fullGramRow65 ((52 : Index))) complete_gram_actual_toList full_gram_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4355 + ((53 : Index)).val]! = fullGramRow65 ((53 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow65List
      4355 67 ((53 : Index)) (fullGramRow65 ((53 : Index))) complete_gram_actual_toList full_gram_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4355 + ((54 : Index)).val]! = fullGramRow65 ((54 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow65List
      4355 67 ((54 : Index)) (fullGramRow65 ((54 : Index))) complete_gram_actual_toList full_gram_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4355 + ((55 : Index)).val]! = fullGramRow65 ((55 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow65List
      4355 67 ((55 : Index)) (fullGramRow65 ((55 : Index))) complete_gram_actual_toList full_gram_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4355 + ((56 : Index)).val]! = fullGramRow65 ((56 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow65List
      4355 67 ((56 : Index)) (fullGramRow65 ((56 : Index))) complete_gram_actual_toList full_gram_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4355 + ((57 : Index)).val]! = fullGramRow65 ((57 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow65List
      4355 67 ((57 : Index)) (fullGramRow65 ((57 : Index))) complete_gram_actual_toList full_gram_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4355 + ((58 : Index)).val]! = fullGramRow65 ((58 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow65List
      4355 67 ((58 : Index)) (fullGramRow65 ((58 : Index))) complete_gram_actual_toList full_gram_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4355 + ((59 : Index)).val]! = fullGramRow65 ((59 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow65List
      4355 67 ((59 : Index)) (fullGramRow65 ((59 : Index))) complete_gram_actual_toList full_gram_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4355 + ((60 : Index)).val]! = fullGramRow65 ((60 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow65List
      4355 67 ((60 : Index)) (fullGramRow65 ((60 : Index))) complete_gram_actual_toList full_gram_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4355 + ((61 : Index)).val]! = fullGramRow65 ((61 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow65List
      4355 67 ((61 : Index)) (fullGramRow65 ((61 : Index))) complete_gram_actual_toList full_gram_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4355 + ((62 : Index)).val]! = fullGramRow65 ((62 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow65List
      4355 67 ((62 : Index)) (fullGramRow65 ((62 : Index))) complete_gram_actual_toList full_gram_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4355 + ((63 : Index)).val]! = fullGramRow65 ((63 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow65List
      4355 67 ((63 : Index)) (fullGramRow65 ((63 : Index))) complete_gram_actual_toList full_gram_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4355 + ((64 : Index)).val]! = fullGramRow65 ((64 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow65List
      4355 67 ((64 : Index)) (fullGramRow65 ((64 : Index))) complete_gram_actual_toList full_gram_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.gramNumerators[4355 + ((65 : Index)).val]! = fullGramRow65 ((65 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.gramNumerators completeGramFlat fullGramRow65List
      4355 67 ((65 : Index)) (fullGramRow65 ((65 : Index))) complete_gram_actual_toList full_gram_row65_slice ?_
    decide +kernel
  · exact gram_65_66
end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def fullGramRow65 : Index → Int :=
  ![770653921371295500, (-637357154710120020), (-637357154710120020),
    (-637357154710120020), (-637357154710120020), 415779953383582884,
    415779953383582884, 415779953383582884, (-637357154710120020),
    415779953383582884, 415779953383582884, 415779953383582884,
    (-637357154710120020), 415779953383582884, 415779953383582884,
    415779953383582884, (-470215009082123910), 172142765725633560,
    172142765725633560, 172142765725633560, 172142765725633560,
    172142765725633560, 172142765725633560, (-815149241816210840),
    126720950987036340, 126720950987036340, 126720950987036340,
    126720950987036340, 126720950987036340, 126720950987036340,
    (-470215009082123910), 172142765725633560, 172142765725633560,
    172142765725633560, 172142765725633560, 172142765725633560,
    172142765725633560, (-470215009082123910), 172142765725633560,
    172142765725633560, 172142765725633560, 172142765725633560,
    172142765725633560, 172142765725633560, 216795638824744320,
    652560175251144105, 216795638824744320, (-470215009082123910),
    172142765725633560, 172142765725633560, 172142765725633560,
    172142765725633560, 172142765725633560, 172142765725633560,
    216795638824744320, 652560175251144105, 216795638824744320,
    (-815149241816210840), 126720950987036340, 126720950987036340,
    126720950987036340, 126720950987036340, 126720950987036340,
    126720950987036340, 652560175251144105, 1160542665345899385,
    652560175251144105]

def fullGramRow65List : List Int :=
  [770653921371295500, (-637357154710120020), (-637357154710120020),
    (-637357154710120020), (-637357154710120020), 415779953383582884,
    415779953383582884, 415779953383582884, (-637357154710120020),
    415779953383582884, 415779953383582884, 415779953383582884,
    (-637357154710120020), 415779953383582884, 415779953383582884,
    415779953383582884, (-470215009082123910), 172142765725633560,
    172142765725633560, 172142765725633560, 172142765725633560,
    172142765725633560, 172142765725633560, (-815149241816210840),
    126720950987036340, 126720950987036340, 126720950987036340,
    126720950987036340, 126720950987036340, 126720950987036340,
    (-470215009082123910), 172142765725633560, 172142765725633560,
    172142765725633560, 172142765725633560, 172142765725633560,
    172142765725633560, (-470215009082123910), 172142765725633560,
    172142765725633560, 172142765725633560, 172142765725633560,
    172142765725633560, 172142765725633560, 216795638824744320,
    652560175251144105, 216795638824744320, (-470215009082123910),
    172142765725633560, 172142765725633560, 172142765725633560,
    172142765725633560, 172142765725633560, 172142765725633560,
    216795638824744320, 652560175251144105, 216795638824744320,
    (-815149241816210840), 126720950987036340, 126720950987036340,
    126720950987036340, 126720950987036340, 126720950987036340,
    126720950987036340, 652560175251144105, 1160542665345899385,
    652560175251144105]

theorem full_gram_row65_slice :
    (completeGramFlat.drop 4355).take 67 = fullGramRow65List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_gram_row65_query (j : Index) :
    IntegerResidualGenerated.K0.gnum 65 j = fullGramRow65 j := by
  change IntegerResidualGenerated.K0.gramNumerators[4355 + j.val]! = fullGramRow65 j
  refine H0Queries.array_entry_of_cached_list_row
    IntegerResidualGenerated.K0.gramNumerators completeGramFlat fullGramRow65List
    4355 67 j (fullGramRow65 j) complete_gram_actual_toList full_gram_row65_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
