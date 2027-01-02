/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/PilotEntryQueries
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite residual_row66_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/PilotEntryQueries.residual_row66_query
   digest: Exact residual_row66_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.ArraySizes

/-! H0 source-only pilot using unchanged actual Gram, factor and residual arrays. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def residualRow66 : Index → Int :=
  ![(-12811129236750), (-5052680175686), 3791858840770,
    8893722421870, 7610595391399, (-16436775105465),
    (-12521764389420), (-17323904269386), 9865910125357,
    2355481472058, 3937124367033, 2813153777577,
    2771865730348, 4829077208670, 11400302808180,
    11340842736366, 19244660588985, (-17766053266104),
    (-19004352302793), (-13454477192013), (-1757238947607),
    2350425545325, 8037848324649, 7996148990232,
    (-7913384779014), (-12445530993753), (-558068066127),
    699149910030, (-751803144378), 7088055446043,
    20268993625749, (-7347404947233), (-14787262555416),
    (-425091914598), (-15320127484155), (-2808477592557),
    6073778519172, (-2579279350245), (-6083449016931),
    8561541363804, (-2491360134120), 9007183233048,
    (-22796265294231), (-32885223052968), 13659596996760,
    23940804002973, 12706674459578, 2740238308782,
    2235276536064, 14329327457445, (-358596722484),
    8010965332227, (-15764993894364), (-25732826728323),
    (-6622434038220), 3337499927619, (-13056298724227),
    (-10622423213820), (-14891518028595), 6099977070837,
    (-788945989182), 39154144262883, 421762607916,
    (-7461961541385), 11928379044824, 17238765075488,
    1917195769728047523]

theorem residual_row66_query (j : Index) :
    IntegerResidualGenerated.H0.rnum 66 j = residualRow66 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.rnum
    apply Quartic.Generated.FiniteRowCertificates.row_array_entry_of_query
    simp only [IntegerResidualGenerated.H0, IntegerResidualData.h0Residual,
      Array.getElem?_append, Array.size_append, h0Residual_rows000_size, h0Residual_rows032_size]
    rw [← Array.getElem?_toList]
    decide +kernel

theorem gram_65_66 :
    IntegerResidualGenerated.H0.gnum 65 66 = 663228514322475860 := by
  unfold IntegerResidualBlock.gnum
  apply Quartic.Generated.FiniteRowCertificates.row_array_entry_of_query
  simp only [IntegerResidualGenerated.H0, IntegerResidualData.h0Gram,
    Array.getElem?_append, Array.size_append, h0Gram_rows000_size, h0Gram_rows032_size]
  rw [← Array.getElem?_toList]
  decide +kernel

theorem gram_66_66 :
    IntegerResidualGenerated.H0.gnum 66 66 = 1033860157683250755 := by
  unfold IntegerResidualBlock.gnum
  apply Quartic.Generated.FiniteRowCertificates.row_array_entry_of_query
  simp only [IntegerResidualGenerated.H0, IntegerResidualData.h0Gram,
    Array.getElem?_append, Array.size_append, h0Gram_rows000_size, h0Gram_rows032_size]
  rw [← Array.getElem?_toList]
  decide +kernel

theorem gram_66_65 :
    IntegerResidualGenerated.H0.gnum 66 65 = 663228514322475860 := by
  unfold IntegerResidualBlock.gnum
  apply Quartic.Generated.FiniteRowCertificates.row_array_entry_of_query
  simp only [IntegerResidualGenerated.H0, IntegerResidualData.h0Gram,
    Array.getElem?_append, Array.size_append, h0Gram_rows000_size, h0Gram_rows032_size]
  rw [← Array.getElem?_toList]
  decide +kernel

theorem residual_65_66 :
    IntegerResidualGenerated.H0.rnum 65 66 = 17238765075488 := by
  unfold IntegerResidualBlock.rnum
  apply Quartic.Generated.FiniteRowCertificates.row_array_entry_of_query
  simp only [IntegerResidualGenerated.H0, IntegerResidualData.h0Residual,
    Array.getElem?_append, Array.size_append, h0Residual_rows000_size, h0Residual_rows032_size]
  rw [← Array.getElem?_toList]
  decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
