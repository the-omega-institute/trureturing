/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Correspondence/Factor000
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Correspondence/Factor000.PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.completeFactor000Span00_02_query
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Correspondence.Factor000Leaves00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Correspondence.Factor000Leaves01

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def completeFactor000Span00_02 : List Int :=
  completeFactor000Leaf00 ++ completeFactor000Leaf01

theorem completeFactor000Span00_02_query :
    (IntegerResidualData.h0FactorRows000.toList.drop 0).take (128-0) = completeFactor000Span00_02 := by
  exact complete_list_segment_join _ _ _ 0 64 128
    (by decide +kernel) (by decide +kernel) completeFactor000_segment00 completeFactor000_segment01

def completeFactor000Span02_04 : List Int :=
  completeFactor000Leaf02 ++ completeFactor000Leaf03

theorem completeFactor000Span02_04_query :
    (IntegerResidualData.h0FactorRows000.toList.drop 128).take (256-128) = completeFactor000Span02_04 := by
  exact complete_list_segment_join _ _ _ 128 192 256
    (by decide +kernel) (by decide +kernel) completeFactor000_segment02 completeFactor000_segment03

def completeFactor000Span00_04 : List Int :=
  completeFactor000Span00_02 ++ completeFactor000Span02_04

theorem completeFactor000Span00_04_query :
    (IntegerResidualData.h0FactorRows000.toList.drop 0).take (256-0) = completeFactor000Span00_04 := by
  exact complete_list_segment_join _ _ _ 0 128 256
    (by decide +kernel) (by decide +kernel) completeFactor000Span00_02_query completeFactor000Span02_04_query

def completeFactor000Span04_06 : List Int :=
  completeFactor000Leaf04 ++ completeFactor000Leaf05

theorem completeFactor000Span04_06_query :
    (IntegerResidualData.h0FactorRows000.toList.drop 256).take (384-256) = completeFactor000Span04_06 := by
  exact complete_list_segment_join _ _ _ 256 320 384
    (by decide +kernel) (by decide +kernel) completeFactor000_segment04 completeFactor000_segment05

def completeFactor000Span06_08 : List Int :=
  completeFactor000Leaf06 ++ completeFactor000Leaf07

theorem completeFactor000Span06_08_query :
    (IntegerResidualData.h0FactorRows000.toList.drop 384).take (512-384) = completeFactor000Span06_08 := by
  exact complete_list_segment_join _ _ _ 384 448 512
    (by decide +kernel) (by decide +kernel) completeFactor000_segment06 completeFactor000_segment07

def completeFactor000Span04_08 : List Int :=
  completeFactor000Span04_06 ++ completeFactor000Span06_08

theorem completeFactor000Span04_08_query :
    (IntegerResidualData.h0FactorRows000.toList.drop 256).take (512-256) = completeFactor000Span04_08 := by
  exact complete_list_segment_join _ _ _ 256 384 512
    (by decide +kernel) (by decide +kernel) completeFactor000Span04_06_query completeFactor000Span06_08_query

def completeFactor000Span00_08 : List Int :=
  completeFactor000Span00_04 ++ completeFactor000Span04_08

theorem completeFactor000Span00_08_query :
    (IntegerResidualData.h0FactorRows000.toList.drop 0).take (512-0) = completeFactor000Span00_08 := by
  exact complete_list_segment_join _ _ _ 0 256 512
    (by decide +kernel) (by decide +kernel) completeFactor000Span00_04_query completeFactor000Span04_08_query

def completeFactor000Span08_10 : List Int :=
  completeFactor000Leaf08 ++ completeFactor000Leaf09

theorem completeFactor000Span08_10_query :
    (IntegerResidualData.h0FactorRows000.toList.drop 512).take (640-512) = completeFactor000Span08_10 := by
  exact complete_list_segment_join _ _ _ 512 576 640
    (by decide +kernel) (by decide +kernel) completeFactor000_segment08 completeFactor000_segment09

def completeFactor000Span10_12 : List Int :=
  completeFactor000Leaf10 ++ completeFactor000Leaf11

theorem completeFactor000Span10_12_query :
    (IntegerResidualData.h0FactorRows000.toList.drop 640).take (768-640) = completeFactor000Span10_12 := by
  exact complete_list_segment_join _ _ _ 640 704 768
    (by decide +kernel) (by decide +kernel) completeFactor000_segment10 completeFactor000_segment11

def completeFactor000Span08_12 : List Int :=
  completeFactor000Span08_10 ++ completeFactor000Span10_12

theorem completeFactor000Span08_12_query :
    (IntegerResidualData.h0FactorRows000.toList.drop 512).take (768-512) = completeFactor000Span08_12 := by
  exact complete_list_segment_join _ _ _ 512 640 768
    (by decide +kernel) (by decide +kernel) completeFactor000Span08_10_query completeFactor000Span10_12_query

def completeFactor000Span12_14 : List Int :=
  completeFactor000Leaf12 ++ completeFactor000Leaf13

theorem completeFactor000Span12_14_query :
    (IntegerResidualData.h0FactorRows000.toList.drop 768).take (896-768) = completeFactor000Span12_14 := by
  exact complete_list_segment_join _ _ _ 768 832 896
    (by decide +kernel) (by decide +kernel) completeFactor000_segment12 completeFactor000_segment13

def completeFactor000Span15_17 : List Int :=
  completeFactor000Leaf15 ++ completeFactor000Leaf16

theorem completeFactor000Span15_17_query :
    (IntegerResidualData.h0FactorRows000.toList.drop 960).take (1088-960) = completeFactor000Span15_17 := by
  exact complete_list_segment_join _ _ _ 960 1024 1088
    (by decide +kernel) (by decide +kernel) completeFactor000_segment15 completeFactor000_segment16

def completeFactor000Span14_17 : List Int :=
  completeFactor000Leaf14 ++ completeFactor000Span15_17

theorem completeFactor000Span14_17_query :
    (IntegerResidualData.h0FactorRows000.toList.drop 896).take (1088-896) = completeFactor000Span14_17 := by
  exact complete_list_segment_join _ _ _ 896 960 1088
    (by decide +kernel) (by decide +kernel) completeFactor000_segment14 completeFactor000Span15_17_query

def completeFactor000Span12_17 : List Int :=
  completeFactor000Span12_14 ++ completeFactor000Span14_17

theorem completeFactor000Span12_17_query :
    (IntegerResidualData.h0FactorRows000.toList.drop 768).take (1088-768) = completeFactor000Span12_17 := by
  exact complete_list_segment_join _ _ _ 768 896 1088
    (by decide +kernel) (by decide +kernel) completeFactor000Span12_14_query completeFactor000Span14_17_query

def completeFactor000Span08_17 : List Int :=
  completeFactor000Span08_12 ++ completeFactor000Span12_17

theorem completeFactor000Span08_17_query :
    (IntegerResidualData.h0FactorRows000.toList.drop 512).take (1088-512) = completeFactor000Span08_17 := by
  exact complete_list_segment_join _ _ _ 512 768 1088
    (by decide +kernel) (by decide +kernel) completeFactor000Span08_12_query completeFactor000Span12_17_query

def completeFactor000Span00_17 : List Int :=
  completeFactor000Span00_08 ++ completeFactor000Span08_17

theorem completeFactor000Span00_17_query :
    (IntegerResidualData.h0FactorRows000.toList.drop 0).take (1088-0) = completeFactor000Span00_17 := by
  exact complete_list_segment_join _ _ _ 0 512 1088
    (by decide +kernel) (by decide +kernel) completeFactor000Span00_08_query completeFactor000Span08_17_query

def completeFactor000Span17_19 : List Int :=
  completeFactor000Leaf17 ++ completeFactor000Leaf18

theorem completeFactor000Span17_19_query :
    (IntegerResidualData.h0FactorRows000.toList.drop 1088).take (1216-1088) = completeFactor000Span17_19 := by
  exact complete_list_segment_join _ _ _ 1088 1152 1216
    (by decide +kernel) (by decide +kernel) completeFactor000_segment17 completeFactor000_segment18

def completeFactor000Span19_21 : List Int :=
  completeFactor000Leaf19 ++ completeFactor000Leaf20

theorem completeFactor000Span19_21_query :
    (IntegerResidualData.h0FactorRows000.toList.drop 1216).take (1344-1216) = completeFactor000Span19_21 := by
  exact complete_list_segment_join _ _ _ 1216 1280 1344
    (by decide +kernel) (by decide +kernel) completeFactor000_segment19 completeFactor000_segment20

def completeFactor000Span17_21 : List Int :=
  completeFactor000Span17_19 ++ completeFactor000Span19_21

theorem completeFactor000Span17_21_query :
    (IntegerResidualData.h0FactorRows000.toList.drop 1088).take (1344-1088) = completeFactor000Span17_21 := by
  exact complete_list_segment_join _ _ _ 1088 1216 1344
    (by decide +kernel) (by decide +kernel) completeFactor000Span17_19_query completeFactor000Span19_21_query

def completeFactor000Span21_23 : List Int :=
  completeFactor000Leaf21 ++ completeFactor000Leaf22

theorem completeFactor000Span21_23_query :
    (IntegerResidualData.h0FactorRows000.toList.drop 1344).take (1472-1344) = completeFactor000Span21_23 := by
  exact complete_list_segment_join _ _ _ 1344 1408 1472
    (by decide +kernel) (by decide +kernel) completeFactor000_segment21 completeFactor000_segment22

def completeFactor000Span23_25 : List Int :=
  completeFactor000Leaf23 ++ completeFactor000Leaf24

theorem completeFactor000Span23_25_query :
    (IntegerResidualData.h0FactorRows000.toList.drop 1472).take (1600-1472) = completeFactor000Span23_25 := by
  exact complete_list_segment_join _ _ _ 1472 1536 1600
    (by decide +kernel) (by decide +kernel) completeFactor000_segment23 completeFactor000_segment24

def completeFactor000Span21_25 : List Int :=
  completeFactor000Span21_23 ++ completeFactor000Span23_25

theorem completeFactor000Span21_25_query :
    (IntegerResidualData.h0FactorRows000.toList.drop 1344).take (1600-1344) = completeFactor000Span21_25 := by
  exact complete_list_segment_join _ _ _ 1344 1472 1600
    (by decide +kernel) (by decide +kernel) completeFactor000Span21_23_query completeFactor000Span23_25_query

def completeFactor000Span17_25 : List Int :=
  completeFactor000Span17_21 ++ completeFactor000Span21_25

theorem completeFactor000Span17_25_query :
    (IntegerResidualData.h0FactorRows000.toList.drop 1088).take (1600-1088) = completeFactor000Span17_25 := by
  exact complete_list_segment_join _ _ _ 1088 1344 1600
    (by decide +kernel) (by decide +kernel) completeFactor000Span17_21_query completeFactor000Span21_25_query

def completeFactor000Span25_27 : List Int :=
  completeFactor000Leaf25 ++ completeFactor000Leaf26

theorem completeFactor000Span25_27_query :
    (IntegerResidualData.h0FactorRows000.toList.drop 1600).take (1728-1600) = completeFactor000Span25_27 := by
  exact complete_list_segment_join _ _ _ 1600 1664 1728
    (by decide +kernel) (by decide +kernel) completeFactor000_segment25 completeFactor000_segment26

def completeFactor000Span27_29 : List Int :=
  completeFactor000Leaf27 ++ completeFactor000Leaf28

theorem completeFactor000Span27_29_query :
    (IntegerResidualData.h0FactorRows000.toList.drop 1728).take (1856-1728) = completeFactor000Span27_29 := by
  exact complete_list_segment_join _ _ _ 1728 1792 1856
    (by decide +kernel) (by decide +kernel) completeFactor000_segment27 completeFactor000_segment28

def completeFactor000Span25_29 : List Int :=
  completeFactor000Span25_27 ++ completeFactor000Span27_29

theorem completeFactor000Span25_29_query :
    (IntegerResidualData.h0FactorRows000.toList.drop 1600).take (1856-1600) = completeFactor000Span25_29 := by
  exact complete_list_segment_join _ _ _ 1600 1728 1856
    (by decide +kernel) (by decide +kernel) completeFactor000Span25_27_query completeFactor000Span27_29_query

def completeFactor000Span29_31 : List Int :=
  completeFactor000Leaf29 ++ completeFactor000Leaf30

theorem completeFactor000Span29_31_query :
    (IntegerResidualData.h0FactorRows000.toList.drop 1856).take (1984-1856) = completeFactor000Span29_31 := by
  exact complete_list_segment_join _ _ _ 1856 1920 1984
    (by decide +kernel) (by decide +kernel) completeFactor000_segment29 completeFactor000_segment30

def completeFactor000Span32_34 : List Int :=
  completeFactor000Leaf32 ++ completeFactor000Leaf33

theorem completeFactor000Span32_34_query :
    (IntegerResidualData.h0FactorRows000.toList.drop 2048).take (2144-2048) = completeFactor000Span32_34 := by
  exact complete_list_segment_join _ _ _ 2048 2112 2144
    (by decide +kernel) (by decide +kernel) completeFactor000_segment32 completeFactor000_segment33

def completeFactor000Span31_34 : List Int :=
  completeFactor000Leaf31 ++ completeFactor000Span32_34

theorem completeFactor000Span31_34_query :
    (IntegerResidualData.h0FactorRows000.toList.drop 1984).take (2144-1984) = completeFactor000Span31_34 := by
  exact complete_list_segment_join _ _ _ 1984 2048 2144
    (by decide +kernel) (by decide +kernel) completeFactor000_segment31 completeFactor000Span32_34_query

def completeFactor000Span29_34 : List Int :=
  completeFactor000Span29_31 ++ completeFactor000Span31_34

theorem completeFactor000Span29_34_query :
    (IntegerResidualData.h0FactorRows000.toList.drop 1856).take (2144-1856) = completeFactor000Span29_34 := by
  exact complete_list_segment_join _ _ _ 1856 1984 2144
    (by decide +kernel) (by decide +kernel) completeFactor000Span29_31_query completeFactor000Span31_34_query

def completeFactor000Span25_34 : List Int :=
  completeFactor000Span25_29 ++ completeFactor000Span29_34

theorem completeFactor000Span25_34_query :
    (IntegerResidualData.h0FactorRows000.toList.drop 1600).take (2144-1600) = completeFactor000Span25_34 := by
  exact complete_list_segment_join _ _ _ 1600 1856 2144
    (by decide +kernel) (by decide +kernel) completeFactor000Span25_29_query completeFactor000Span29_34_query

def completeFactor000Span17_34 : List Int :=
  completeFactor000Span17_25 ++ completeFactor000Span25_34

theorem completeFactor000Span17_34_query :
    (IntegerResidualData.h0FactorRows000.toList.drop 1088).take (2144-1088) = completeFactor000Span17_34 := by
  exact complete_list_segment_join _ _ _ 1088 1600 2144
    (by decide +kernel) (by decide +kernel) completeFactor000Span17_25_query completeFactor000Span25_34_query

def completeFactor000Span00_34 : List Int :=
  completeFactor000Span00_17 ++ completeFactor000Span17_34

theorem completeFactor000Span00_34_query :
    (IntegerResidualData.h0FactorRows000.toList.drop 0).take (2144-0) = completeFactor000Span00_34 := by
  exact complete_list_segment_join _ _ _ 0 1088 2144
    (by decide +kernel) (by decide +kernel) completeFactor000Span00_17_query completeFactor000Span17_34_query

theorem completeFactor000_actual_toList :
    IntegerResidualData.h0FactorRows000.toList = completeFactor000Span00_34 := by
  apply complete_list_segment_all _ _ 2144
  · change IntegerResidualData.h0FactorRows000.size = 2144
    exact h0Factor_rows000_size
  · exact completeFactor000Span00_34_query

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

/-! K0 actual-query pilot. All new K0 proof obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def completeFactor000Span00_02 : List Int :=
  completeFactor000Leaf00 ++ completeFactor000Leaf01

theorem completeFactor000Span00_02_query :
    (IntegerResidualData.k0FactorRows000.toList.drop 0).take (128-0) = completeFactor000Span00_02 := by
  exact H0Queries.complete_list_segment_join _ _ _ 0 64 128
    (by decide +kernel) (by decide +kernel) completeFactor000_segment00 completeFactor000_segment01

def completeFactor000Span02_04 : List Int :=
  completeFactor000Leaf02 ++ completeFactor000Leaf03

theorem completeFactor000Span02_04_query :
    (IntegerResidualData.k0FactorRows000.toList.drop 128).take (256-128) = completeFactor000Span02_04 := by
  exact H0Queries.complete_list_segment_join _ _ _ 128 192 256
    (by decide +kernel) (by decide +kernel) completeFactor000_segment02 completeFactor000_segment03

def completeFactor000Span00_04 : List Int :=
  completeFactor000Span00_02 ++ completeFactor000Span02_04

theorem completeFactor000Span00_04_query :
    (IntegerResidualData.k0FactorRows000.toList.drop 0).take (256-0) = completeFactor000Span00_04 := by
  exact H0Queries.complete_list_segment_join _ _ _ 0 128 256
    (by decide +kernel) (by decide +kernel) completeFactor000Span00_02_query completeFactor000Span02_04_query

def completeFactor000Span04_06 : List Int :=
  completeFactor000Leaf04 ++ completeFactor000Leaf05

theorem completeFactor000Span04_06_query :
    (IntegerResidualData.k0FactorRows000.toList.drop 256).take (384-256) = completeFactor000Span04_06 := by
  exact H0Queries.complete_list_segment_join _ _ _ 256 320 384
    (by decide +kernel) (by decide +kernel) completeFactor000_segment04 completeFactor000_segment05

def completeFactor000Span06_08 : List Int :=
  completeFactor000Leaf06 ++ completeFactor000Leaf07

theorem completeFactor000Span06_08_query :
    (IntegerResidualData.k0FactorRows000.toList.drop 384).take (512-384) = completeFactor000Span06_08 := by
  exact H0Queries.complete_list_segment_join _ _ _ 384 448 512
    (by decide +kernel) (by decide +kernel) completeFactor000_segment06 completeFactor000_segment07

def completeFactor000Span04_08 : List Int :=
  completeFactor000Span04_06 ++ completeFactor000Span06_08

theorem completeFactor000Span04_08_query :
    (IntegerResidualData.k0FactorRows000.toList.drop 256).take (512-256) = completeFactor000Span04_08 := by
  exact H0Queries.complete_list_segment_join _ _ _ 256 384 512
    (by decide +kernel) (by decide +kernel) completeFactor000Span04_06_query completeFactor000Span06_08_query

def completeFactor000Span00_08 : List Int :=
  completeFactor000Span00_04 ++ completeFactor000Span04_08

theorem completeFactor000Span00_08_query :
    (IntegerResidualData.k0FactorRows000.toList.drop 0).take (512-0) = completeFactor000Span00_08 := by
  exact H0Queries.complete_list_segment_join _ _ _ 0 256 512
    (by decide +kernel) (by decide +kernel) completeFactor000Span00_04_query completeFactor000Span04_08_query

def completeFactor000Span08_10 : List Int :=
  completeFactor000Leaf08 ++ completeFactor000Leaf09

theorem completeFactor000Span08_10_query :
    (IntegerResidualData.k0FactorRows000.toList.drop 512).take (640-512) = completeFactor000Span08_10 := by
  exact H0Queries.complete_list_segment_join _ _ _ 512 576 640
    (by decide +kernel) (by decide +kernel) completeFactor000_segment08 completeFactor000_segment09

def completeFactor000Span10_12 : List Int :=
  completeFactor000Leaf10 ++ completeFactor000Leaf11

theorem completeFactor000Span10_12_query :
    (IntegerResidualData.k0FactorRows000.toList.drop 640).take (768-640) = completeFactor000Span10_12 := by
  exact H0Queries.complete_list_segment_join _ _ _ 640 704 768
    (by decide +kernel) (by decide +kernel) completeFactor000_segment10 completeFactor000_segment11

def completeFactor000Span08_12 : List Int :=
  completeFactor000Span08_10 ++ completeFactor000Span10_12

theorem completeFactor000Span08_12_query :
    (IntegerResidualData.k0FactorRows000.toList.drop 512).take (768-512) = completeFactor000Span08_12 := by
  exact H0Queries.complete_list_segment_join _ _ _ 512 640 768
    (by decide +kernel) (by decide +kernel) completeFactor000Span08_10_query completeFactor000Span10_12_query

def completeFactor000Span12_14 : List Int :=
  completeFactor000Leaf12 ++ completeFactor000Leaf13

theorem completeFactor000Span12_14_query :
    (IntegerResidualData.k0FactorRows000.toList.drop 768).take (896-768) = completeFactor000Span12_14 := by
  exact H0Queries.complete_list_segment_join _ _ _ 768 832 896
    (by decide +kernel) (by decide +kernel) completeFactor000_segment12 completeFactor000_segment13

def completeFactor000Span15_17 : List Int :=
  completeFactor000Leaf15 ++ completeFactor000Leaf16

theorem completeFactor000Span15_17_query :
    (IntegerResidualData.k0FactorRows000.toList.drop 960).take (1088-960) = completeFactor000Span15_17 := by
  exact H0Queries.complete_list_segment_join _ _ _ 960 1024 1088
    (by decide +kernel) (by decide +kernel) completeFactor000_segment15 completeFactor000_segment16

def completeFactor000Span14_17 : List Int :=
  completeFactor000Leaf14 ++ completeFactor000Span15_17

theorem completeFactor000Span14_17_query :
    (IntegerResidualData.k0FactorRows000.toList.drop 896).take (1088-896) = completeFactor000Span14_17 := by
  exact H0Queries.complete_list_segment_join _ _ _ 896 960 1088
    (by decide +kernel) (by decide +kernel) completeFactor000_segment14 completeFactor000Span15_17_query

def completeFactor000Span12_17 : List Int :=
  completeFactor000Span12_14 ++ completeFactor000Span14_17

theorem completeFactor000Span12_17_query :
    (IntegerResidualData.k0FactorRows000.toList.drop 768).take (1088-768) = completeFactor000Span12_17 := by
  exact H0Queries.complete_list_segment_join _ _ _ 768 896 1088
    (by decide +kernel) (by decide +kernel) completeFactor000Span12_14_query completeFactor000Span14_17_query

def completeFactor000Span08_17 : List Int :=
  completeFactor000Span08_12 ++ completeFactor000Span12_17

theorem completeFactor000Span08_17_query :
    (IntegerResidualData.k0FactorRows000.toList.drop 512).take (1088-512) = completeFactor000Span08_17 := by
  exact H0Queries.complete_list_segment_join _ _ _ 512 768 1088
    (by decide +kernel) (by decide +kernel) completeFactor000Span08_12_query completeFactor000Span12_17_query

def completeFactor000Span00_17 : List Int :=
  completeFactor000Span00_08 ++ completeFactor000Span08_17

theorem completeFactor000Span00_17_query :
    (IntegerResidualData.k0FactorRows000.toList.drop 0).take (1088-0) = completeFactor000Span00_17 := by
  exact H0Queries.complete_list_segment_join _ _ _ 0 512 1088
    (by decide +kernel) (by decide +kernel) completeFactor000Span00_08_query completeFactor000Span08_17_query

def completeFactor000Span17_19 : List Int :=
  completeFactor000Leaf17 ++ completeFactor000Leaf18

theorem completeFactor000Span17_19_query :
    (IntegerResidualData.k0FactorRows000.toList.drop 1088).take (1216-1088) = completeFactor000Span17_19 := by
  exact H0Queries.complete_list_segment_join _ _ _ 1088 1152 1216
    (by decide +kernel) (by decide +kernel) completeFactor000_segment17 completeFactor000_segment18

def completeFactor000Span19_21 : List Int :=
  completeFactor000Leaf19 ++ completeFactor000Leaf20

theorem completeFactor000Span19_21_query :
    (IntegerResidualData.k0FactorRows000.toList.drop 1216).take (1344-1216) = completeFactor000Span19_21 := by
  exact H0Queries.complete_list_segment_join _ _ _ 1216 1280 1344
    (by decide +kernel) (by decide +kernel) completeFactor000_segment19 completeFactor000_segment20

def completeFactor000Span17_21 : List Int :=
  completeFactor000Span17_19 ++ completeFactor000Span19_21

theorem completeFactor000Span17_21_query :
    (IntegerResidualData.k0FactorRows000.toList.drop 1088).take (1344-1088) = completeFactor000Span17_21 := by
  exact H0Queries.complete_list_segment_join _ _ _ 1088 1216 1344
    (by decide +kernel) (by decide +kernel) completeFactor000Span17_19_query completeFactor000Span19_21_query

def completeFactor000Span21_23 : List Int :=
  completeFactor000Leaf21 ++ completeFactor000Leaf22

theorem completeFactor000Span21_23_query :
    (IntegerResidualData.k0FactorRows000.toList.drop 1344).take (1472-1344) = completeFactor000Span21_23 := by
  exact H0Queries.complete_list_segment_join _ _ _ 1344 1408 1472
    (by decide +kernel) (by decide +kernel) completeFactor000_segment21 completeFactor000_segment22

def completeFactor000Span23_25 : List Int :=
  completeFactor000Leaf23 ++ completeFactor000Leaf24

theorem completeFactor000Span23_25_query :
    (IntegerResidualData.k0FactorRows000.toList.drop 1472).take (1600-1472) = completeFactor000Span23_25 := by
  exact H0Queries.complete_list_segment_join _ _ _ 1472 1536 1600
    (by decide +kernel) (by decide +kernel) completeFactor000_segment23 completeFactor000_segment24

def completeFactor000Span21_25 : List Int :=
  completeFactor000Span21_23 ++ completeFactor000Span23_25

theorem completeFactor000Span21_25_query :
    (IntegerResidualData.k0FactorRows000.toList.drop 1344).take (1600-1344) = completeFactor000Span21_25 := by
  exact H0Queries.complete_list_segment_join _ _ _ 1344 1472 1600
    (by decide +kernel) (by decide +kernel) completeFactor000Span21_23_query completeFactor000Span23_25_query

def completeFactor000Span17_25 : List Int :=
  completeFactor000Span17_21 ++ completeFactor000Span21_25

theorem completeFactor000Span17_25_query :
    (IntegerResidualData.k0FactorRows000.toList.drop 1088).take (1600-1088) = completeFactor000Span17_25 := by
  exact H0Queries.complete_list_segment_join _ _ _ 1088 1344 1600
    (by decide +kernel) (by decide +kernel) completeFactor000Span17_21_query completeFactor000Span21_25_query

def completeFactor000Span25_27 : List Int :=
  completeFactor000Leaf25 ++ completeFactor000Leaf26

theorem completeFactor000Span25_27_query :
    (IntegerResidualData.k0FactorRows000.toList.drop 1600).take (1728-1600) = completeFactor000Span25_27 := by
  exact H0Queries.complete_list_segment_join _ _ _ 1600 1664 1728
    (by decide +kernel) (by decide +kernel) completeFactor000_segment25 completeFactor000_segment26

def completeFactor000Span27_29 : List Int :=
  completeFactor000Leaf27 ++ completeFactor000Leaf28

theorem completeFactor000Span27_29_query :
    (IntegerResidualData.k0FactorRows000.toList.drop 1728).take (1856-1728) = completeFactor000Span27_29 := by
  exact H0Queries.complete_list_segment_join _ _ _ 1728 1792 1856
    (by decide +kernel) (by decide +kernel) completeFactor000_segment27 completeFactor000_segment28

def completeFactor000Span25_29 : List Int :=
  completeFactor000Span25_27 ++ completeFactor000Span27_29

theorem completeFactor000Span25_29_query :
    (IntegerResidualData.k0FactorRows000.toList.drop 1600).take (1856-1600) = completeFactor000Span25_29 := by
  exact H0Queries.complete_list_segment_join _ _ _ 1600 1728 1856
    (by decide +kernel) (by decide +kernel) completeFactor000Span25_27_query completeFactor000Span27_29_query

def completeFactor000Span29_31 : List Int :=
  completeFactor000Leaf29 ++ completeFactor000Leaf30

theorem completeFactor000Span29_31_query :
    (IntegerResidualData.k0FactorRows000.toList.drop 1856).take (1984-1856) = completeFactor000Span29_31 := by
  exact H0Queries.complete_list_segment_join _ _ _ 1856 1920 1984
    (by decide +kernel) (by decide +kernel) completeFactor000_segment29 completeFactor000_segment30

def completeFactor000Span32_34 : List Int :=
  completeFactor000Leaf32 ++ completeFactor000Leaf33

theorem completeFactor000Span32_34_query :
    (IntegerResidualData.k0FactorRows000.toList.drop 2048).take (2144-2048) = completeFactor000Span32_34 := by
  exact H0Queries.complete_list_segment_join _ _ _ 2048 2112 2144
    (by decide +kernel) (by decide +kernel) completeFactor000_segment32 completeFactor000_segment33

def completeFactor000Span31_34 : List Int :=
  completeFactor000Leaf31 ++ completeFactor000Span32_34

theorem completeFactor000Span31_34_query :
    (IntegerResidualData.k0FactorRows000.toList.drop 1984).take (2144-1984) = completeFactor000Span31_34 := by
  exact H0Queries.complete_list_segment_join _ _ _ 1984 2048 2144
    (by decide +kernel) (by decide +kernel) completeFactor000_segment31 completeFactor000Span32_34_query

def completeFactor000Span29_34 : List Int :=
  completeFactor000Span29_31 ++ completeFactor000Span31_34

theorem completeFactor000Span29_34_query :
    (IntegerResidualData.k0FactorRows000.toList.drop 1856).take (2144-1856) = completeFactor000Span29_34 := by
  exact H0Queries.complete_list_segment_join _ _ _ 1856 1984 2144
    (by decide +kernel) (by decide +kernel) completeFactor000Span29_31_query completeFactor000Span31_34_query

def completeFactor000Span25_34 : List Int :=
  completeFactor000Span25_29 ++ completeFactor000Span29_34

theorem completeFactor000Span25_34_query :
    (IntegerResidualData.k0FactorRows000.toList.drop 1600).take (2144-1600) = completeFactor000Span25_34 := by
  exact H0Queries.complete_list_segment_join _ _ _ 1600 1856 2144
    (by decide +kernel) (by decide +kernel) completeFactor000Span25_29_query completeFactor000Span29_34_query

def completeFactor000Span17_34 : List Int :=
  completeFactor000Span17_25 ++ completeFactor000Span25_34

theorem completeFactor000Span17_34_query :
    (IntegerResidualData.k0FactorRows000.toList.drop 1088).take (2144-1088) = completeFactor000Span17_34 := by
  exact H0Queries.complete_list_segment_join _ _ _ 1088 1600 2144
    (by decide +kernel) (by decide +kernel) completeFactor000Span17_25_query completeFactor000Span25_34_query

def completeFactor000Span00_34 : List Int :=
  completeFactor000Span00_17 ++ completeFactor000Span17_34

theorem completeFactor000Span00_34_query :
    (IntegerResidualData.k0FactorRows000.toList.drop 0).take (2144-0) = completeFactor000Span00_34 := by
  exact H0Queries.complete_list_segment_join _ _ _ 0 1088 2144
    (by decide +kernel) (by decide +kernel) completeFactor000Span00_17_query completeFactor000Span17_34_query

theorem completeFactor000_actual_toList :
    IntegerResidualData.k0FactorRows000.toList = completeFactor000Span00_34 := by
  apply H0Queries.complete_list_segment_all _ _ 2144
  · change IntegerResidualData.k0FactorRows000.size = 2144
    exact k0Factor_rows000_size
  · exact completeFactor000Span00_34_query

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
