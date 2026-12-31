/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/WordMaskFacts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite masks000 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/WordMaskFacts.masks000
   digest: Exact masks000 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.WordMaskFacts

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries

theorem masks000 : wordMasks directData (0 : CoeffIndex) = (0,0) := by
  exact word_masks_of_tuple_query directData 0 0 0 (by decide +kernel)

theorem masks001 : wordMasks directData (1 : CoeffIndex) = (8,0) := by
  exact word_masks_of_tuple_query directData 1 8 0 (by decide +kernel)

theorem masks002 : wordMasks directData (2 : CoeffIndex) = (8,8) := by
  exact word_masks_of_tuple_query directData 2 8 8 (by decide +kernel)

theorem masks003 : wordMasks directData (3 : CoeffIndex) = (0,8) := by
  exact word_masks_of_tuple_query directData 3 0 8 (by decide +kernel)

theorem masks004 : wordMasks directData (4 : CoeffIndex) = (4,0) := by
  exact word_masks_of_tuple_query directData 4 4 0 (by decide +kernel)

theorem masks005 : wordMasks directData (5 : CoeffIndex) = (12,0) := by
  exact word_masks_of_tuple_query directData 5 12 0 (by decide +kernel)

theorem masks006 : wordMasks directData (6 : CoeffIndex) = (12,8) := by
  exact word_masks_of_tuple_query directData 6 12 8 (by decide +kernel)

theorem masks007 : wordMasks directData (7 : CoeffIndex) = (4,8) := by
  exact word_masks_of_tuple_query directData 7 4 8 (by decide +kernel)

theorem masks008 : wordMasks directData (8 : CoeffIndex) = (4,4) := by
  exact word_masks_of_tuple_query directData 8 4 4 (by decide +kernel)

theorem masks009 : wordMasks directData (9 : CoeffIndex) = (12,4) := by
  exact word_masks_of_tuple_query directData 9 12 4 (by decide +kernel)

theorem masks010 : wordMasks directData (10 : CoeffIndex) = (12,12) := by
  exact word_masks_of_tuple_query directData 10 12 12 (by decide +kernel)

theorem masks011 : wordMasks directData (11 : CoeffIndex) = (4,12) := by
  exact word_masks_of_tuple_query directData 11 4 12 (by decide +kernel)

theorem masks012 : wordMasks directData (12 : CoeffIndex) = (0,4) := by
  exact word_masks_of_tuple_query directData 12 0 4 (by decide +kernel)

theorem masks013 : wordMasks directData (13 : CoeffIndex) = (8,4) := by
  exact word_masks_of_tuple_query directData 13 8 4 (by decide +kernel)

theorem masks014 : wordMasks directData (14 : CoeffIndex) = (8,12) := by
  exact word_masks_of_tuple_query directData 14 8 12 (by decide +kernel)

theorem masks015 : wordMasks directData (15 : CoeffIndex) = (0,12) := by
  exact word_masks_of_tuple_query directData 15 0 12 (by decide +kernel)

theorem masks016 : wordMasks directData (16 : CoeffIndex) = (2,0) := by
  exact word_masks_of_tuple_query directData 16 2 0 (by decide +kernel)

theorem masks017 : wordMasks directData (17 : CoeffIndex) = (10,0) := by
  exact word_masks_of_tuple_query directData 17 10 0 (by decide +kernel)

theorem masks018 : wordMasks directData (18 : CoeffIndex) = (10,8) := by
  exact word_masks_of_tuple_query directData 18 10 8 (by decide +kernel)

theorem masks019 : wordMasks directData (19 : CoeffIndex) = (2,8) := by
  exact word_masks_of_tuple_query directData 19 2 8 (by decide +kernel)

theorem masks020 : wordMasks directData (20 : CoeffIndex) = (6,0) := by
  exact word_masks_of_tuple_query directData 20 6 0 (by decide +kernel)

theorem masks021 : wordMasks directData (21 : CoeffIndex) = (6,4) := by
  exact word_masks_of_tuple_query directData 21 6 4 (by decide +kernel)

theorem masks022 : wordMasks directData (22 : CoeffIndex) = (2,4) := by
  exact word_masks_of_tuple_query directData 22 2 4 (by decide +kernel)

theorem masks023 : wordMasks directData (23 : CoeffIndex) = (2,2) := by
  exact word_masks_of_tuple_query directData 23 2 2 (by decide +kernel)

theorem masks024 : wordMasks directData (24 : CoeffIndex) = (10,2) := by
  exact word_masks_of_tuple_query directData 24 10 2 (by decide +kernel)

theorem masks025 : wordMasks directData (25 : CoeffIndex) = (10,10) := by
  exact word_masks_of_tuple_query directData 25 10 10 (by decide +kernel)

theorem masks026 : wordMasks directData (26 : CoeffIndex) = (2,10) := by
  exact word_masks_of_tuple_query directData 26 2 10 (by decide +kernel)

theorem masks027 : wordMasks directData (27 : CoeffIndex) = (6,2) := by
  exact word_masks_of_tuple_query directData 27 6 2 (by decide +kernel)

theorem masks028 : wordMasks directData (28 : CoeffIndex) = (6,6) := by
  exact word_masks_of_tuple_query directData 28 6 6 (by decide +kernel)

theorem masks029 : wordMasks directData (29 : CoeffIndex) = (2,6) := by
  exact word_masks_of_tuple_query directData 29 2 6 (by decide +kernel)

theorem masks030 : wordMasks directData (30 : CoeffIndex) = (0,2) := by
  exact word_masks_of_tuple_query directData 30 0 2 (by decide +kernel)

theorem masks031 : wordMasks directData (31 : CoeffIndex) = (8,2) := by
  exact word_masks_of_tuple_query directData 31 8 2 (by decide +kernel)

theorem masks032 : wordMasks directData (32 : CoeffIndex) = (8,10) := by
  exact word_masks_of_tuple_query directData 32 8 10 (by decide +kernel)

theorem masks033 : wordMasks directData (33 : CoeffIndex) = (0,10) := by
  exact word_masks_of_tuple_query directData 33 0 10 (by decide +kernel)

theorem masks034 : wordMasks directData (34 : CoeffIndex) = (4,2) := by
  exact word_masks_of_tuple_query directData 34 4 2 (by decide +kernel)

theorem masks035 : wordMasks directData (35 : CoeffIndex) = (4,6) := by
  exact word_masks_of_tuple_query directData 35 4 6 (by decide +kernel)

theorem masks036 : wordMasks directData (36 : CoeffIndex) = (0,6) := by
  exact word_masks_of_tuple_query directData 36 0 6 (by decide +kernel)

theorem masks037 : wordMasks directData (37 : CoeffIndex) = (1,0) := by
  exact word_masks_of_tuple_query directData 37 1 0 (by decide +kernel)

theorem masks038 : wordMasks directData (38 : CoeffIndex) = (9,0) := by
  exact word_masks_of_tuple_query directData 38 9 0 (by decide +kernel)

theorem masks039 : wordMasks directData (39 : CoeffIndex) = (9,8) := by
  exact word_masks_of_tuple_query directData 39 9 8 (by decide +kernel)

theorem masks040 : wordMasks directData (40 : CoeffIndex) = (1,8) := by
  exact word_masks_of_tuple_query directData 40 1 8 (by decide +kernel)

theorem masks041 : wordMasks directData (41 : CoeffIndex) = (5,0) := by
  exact word_masks_of_tuple_query directData 41 5 0 (by decide +kernel)

theorem masks042 : wordMasks directData (42 : CoeffIndex) = (5,4) := by
  exact word_masks_of_tuple_query directData 42 5 4 (by decide +kernel)

theorem masks043 : wordMasks directData (43 : CoeffIndex) = (1,4) := by
  exact word_masks_of_tuple_query directData 43 1 4 (by decide +kernel)

theorem masks044 : wordMasks directData (44 : CoeffIndex) = (3,0) := by
  exact word_masks_of_tuple_query directData 44 3 0 (by decide +kernel)

theorem masks045 : wordMasks directData (45 : CoeffIndex) = (3,2) := by
  exact word_masks_of_tuple_query directData 45 3 2 (by decide +kernel)

theorem masks046 : wordMasks directData (46 : CoeffIndex) = (1,2) := by
  exact word_masks_of_tuple_query directData 46 1 2 (by decide +kernel)

theorem masks047 : wordMasks directData (47 : CoeffIndex) = (1,1) := by
  exact word_masks_of_tuple_query directData 47 1 1 (by decide +kernel)

theorem masks048 : wordMasks directData (48 : CoeffIndex) = (9,1) := by
  exact word_masks_of_tuple_query directData 48 9 1 (by decide +kernel)

theorem masks049 : wordMasks directData (49 : CoeffIndex) = (9,9) := by
  exact word_masks_of_tuple_query directData 49 9 9 (by decide +kernel)

theorem masks050 : wordMasks directData (50 : CoeffIndex) = (1,9) := by
  exact word_masks_of_tuple_query directData 50 1 9 (by decide +kernel)

theorem masks051 : wordMasks directData (51 : CoeffIndex) = (5,1) := by
  exact word_masks_of_tuple_query directData 51 5 1 (by decide +kernel)

theorem masks052 : wordMasks directData (52 : CoeffIndex) = (5,5) := by
  exact word_masks_of_tuple_query directData 52 5 5 (by decide +kernel)

theorem masks053 : wordMasks directData (53 : CoeffIndex) = (1,5) := by
  exact word_masks_of_tuple_query directData 53 1 5 (by decide +kernel)

theorem masks054 : wordMasks directData (54 : CoeffIndex) = (3,1) := by
  exact word_masks_of_tuple_query directData 54 3 1 (by decide +kernel)

theorem masks055 : wordMasks directData (55 : CoeffIndex) = (3,3) := by
  exact word_masks_of_tuple_query directData 55 3 3 (by decide +kernel)

theorem masks056 : wordMasks directData (56 : CoeffIndex) = (1,3) := by
  exact word_masks_of_tuple_query directData 56 1 3 (by decide +kernel)

theorem masks057 : wordMasks directData (57 : CoeffIndex) = (0,1) := by
  exact word_masks_of_tuple_query directData 57 0 1 (by decide +kernel)

theorem masks058 : wordMasks directData (58 : CoeffIndex) = (8,1) := by
  exact word_masks_of_tuple_query directData 58 8 1 (by decide +kernel)

theorem masks059 : wordMasks directData (59 : CoeffIndex) = (8,9) := by
  exact word_masks_of_tuple_query directData 59 8 9 (by decide +kernel)

theorem masks060 : wordMasks directData (60 : CoeffIndex) = (0,9) := by
  exact word_masks_of_tuple_query directData 60 0 9 (by decide +kernel)

theorem masks061 : wordMasks directData (61 : CoeffIndex) = (4,1) := by
  exact word_masks_of_tuple_query directData 61 4 1 (by decide +kernel)

theorem masks062 : wordMasks directData (62 : CoeffIndex) = (4,5) := by
  exact word_masks_of_tuple_query directData 62 4 5 (by decide +kernel)

theorem masks063 : wordMasks directData (63 : CoeffIndex) = (0,5) := by
  exact word_masks_of_tuple_query directData 63 0 5 (by decide +kernel)

theorem masks064 : wordMasks directData (64 : CoeffIndex) = (2,1) := by
  exact word_masks_of_tuple_query directData 64 2 1 (by decide +kernel)

theorem masks065 : wordMasks directData (65 : CoeffIndex) = (2,3) := by
  exact word_masks_of_tuple_query directData 65 2 3 (by decide +kernel)

theorem masks066 : wordMasks directData (66 : CoeffIndex) = (0,3) := by
  exact word_masks_of_tuple_query directData 66 0 3 (by decide +kernel)

end PauliDirectGramDraft.FiniteBlockCertificates.WordMaskFacts
