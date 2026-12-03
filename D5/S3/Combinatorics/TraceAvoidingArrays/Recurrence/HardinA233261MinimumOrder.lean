/- GID: D5/S3/Combinatorics/TraceAvoidingArrays/Recurrence/HardinA233261MinimumOrder
   generality: I
   mirror-B: D5/B/S3/Combinatorics/TraceAvoidingArrays/Recurrence/HardinA233261MinimumOrder
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Combinatorics/TraceAvoidingArrays/Recurrence/HardinA233261MinimumOrder.a233261_least_eventual_order; premises=D5/S3/Combinatorics/TraceAvoidingArrays/Recurrence/HardinA233261MinimumOrder.hankel_det_ne_zero_on_tail
   digest: The literal A233261 sequence has least eventual recurrence order ten. -/

import D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.HardinA233261Literal
import D5.S3.Combinatorics.TraceAvoidingArrays.HardinA233159RowCertificate
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Every ten-column Hankel block on the recurrence tail has independent columns. -/

namespace D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.HardinA233261MinimumOrder

open _root_.D5.S3.Combinatorics.TraceAvoidingArrays.HardinA233155ColumnTransfer
  (properEquiv count_transfer)
open _root_.D5.S3.Combinatorics.TraceAvoidingArrays.HardinA233159Rows
  (U6 classify quotient successors weights)
open _root_.D5.S3.Combinatorics.TraceAvoidingArrays.HardinA233159RowCertificate
  (quotient_certificate)
open _root_.D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.HardinA233261Literal
  (a L counting_bridge result)
open scoped BigOperators

attribute [local irreducible] a

private theorem labelled_count (n : ℕ) : U6 n = L n := by
  classical
  rw [U6, HardinA233155RowTransfer.T, L, ← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_congr (properEquiv 6 n)

private theorem labelled_transfer (n : ℕ) :
    (L (n + 2) : ℤ) = dotProduct weights
      ((quotient ^ (n + 1)).mulVec (1 : Fin 122 → ℤ)) := by
  rw [← labelled_count]
  exact count_transfer 6 122 classify quotient weights quotient_certificate.1
    quotient_certificate.2.1 n

-- Entry (k, i) is the number of k-step continuations from class i modulo 101.
private def continuationTable : Array (Array ℕ) := #[
  #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1],
  #[64, 32, 16, 32, 16, 16, 8, 8, 16, 32, 16, 8, 8, 16, 16, 8, 8, 4, 8, 4,
    4, 4, 8, 16, 8, 8, 16, 32, 16, 8, 8, 16, 8, 4, 4, 4, 8, 4, 8, 8,
    16, 16, 8, 8, 4, 8, 4, 4, 4, 8, 4, 2, 2, 4, 8, 4, 2, 2, 4, 4,
    2, 2, 2, 4, 2, 4, 4, 8, 16, 8, 8, 4, 8, 4, 4, 4, 8, 16, 8, 8,
    16, 32, 16, 8, 8, 16, 8, 4, 4, 4, 8, 4, 8, 8, 16, 8, 4, 4, 2, 4,
    2, 2, 2, 4, 4, 2, 2, 4, 8, 4, 2, 2, 4, 8, 4, 4, 4, 8, 4, 8,
    8, 16],
  #[63, 82, 21, 82, 61, 21, 14, 7, 68, 82, 14, 54, 7, 61, 21, 79, 43, 43, 14, 72,
    72, 36, 7, 68, 79, 90, 50, 82, 32, 72, 43, 14, 54, 18, 36, 36, 7, 72, 72, 90,
    61, 21, 67, 55, 19, 79, 60, 96, 48, 43, 43, 96, 48, 19, 14, 96, 24, 48, 72, 72,
    24, 48, 12, 36, 24, 60, 48, 7, 68, 49, 19, 19, 79, 60, 60, 30, 90, 50, 67, 84,
    44, 82, 38, 78, 55, 32, 72, 24, 48, 48, 43, 96, 96, 19, 14, 54, 24, 30, 12, 18,
    6, 24, 12, 36, 36, 24, 12, 48, 7, 60, 24, 48, 72, 72, 24, 48, 30, 90, 60, 78,
    84, 61],
  #[37, 13, 83, 100, 97, 47, 51, 69, 42, 100, 16, 28, 98, 25, 83, 28, 56, 69, 51, 51,
    65, 33, 98, 42, 28, 65, 80, 13, 86, 90, 56, 16, 28, 96, 33, 76, 69, 51, 90, 65,
    97, 61, 92, 35, 43, 88, 85, 80, 100, 32, 46, 44, 42, 72, 29, 37, 14, 49, 63, 77,
    57, 13, 72, 21, 50, 74, 17, 98, 27, 54, 82, 19, 30, 80, 15, 62, 77, 35, 46, 94,
    76, 69, 38, 3, 37, 65, 49, 67, 83, 90, 17, 32, 35, 89, 73, 100, 73, 92, 84, 7,
    24, 38, 19, 93, 35, 16, 19, 19, 54, 57, 9, 25, 5, 85, 91, 77, 81, 55, 86, 51,
    89, 53],
  #[63, 87, 68, 24, 95, 98, 49, 0, 34, 99, 19, 83, 32, 4, 21, 80, 46, 94, 38, 63,
    21, 91, 36, 77, 76, 6, 65, 95, 0, 47, 34, 7, 7, 54, 51, 41, 42, 1, 36, 88,
    32, 59, 8, 9, 60, 30, 25, 33, 58, 6, 31, 50, 96, 65, 69, 10, 53, 41, 37, 62,
    6, 99, 23, 46, 61, 36, 91, 49, 34, 49, 55, 45, 12, 67, 11, 45, 21, 35, 92, 94,
    26, 82, 61, 1, 77, 90, 84, 38, 21, 34, 86, 4, 65, 86, 65, 84, 46, 52, 91, 62,
    31, 3, 35, 81, 100, 81, 38, 36, 53, 15, 68, 44, 7, 1, 90, 1, 82, 47, 16, 92,
    57, 36],
  #[95, 85, 27, 38, 92, 38, 52, 83, 46, 8, 77, 36, 85, 55, 89, 66, 51, 56, 47, 8,
    14, 52, 73, 63, 58, 8, 36, 76, 49, 51, 32, 49, 5, 53, 54, 10, 65, 21, 40, 48,
    43, 58, 95, 29, 49, 63, 44, 91, 40, 88, 40, 49, 18, 46, 17, 35, 87, 32, 53, 10,
    83, 95, 61, 25, 19, 41, 21, 97, 67, 80, 37, 16, 96, 73, 16, 55, 98, 89, 98, 73,
    3, 98, 82, 19, 30, 50, 58, 82, 69, 10, 43, 36, 40, 67, 42, 47, 19, 7, 35, 81,
    93, 27, 28, 55, 20, 83, 66, 16, 72, 20, 91, 7, 7, 62, 11, 42, 65, 0, 9, 20,
    42, 18],
  #[52, 8, 56, 67, 27, 21, 67, 66, 80, 12, 88, 72, 89, 31, 27, 44, 77, 79, 0, 98,
    100, 42, 39, 42, 1, 99, 11, 89, 76, 0, 32, 75, 21, 30, 44, 35, 100, 62, 19, 27,
    55, 72, 7, 92, 32, 68, 53, 65, 90, 27, 43, 79, 29, 99, 86, 13, 91, 54, 23, 31,
    71, 24, 58, 41, 91, 86, 82, 80, 90, 42, 57, 65, 5, 35, 91, 76, 84, 47, 29, 31,
    14, 26, 95, 97, 27, 20, 48, 97, 99, 31, 16, 2, 31, 38, 23, 76, 38, 42, 54, 81,
    73, 38, 65, 69, 16, 46, 52, 64, 42, 46, 69, 0, 58, 48, 11, 68, 46, 75, 70, 85,
    4, 17],
  #[92, 75, 52, 22, 53, 15, 5, 30, 44, 88, 86, 95, 98, 46, 75, 5, 15, 100, 48, 9,
    22, 61, 37, 3, 37, 18, 100, 3, 49, 79, 72, 2, 85, 3, 99, 60, 6, 65, 19, 87,
    50, 50, 89, 53, 30, 22, 74, 91, 77, 88, 82, 60, 94, 46, 60, 93, 2, 92, 18, 42,
    40, 64, 51, 38, 82, 33, 48, 11, 32, 25, 69, 22, 59, 13, 56, 0, 9, 95, 39, 48,
    45, 46, 30, 5, 13, 28, 37, 95, 42, 17, 57, 84, 17, 19, 56, 39, 72, 54, 17, 47,
    53, 1, 20, 65, 19, 31, 59, 23, 15, 60, 16, 40, 67, 15, 2, 82, 45, 82, 7, 97,
    11, 54],
  #[1, 86, 67, 46, 16, 93, 95, 32, 60, 78, 22, 46, 85, 94, 49, 57, 89, 56, 55, 7,
    88, 49, 80, 97, 95, 91, 47, 19, 92, 68, 72, 36, 24, 87, 28, 47, 95, 1, 76, 16,
    34, 57, 20, 55, 45, 87, 72, 33, 20, 40, 39, 66, 75, 10, 90, 47, 40, 31, 15, 42,
    21, 52, 88, 51, 36, 68, 49, 31, 17, 29, 69, 68, 28, 70, 75, 28, 93, 30, 39, 44,
    38, 51, 48, 73, 28, 16, 1, 18, 10, 63, 65, 27, 54, 31, 61, 3, 27, 49, 93, 74,
    100, 50, 26, 53, 65, 57, 9, 42, 60, 47, 33, 91, 16, 97, 48, 39, 19, 10, 50, 37,
    27, 63],
  #[97, 35, 2, 52, 53, 17, 5, 79, 70, 81, 13, 5, 76, 27, 18, 5, 19, 75, 40, 50,
    83, 59, 28, 80, 96, 36, 78, 76, 82, 4, 83, 52, 56, 83, 1, 15, 4, 9, 86, 74,
    49, 92, 33, 32, 92, 1, 90, 2, 42, 94, 99, 87, 62, 10, 21, 61, 39, 37, 77, 56,
    87, 10, 10, 61, 50, 6, 12, 62, 96, 49, 100, 98, 5, 19, 35, 77, 42, 36, 13, 69,
    15, 99, 20, 85, 90, 16, 86, 29, 41, 60, 12, 8, 14, 21, 86, 88, 74, 68, 52, 96,
    73, 100, 29, 49, 52, 46, 20, 59, 98, 96, 89, 89, 42, 59, 63, 81, 47, 79, 4, 50,
    45, 85],
  #[13, 13, 67, 21, 45, 89, 28, 13, 47, 80, 94, 54, 45, 94, 63, 68, 96, 44, 7, 4,
    94, 50, 66, 45, 64, 66, 42, 0, 5, 22, 37, 83, 98, 5, 77, 40, 38, 91, 71, 78,
    100, 19, 78, 43, 54, 31, 91, 2, 88, 86, 85, 31, 4, 26, 56, 98, 32, 50, 96, 27,
    15, 57, 38, 91, 22, 72, 90, 25, 6, 92, 5, 54, 0, 95, 17, 2, 79, 19, 21, 43,
    58, 57, 56, 2, 46, 2, 15, 52, 28, 19, 89, 75, 89, 56, 74, 75, 82, 6, 55, 7,
    68, 34, 25, 11, 71, 44, 18, 99, 7, 42, 0, 13, 23, 98, 35, 35, 76, 14, 10, 63,
    65, 82],
  #[29, 49, 11, 74, 14, 97, 4, 58, 4, 61, 63, 43, 27, 83, 59, 33, 10, 40, 73, 70,
    23, 27, 16, 1, 16, 30, 9, 89, 86, 49, 42, 13, 60, 77, 57, 100, 19, 49, 61, 0,
    28, 85, 95, 54, 56, 29, 81, 68, 51, 34, 13, 26, 66, 27, 55, 38, 47, 26, 10, 50,
    10, 5, 2, 43, 77, 19, 74, 28, 83, 65, 24, 88, 94, 87, 22, 75, 36, 84, 49, 33,
    16, 65, 33, 82, 63, 91, 47, 69, 5, 72, 3, 17, 39, 40, 79, 0, 88, 82, 81, 17,
    75, 44, 90, 70, 6, 98, 81, 73, 4, 6, 4, 14, 60, 80, 99, 75, 50, 73, 61, 32,
    15, 4],
  #[27, 70, 16, 7, 38, 50, 86, 43, 38, 76, 33, 20, 57, 24, 65, 7, 32, 58, 11, 59,
    11, 35, 96, 60, 76, 32, 83, 65, 12, 79, 99, 17, 89, 27, 9, 53, 66, 9, 14, 93,
    6, 43, 30, 25, 69, 69, 30, 62, 87, 60, 62, 78, 88, 31, 26, 10, 25, 65, 32, 14,
    31, 74, 36, 4, 28, 15, 50, 23, 66, 69, 96, 15, 24, 97, 11, 70, 52, 71, 94, 24,
    68, 64, 2, 14, 23, 37, 73, 51, 46, 47, 26, 71, 38, 70, 10, 84, 65, 78, 82, 85,
    92, 36, 22, 52, 64, 47, 10, 22, 39, 77, 72, 81, 50, 58, 93, 37, 2, 92, 7, 88,
    53, 22],
  #[15, 63, 20, 68, 87, 3, 5, 28, 73, 43, 84, 21, 28, 75, 33, 74, 7, 27, 44, 96,
    47, 65, 11, 86, 48, 42, 32, 4, 26, 11, 13, 48, 30, 91, 59, 85, 54, 86, 12, 12,
    14, 88, 76, 99, 68, 21, 75, 60, 39, 80, 19, 97, 45, 89, 67, 53, 44, 13, 89, 82,
    92, 77, 15, 17, 99, 65, 15, 64, 80, 5, 71, 64, 28, 43, 51, 84, 93, 32, 74, 41,
    46, 58, 17, 46, 47, 36, 83, 38, 78, 86, 76, 42, 13, 68, 64, 51, 98, 48, 61, 13,
    76, 9, 94, 73, 23, 34, 21, 55, 67, 86, 51, 31, 25, 69, 73, 54, 68, 65, 81, 28,
    57, 17],
  #[70, 51, 38, 72, 89, 92, 67, 48, 80, 55, 17, 67, 100, 71, 71, 53, 1, 81, 21, 35,
    100, 71, 20, 47, 9, 45, 91, 61, 25, 14, 55, 20, 35, 8, 24, 59, 87, 75, 73, 12,
    0, 32, 75, 48, 84, 62, 29, 51, 54, 18, 65, 78, 54, 8, 88, 80, 96, 15, 28, 69,
    27, 30, 20, 14, 26, 74, 85, 55, 97, 43, 76, 63, 15, 49, 43, 27, 21, 78, 30, 22,
    45, 35, 6, 67, 8, 95, 50, 40, 57, 100, 77, 4, 42, 37, 59, 46, 89, 39, 99, 21,
    89, 45, 32, 18, 93, 85, 76, 22, 84, 45, 82, 3, 57, 2, 61, 4, 16, 86, 26, 78,
    16, 29],
  #[78, 20, 46, 53, 22, 72, 25, 40, 9, 43, 7, 2, 69, 56, 22, 63, 1, 100, 72, 20,
    73, 85, 76, 87, 11, 16, 82, 10, 76, 22, 24, 18, 84, 52, 97, 93, 62, 92, 2, 90,
    91, 50, 21, 72, 43, 19, 50, 85, 71, 0, 29, 20, 60, 59, 20, 31, 37, 34, 41, 6,
    92, 86, 43, 31, 12, 96, 6, 32, 94, 60, 41, 100, 80, 50, 62, 71, 19, 1, 88, 69,
    89, 39, 32, 54, 59, 52, 37, 32, 7, 91, 93, 26, 67, 50, 50, 59, 97, 95, 85, 53,
    9, 6, 1, 56, 35, 39, 48, 71, 2, 4, 61, 80, 43, 18, 52, 40, 67, 68, 69, 4,
    61, 61],
  #[79, 63, 52, 90, 73, 30, 74, 14, 29, 21, 85, 34, 57, 85, 89, 7, 27, 24, 76, 80,
    4, 47, 88, 26, 58, 86, 48, 67, 89, 35, 63, 82, 63, 97, 32, 36, 45, 50, 56, 22,
    95, 86, 33, 0, 82, 66, 34, 43, 98, 0, 96, 98, 75, 8, 43, 24, 58, 52, 74, 89,
    2, 86, 35, 72, 80, 45, 32, 59, 66, 76, 32, 18, 27, 43, 79, 31, 54, 85, 4, 94,
    45, 90, 18, 80, 48, 5, 31, 3, 79, 72, 3, 56, 53, 54, 56, 36, 24, 78, 53, 92,
    62, 65, 34, 57, 14, 53, 90, 3, 46, 100, 5, 27, 81, 82, 38, 20, 52, 61, 77, 89,
    15, 82],
  #[78, 56, 42, 38, 25, 65, 88, 49, 95, 73, 11, 16, 78, 47, 41, 61, 41, 75, 41, 46,
    91, 2, 75, 24, 88, 76, 79, 36, 22, 87, 69, 31, 47, 11, 29, 23, 30, 24, 44, 81,
    12, 25, 10, 76, 36, 88, 96, 64, 34, 44, 82, 41, 62, 85, 34, 67, 18, 50, 46, 98,
    11, 55, 59, 44, 16, 95, 66, 8, 38, 93, 54, 26, 46, 61, 53, 24, 87, 44, 95, 77,
    39, 39, 17, 49, 48, 95, 61, 93, 25, 89, 19, 62, 58, 2, 35, 4, 79, 87, 13, 3,
    53, 70, 12, 33, 29, 41, 85, 75, 7, 77, 85, 34, 60, 88, 53, 5, 81, 37, 52, 47,
    69, 11],
  #[67, 12, 74, 50, 11, 9, 46, 64, 39, 6, 3, 75, 98, 48, 46, 7, 57, 10, 9, 5,
    97, 73, 37, 23, 73, 72, 8, 28, 25, 72, 97, 91, 29, 13, 83, 16, 93, 15, 95, 91,
    44, 71, 26, 90, 34, 58, 39, 81, 80, 64, 12, 33, 63, 46, 30, 46, 63, 67, 7, 25,
    100, 58, 58, 31, 93, 67, 73, 2, 91, 89, 97, 33, 70, 45, 69, 65, 40, 95, 99, 26,
    80, 84, 33, 86, 76, 56, 8, 10, 29, 19, 40, 13, 7, 51, 16, 42, 22, 24, 91, 99,
    56, 58, 17, 68, 30, 30, 10, 11, 16, 62, 43, 78, 98, 27, 93, 16, 33, 66, 39, 36,
    83, 58],
  #[88, 23, 23, 20, 9, 74, 6, 71, 35, 99, 49, 70, 13, 59, 35, 81, 76, 41, 48, 1,
    23, 26, 48, 77, 24, 29, 93, 63, 32, 20, 87, 88, 0, 96, 100, 93, 75, 46, 82, 68,
    5, 2, 47, 36, 31, 36, 70, 81, 84, 93, 1, 79, 61, 51, 0, 70, 22, 45, 54, 31,
    95, 53, 42, 49, 34, 44, 100, 80, 54, 71, 87, 38, 89, 57, 13, 10, 51, 33, 5, 16,
    87, 44, 37, 94, 18, 88, 8, 60, 0, 14, 86, 69, 63, 65, 45, 26, 83, 24, 66, 52,
    54, 94, 99, 44, 95, 79, 4, 6, 35, 30, 41, 63, 47, 96, 37, 6, 60, 41, 94, 97,
    46, 61],
  #[67, 73, 65, 84, 28, 90, 22, 88, 77, 88, 9, 81, 37, 79, 82, 79, 64, 40, 38, 9,
    57, 89, 21, 13, 70, 49, 38, 83, 49, 34, 2, 58, 10, 0, 22, 5, 95, 51, 33, 69,
    3, 22, 69, 18, 25, 33, 2, 88, 35, 86, 53, 10, 29, 54, 65, 76, 28, 33, 18, 55,
    5, 95, 96, 86, 73, 21, 94, 60, 81, 27, 29, 48, 68, 34, 56, 18, 79, 46, 98, 38,
    56, 84, 17, 91, 68, 38, 0, 63, 82, 54, 22, 75, 81, 50, 7, 44, 40, 48, 50, 25,
    5, 57, 0, 40, 3, 24, 61, 89, 17, 25, 81, 30, 86, 73, 100, 15, 47, 81, 45, 31,
    70, 61],
  #[60, 94, 35, 59, 59, 17, 9, 91, 98, 65, 21, 11, 72, 57, 64, 16, 100, 78, 92, 39,
    71, 55, 54, 21, 40, 67, 67, 68, 56, 84, 70, 48, 25, 40, 63, 89, 57, 22, 82, 89,
    72, 100, 21, 85, 99, 8, 20, 84, 50, 1, 87, 39, 11, 15, 61, 7, 59, 64, 11, 2,
    62, 31, 10, 68, 72, 19, 27, 6, 1, 65, 80, 79, 34, 46, 44, 39, 21, 63, 96, 36,
    34, 30, 60, 23, 40, 97, 36, 73, 28, 45, 84, 31, 42, 33, 64, 66, 55, 70, 92, 58,
    30, 92, 27, 55, 43, 7, 97, 93, 3, 1, 28, 39, 5, 47, 34, 87, 47, 13, 42, 72,
    46, 69],
  #[97, 86, 51, 63, 21, 87, 48, 30, 12, 70, 93, 17, 42, 93, 31, 28, 81, 16, 71, 36,
    27, 27, 58, 98, 25, 62, 55, 25, 51, 87, 5, 94, 8, 52, 95, 47, 63, 63, 84, 74,
    30, 75, 9, 55, 32, 32, 25, 96, 99, 53, 46, 53, 17, 60, 33, 2, 68, 62, 13, 95,
    88, 23, 65, 40, 60, 79, 84, 78, 58, 43, 86, 36, 72, 45, 87, 45, 85, 44, 17, 35,
    68, 99, 18, 87, 34, 19, 8, 73, 56, 86, 15, 12, 7, 70, 12, 53, 0, 96, 35, 69,
    88, 40, 60, 69, 45, 66, 60, 79, 99, 69, 19, 64, 25, 41, 89, 10, 37, 66, 94, 97,
    46, 51],
  #[48, 27, 41, 24, 20, 68, 1, 77, 15, 35, 72, 53, 21, 52, 42, 29, 66, 47, 63, 89,
    82, 38, 8, 1, 22, 50, 10, 40, 40, 98, 38, 48, 71, 15, 51, 61, 56, 22, 74, 12,
    54, 55, 67, 26, 40, 90, 68, 61, 89, 69, 95, 82, 84, 98, 9, 45, 9, 82, 96, 1,
    59, 76, 60, 15, 3, 89, 93, 1, 58, 62, 56, 10, 41, 40, 37, 13, 55, 79, 23, 47,
    79, 24, 49, 74, 18, 46, 98, 40, 85, 37, 27, 92, 16, 54, 78, 53, 82, 24, 48, 56,
    56, 47, 2, 55, 13, 0, 29, 21, 33, 32, 5, 66, 69, 80, 9, 78, 83, 12, 83, 14,
    44, 86],
  #[22, 12, 92, 56, 85, 64, 6, 76, 29, 22, 83, 0, 35, 11, 29, 71, 88, 77, 75, 63,
    69, 72, 83, 4, 82, 56, 89, 13, 64, 74, 59, 73, 85, 97, 42, 45, 96, 79, 94, 51,
    40, 8, 76, 80, 45, 35, 90, 100, 49, 43, 39, 75, 44, 18, 57, 50, 4, 50, 79, 73,
    51, 80, 86, 48, 66, 66, 72, 7, 31, 99, 100, 55, 89, 0, 39, 79, 90, 48, 85, 13,
    71, 11, 42, 72, 7, 8, 22, 22, 97, 76, 76, 52, 84, 31, 92, 33, 22, 86, 77, 37,
    11, 100, 95, 23, 4, 19, 68, 38, 73, 53, 19, 2, 36, 30, 25, 60, 67, 70, 37, 85,
    13, 5]
]

private def continuation (k : ℕ) (i : Fin 122) : ZMod 101 :=
  ((continuationTable[k]!)[i.val]! : ℕ)

private theorem continuation_zero (i : Fin 122) : continuation 0 i = 1 := by
  have checked : (List.finRange 122).all (fun j => continuation 0 j == 1) = true := by
    decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp checked i (List.mem_finRange i))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem continuation_step (k : Fin 24) (i : Fin 122) :
    continuation (k.val + 1) i = ((successors i).map (continuation k.val)).sum := by
  have checked (j : Fin 24) : (List.finRange 122).all (fun s =>
      continuation (j.val + 1) s == ((successors s).map (continuation j.val)).sum) = true := by
    fin_cases j <;> decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp (checked k) i (List.mem_finRange i))

private theorem continuation_eq (k : ℕ) (hk : k < 25) (i : Fin 122) :
    (((quotient ^ k).mulVec (1 : Fin 122 → ℤ)) i : ZMod 101) = continuation k i := by
  induction k generalizing i with
  | zero => simpa using (continuation_zero i).symm
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, quotient_certificate.2.2]
    change (Int.castRingHom (ZMod 101)) (((successors i).map
      ((quotient ^ k).mulVec (1 : Fin 122 → ℤ))).sum) = _
    rw [map_list_sum, List.map_map]
    have h (j : Fin 122) :
        (Int.castRingHom (ZMod 101)) (((quotient ^ k).mulVec (1 : Fin 122 → ℤ)) j) =
          continuation k j := ih (by omega) j
    simp only [Function.comp_def, h]
    exact (continuation_step ⟨k, by omega⟩ i).symm

private theorem labelled_mod (k : ℕ) (hk : k + 1 < 25) :
    (L (k + 2) : ZMod 101) =
      (List.ofFn fun i => (weights i : ZMod 101) * continuation (k + 1) i).sum := by
  have h := congrArg (Int.castRingHom (ZMod 101)) (labelled_transfer k)
  rw [List.sum_ofFn]
  simpa only [dotProduct, Int.coe_castRingHom, Int.cast_natCast, Int.cast_sum, Int.cast_mul,
    continuation_eq (k + 1) hk] using h

private def residues : Fin 19 → ZMod 101 :=
  ![17, 95, 91, 49, 47, 37, 64, 3, 56, 34, 17, 72, 27, 27, 91, 63, 26, 75, 81]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem literal_mod (j : Fin 19) : (a (7 + j.val) : ZMod 101) = residues j := by
  let k := 5 + j.val
  have hk : k + 1 < 25 := by dsimp [k]; omega
  have hw : k + 2 = 7 + j.val := by dsimp [k]; omega
  have hl := labelled_mod k hk
  rw [hw] at hl
  have hbridge := congrArg (Int.castRingHom (ZMod 101))
    (counting_bridge (n := 7 + j.val) (by omega))
  have h : (48 : ZMod 101) * (a (7 + j.val) : ZMod 101) =
      64 ^ (7 + j.val) *
        ((List.ofFn fun i => (weights i : ZMod 101) * continuation (k + 1) i).sum + 6) := by
    simpa only [Int.coe_castRingHom, Int.cast_mul, Int.cast_add, Int.cast_pow, Int.cast_ofNat,
      Int.cast_natCast, hl] using hbridge
  have checked (t : Fin 19) : (48 : ZMod 101) * residues t =
      64 ^ (7 + t.val) *
        ((List.ofFn fun i => (weights i : ZMod 101) * continuation (6 + t.val) i).sum + 6) := by
    fin_cases t <;> decide +kernel
  have hk' : k + 1 = 6 + j.val := by dsimp [k]; omega
  rw [hk'] at h
  have h48 : (40 : ZMod 101) * 48 = 1 := by decide +kernel
  have cancelled := congrArg (fun x : ZMod 101 => 40 * x) (h.trans (checked j).symm)
  simpa only [← mul_assoc, h48, one_mul] using cancelled

private def baseMatrix : Matrix (Fin 10) (Fin 10) (ZMod 101) :=
  Matrix.of fun i j => residues ⟨i.val + j.val, by omega⟩

private def baseInverse : Matrix (Fin 10) (Fin 10) (ZMod 101) := Matrix.of
  ![
    ![33, 90, 89, 68, 59, 63, 43, 87, 82, 38],
    ![90, 63, 49, 98, 41, 32, 43, 73, 56, 91],
    ![89, 49, 0, 2, 95, 81, 94, 100, 18, 70],
    ![68, 98, 2, 71, 74, 70, 52, 53, 77, 50],
    ![59, 41, 95, 74, 59, 62, 37, 75, 82, 11],
    ![63, 32, 81, 70, 62, 93, 25, 78, 55, 35],
    ![43, 43, 94, 52, 37, 25, 42, 76, 11, 15],
    ![87, 73, 100, 53, 75, 78, 76, 51, 7, 56],
    ![82, 56, 18, 77, 82, 55, 11, 7, 34, 85],
    ![38, 91, 70, 50, 11, 35, 15, 56, 85, 34]
  ]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem base_inverse : baseMatrix * baseInverse = 1 := by
  have checked : ∀ i j : Fin 10,
      (∑ k : Fin 10, baseMatrix i k * baseInverse k j) =
        (if i = j then 1 else 0 : ZMod 101) := by decide +kernel
  ext i j
  simpa only [Matrix.mul_apply, Matrix.one_apply] using checked i j

private theorem base_det_ne_zero : baseMatrix.det ≠ 0 := by
  intro h
  have hprod := congrArg Matrix.det base_inverse
  rw [Matrix.det_mul, Matrix.det_one, h, zero_mul] at hprod
  exact (show (0 : ZMod 101) ≠ 1 by decide) hprod

private def hankel (R : Type) [NatCast R] (m : ℕ) : Matrix (Fin 10) (Fin 10) R :=
  Matrix.of fun i j => (a (m + i.val + j.val) : R)

private theorem hankel_base : (hankel ℂ 7).det ≠ 0 := by
  have hmod : (hankel ℤ 7).map (fun x => (x : ZMod 101)) = baseMatrix := by
    ext i j
    change (((a (7 + i.val + j.val) : ℕ) : ℤ) : ZMod 101) =
      residues ⟨i.val + j.val, by omega⟩
    rw [Int.cast_natCast, Nat.add_assoc]
    exact literal_mod ⟨i.val + j.val, by omega⟩
  have hinter : (hankel ℤ 7).det ≠ 0 := by
    intro hz
    have hmap := Int.cast_det (R := ZMod 101) (hankel ℤ 7)
    rw [hmod, hz, Int.cast_zero] at hmap
    exact base_det_ne_zero hmap.symm
  have hcomplex : (hankel ℤ 7).map (fun x => (x : ℂ)) = hankel ℂ 7 := by
    ext i j
    exact Int.cast_natCast _
  rw [← hcomplex, ← Int.cast_det]
  exact_mod_cast hinter

private def coefficients : Fin 10 → ℤ :=
  ![4759259971017064316928, -384499321786383466496, 12624715655426342912,
    -214149680718675968, 1907721393668096, -6584184864768, -27028094976,
    346292224, -1282048, 1984]

private theorem recurrence (n : ℕ) (hn : 7 ≤ n) :
    (a (n + 10) : ℂ) = ∑ j : Fin 10, (coefficients j : ℂ) * (a (n + j.val) : ℂ) := by
  have h := result ((n : ℤ) + 10) (by omega)
  have e (j : ℕ) (hj : j ≤ 10) :
      ((n : ℤ) + 10 - (j : ℤ)).toNat = n + (10 - j) := by omega
  have e0 : ((n : ℤ) + 10).toNat = n + 10 := by omega
  simp only [e0, show ((n : ℤ) + 10 - 1).toNat = n + 9 from e 1 (by decide),
    show ((n : ℤ) + 10 - 2).toNat = n + 8 from e 2 (by decide),
    show ((n : ℤ) + 10 - 3).toNat = n + 7 from e 3 (by decide),
    show ((n : ℤ) + 10 - 4).toNat = n + 6 from e 4 (by decide),
    show ((n : ℤ) + 10 - 5).toNat = n + 5 from e 5 (by decide),
    show ((n : ℤ) + 10 - 6).toNat = n + 4 from e 6 (by decide),
    show ((n : ℤ) + 10 - 7).toNat = n + 3 from e 7 (by decide),
    show ((n : ℤ) + 10 - 8).toNat = n + 2 from e 8 (by decide),
    show ((n : ℤ) + 10 - 9).toNat = n + 1 from e 9 (by decide),
    show ((n : ℤ) + 10 - 10).toNat = n from e 10 (by decide)] at h
  norm_num [coefficients, Fin.sum_univ_succ]
  have hC := congrArg (Int.castRingHom ℂ) h
  simp only [Int.coe_castRingHom, Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_ofNat,
    Int.cast_natCast] at hC
  linear_combination hC

private theorem hankel_shift (m : ℕ) (hm : 7 ≤ m) :
    (hankel ℂ (m + 1)).det = -(coefficients 0 : ℂ) * (hankel ℂ m).det := by
  let H := hankel ℂ m
  let v : Fin 10 → ℂ := fun i => ∑ j : Fin 10, (coefficients j : ℂ) • H i j
  have hmatrix : hankel ℂ (m + 1) = (H.updateCol 0 v).submatrix id (finRotate 10) := by
    ext i j
    by_cases hj : j = Fin.last 9
    · subst j
      change (a (m + 1 + i.val + 9) : ℂ) = (H.updateCol 0 v) i (finRotate 10 (Fin.last 9))
      rw [finRotate_last, Matrix.updateCol_self]
      have hindex : m + 1 + i.val + 9 = m + i.val + 10 := by omega
      rw [hindex]
      exact recurrence (m + i.val) (by omega)
    · change (a (m + 1 + i.val + j.val) : ℂ) = (H.updateCol 0 v) i (finRotate 10 j)
      have hval : (finRotate 10 j).val = j.val + 1 := coe_finRotate_of_ne_last hj
      have hne : finRotate 10 j ≠ 0 := by
        intro heq
        have hv := congrArg Fin.val heq
        change (finRotate 10 j).val = 0 at hv
        omega
      rw [Matrix.updateCol_ne hne]
      change (a (m + 1 + i.val + j.val) : ℂ) = (a (m + i.val + (finRotate 10 j).val) : ℂ)
      rw [hval]
      congr 2 <;> omega
  change (hankel ℂ (m + 1)).det = -(coefficients 0 : ℂ) * H.det
  rw [hmatrix, Matrix.det_permute', Matrix.det_updateCol_sum, sign_finRotate]
  norm_num [smul_eq_mul, mul_assoc]

private theorem hankel_det_ne_zero_on_tail (m : ℕ) (hm : 7 ≤ m) :
    (hankel ℂ m).det ≠ 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction k with
  | zero => exact hankel_base
  | succ k ih =>
    rw [Nat.add_succ, hankel_shift (7 + k) (by omega)]
    exact mul_ne_zero (by norm_num [coefficients]) (ih (by omega))

private theorem lower_bound {r : ℕ} (c : Fin r → ℂ) (N : ℕ)
    (hrec : ∀ n : ℕ, N ≤ n →
      (a (n + r) : ℂ) = ∑ j : Fin r, c j * (a (n + j.val) : ℂ)) : 10 ≤ r := by
  by_contra! hr
  let m := max 7 N
  let H := hankel ℂ m
  let column (j : Fin 10) : Fin 10 → ℂ := fun i => H i j
  let t : Fin 10 := ⟨r, hr⟩
  let preceding (j : Fin r) : Fin 10 := ⟨j.val, j.isLt.trans hr⟩
  have hi : LinearIndependent ℂ column :=
    Matrix.linearIndependent_cols_of_det_ne_zero (A := H)
      (hankel_det_ne_zero_on_tail m (le_max_left 7 N))
  have hcomb : column t = ∑ j : Fin r, c j • column (preceding j) := by
    funext i
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, column, preceding, t, H,
      hankel, Matrix.of_apply] using hrec (m + i.val) (show N ≤ m + i.val by
        have := le_max_right 7 N
        dsimp [m]
        omega)
  apply (linearIndependent_iff_notMem_span.mp hi t)
  rw [hcomb]
  apply Submodule.sum_mem
  intro j _
  apply Submodule.smul_mem
  apply Submodule.subset_span
  refine ⟨preceding j, ⟨Set.mem_univ _, ?_⟩, rfl⟩
  intro h
  have hv : j.val = r := congrArg Fin.val (Set.mem_singleton_iff.mp h)
  exact j.isLt.ne hv

/-- Ten is the least eventual homogeneous constant-coefficient order over ℂ. -/
theorem a233261_least_eventual_order :
    IsLeast {r : ℕ | ∃ c : Fin r → ℂ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (a (n + r) : ℂ) = ∑ j : Fin r, c j * (a (n + j.val) : ℂ)} 10 := by
  refine ⟨⟨fun j => (coefficients j : ℂ), 7, recurrence⟩, ?_⟩
  rintro r ⟨c, N, hrec⟩
  exact lower_bound c N hrec

#print axioms a233261_least_eventual_order

end D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.HardinA233261MinimumOrder
