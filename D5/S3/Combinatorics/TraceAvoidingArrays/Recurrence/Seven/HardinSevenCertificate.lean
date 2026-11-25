/- GID: D5/S3/Combinatorics/TraceAvoidingArrays/Recurrence/Seven/HardinSevenCertificate
   generality: I
   mirror-B: D5/B/S3/Combinatorics/TraceAvoidingArrays/Recurrence/Seven/HardinSevenCertificate
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=gid:D5/S3/Combinatorics/TraceAvoidingArrays/Recurrence/HardinLargeTransferCertificates.rowSeven; instance=D5/S3/Combinatorics/TraceAvoidingArrays/Recurrence/HardinLargeTransferCertificates.rowSeven
   digest: Exact successor multisets and the width-seven quotient power certificate. -/
import D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.HardinHeightSevenSuffixPowers

/-! Sparse ternary successor enumeration and the width-seven quotient power table. -/

open scoped BigOperators

namespace D5.S3.Combinatorics.TraceAvoidingArrays.HardinSevenCertificate

open HardinActualTransfers
open HardinHeightSevenPrefixPowers (quotientTransfer quotient_mulVec asPowerTable)
open HardinTransferCertificates (code columnSuccessors wordSuccessors)
open HardinThinGraphTransport (proper)

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

namespace Arithmetic

private def columnClasses : Array Nat := #[
  0, 1, 1, 2, 3, 4, 2, 4, 3, 5, 6, 4, 6, 7, 8, 4, 4, 4, 5, 4, 6, 4, 4, 4, 6, 8, 7, 9, 10, 11, 10, 12, 4, 4, 4, 4, 13, 10, 4, 14,
  7, 15, 4, 16, 17, 4, 4, 4, 4, 4, 4, 4, 4, 4, 9, 11, 10, 4, 4, 4, 10, 4, 12, 4, 4, 4, 4, 4, 4, 4, 4, 4, 13, 4, 10, 4, 17, 16, 14, 15,
  7, 5, 18, 19, 20, 21, 4, 22, 4, 23, 24, 20, 4, 20, 12, 25, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 13, 20, 26, 20, 21, 4, 4, 4, 4, 27, 28, 4,
  29, 3, 30, 4, 31, 32, 4, 4, 4, 4, 23, 33, 34, 33, 17, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4,
  4, 4, 5, 19, 18, 22, 23, 4, 20, 4, 21, 4, 4, 4, 4, 4, 4, 4, 4, 4, 24, 4, 20, 4, 4, 4, 20, 25, 12, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4,
  4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 13, 26, 20, 4, 4, 4, 20, 4, 21, 4, 4, 4, 34, 17, 33, 4, 33, 23, 27, 4, 28, 4, 32, 31,
  29, 30, 3, 2, 35, 36, 37, 28, 4, 38, 4, 31, 20, 39, 4, 39, 10, 40, 4, 4, 4, 22, 4, 41, 4, 4, 4, 41, 42, 16, 10, 39, 40, 39, 20, 4, 4, 4, 4, 20,
  39, 4, 43, 6, 44, 4, 41, 33, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4,
  4, 4, 4, 4, 6, 43, 44, 39, 20, 4, 41, 4, 33, 20, 39, 4, 39, 10, 40, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 14, 43, 45, 43, 18, 4, 4, 4, 4,
  29, 35, 4, 46, 1, 47, 4, 36, 30, 4, 4, 4, 4, 19, 44, 48, 44, 15, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 49, 11, 40, 4, 40, 25, 34, 4, 42, 4,
  26, 40, 48, 45, 8, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4,
  4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4,
  4, 4, 4, 4, 4, 4, 2, 36, 35, 38, 31, 4, 37, 4, 28, 22, 41, 4, 41, 16, 42, 4, 4, 4, 20, 4, 39, 4, 4, 4, 39, 40, 10, 4, 4, 4, 4, 4, 4, 4,
  4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 10, 40, 39, 4, 4, 4, 39, 4, 20, 4, 4, 4, 4, 4, 4, 4, 4, 4, 20, 4,
  39, 4, 33, 41, 43, 44, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4,
  4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4,
  4, 4, 4, 4, 4, 4, 4, 4, 6, 44, 43, 41, 33, 4, 39, 4, 20, 4, 4, 4, 4, 4, 4, 4, 4, 4, 20, 4, 39, 4, 4, 4, 39, 40, 10, 4, 4, 4, 4, 4,
  4, 4, 4, 4, 34, 42, 4, 48, 8, 45, 4, 40, 26, 4, 4, 4, 4, 25, 40, 49, 40, 11, 14, 45, 43, 4, 4, 4, 43, 4, 18, 4, 4, 4, 48, 15, 44, 4, 44, 19,
  29, 4, 35, 4, 30, 36, 46, 47, 1, 1, 46, 47, 35, 29, 4, 36, 4, 30, 18, 43, 4, 43, 14, 45, 4, 4, 4, 19, 4, 44, 4, 4, 4, 44, 48, 15, 10, 39, 40, 39,
  20, 4, 4, 4, 4, 20, 39, 4, 43, 6, 44, 4, 41, 33, 4, 4, 4, 4, 4, 4, 4, 4, 4, 11, 49, 40, 4, 4, 4, 40, 4, 25, 4, 4, 4, 4, 4, 4, 4, 4,
  4, 26, 4, 40, 4, 34, 42, 45, 48, 8, 6, 43, 44, 39, 20, 4, 41, 4, 33, 20, 39, 4, 39, 10, 40, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 10, 39, 40,
  39, 20, 4, 4, 4, 4, 28, 37, 4, 35, 2, 36, 4, 38, 31, 4, 4, 4, 4, 22, 41, 42, 41, 16, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4,
  4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4,
  4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4,
  4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 29, 30, 28, 27, 4, 31, 4, 32, 21, 20, 4, 20, 13, 26, 4, 4, 4, 23, 4, 33, 4, 4, 4, 33, 34, 17, 12,
  20, 25, 20, 24, 4, 4, 4, 4, 21, 20, 4, 18, 5, 19, 4, 22, 23, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4,
  4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 7, 14, 15, 10, 13, 4, 16, 4, 17, 12, 10, 4, 10, 9, 11, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4,
  7, 6, 8, 6, 5, 4, 4, 4, 4, 3, 2, 4, 1, 0, 1, 4, 2, 3, 4, 4, 4, 4, 5, 6, 8, 6, 7, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 11,
  9, 10, 4, 10, 12, 17, 4, 16, 4, 13, 10, 15, 14, 7, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4,
  4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 23, 22, 4, 19, 5, 18, 4, 20, 21, 4, 4, 4, 4, 24, 20, 25, 20, 12, 17, 34, 33, 4, 4, 4, 33, 4, 23, 4, 4, 4,
  26, 13, 20, 4, 20, 21, 32, 4, 31, 4, 27, 28, 30, 29, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4,
  4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4,
  4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4,
  4, 4, 4, 16, 41, 42, 41, 22, 4, 4, 4, 4, 31, 38, 4, 36, 2, 35, 4, 37, 28, 4, 4, 4, 4, 20, 39, 40, 39, 10, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4,
  4, 4, 40, 10, 39, 4, 39, 20, 33, 4, 41, 4, 20, 39, 44, 43, 6, 8, 48, 45, 42, 34, 4, 40, 4, 26, 4, 4, 4, 4, 4, 4, 4, 4, 4, 25, 4, 40, 4, 4,
  4, 40, 49, 11, 4, 4, 4, 4, 4, 4, 4, 4, 4, 33, 41, 4, 44, 6, 43, 4, 39, 20, 4, 4, 4, 4, 20, 39, 40, 39, 10, 15, 48, 44, 4, 4, 4, 44, 4, 19,
  4, 4, 4, 45, 14, 43, 4, 43, 18, 30, 4, 36, 4, 29, 35, 47, 46, 1, 1, 47, 46, 36, 30, 4, 35, 4, 29, 19, 44, 4, 44, 15, 48, 4, 4, 4, 18, 4, 43, 4,
  4, 4, 43, 45, 14, 11, 40, 49, 40, 25, 4, 4, 4, 4, 26, 40, 4, 45, 8, 48, 4, 42, 34, 4, 4, 4, 4, 4, 4, 4, 4, 4, 10, 40, 39, 4, 4, 4, 39, 4,
  20, 4, 4, 4, 4, 4, 4, 4, 4, 4, 20, 4, 39, 4, 33, 41, 43, 44, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4,
  4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4,
  4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 6, 44, 43, 41, 33, 4, 39, 4, 20, 4, 4, 4, 4, 4, 4, 4, 4, 4, 20, 4,
  39, 4, 4, 4, 39, 40, 10, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 10, 40, 39, 4, 4, 4,
  39, 4, 20, 4, 4, 4, 42, 16, 41, 4, 41, 22, 28, 4, 37, 4, 31, 38, 35, 36, 2, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4,
  4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4,
  4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 8, 45, 48, 40, 26, 4, 42, 4, 34, 25, 40, 4, 40, 11, 49, 4, 4, 4,
  4, 4, 4, 4, 4, 4, 4, 4, 4, 15, 44, 48, 44, 19, 4, 4, 4, 4, 30, 36, 4, 47, 1, 46, 4, 35, 29, 4, 4, 4, 4, 18, 43, 45, 43, 14, 4, 4, 4, 4,
  4, 4, 4, 4, 4, 4, 4, 4, 40, 10, 39, 4, 39, 20, 33, 4, 41, 4, 20, 39, 44, 43, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4,
  4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 33, 41, 4, 44, 6, 43, 4, 39, 20, 4, 4, 4, 4, 20, 39, 40, 39, 10, 16, 42, 41,
  4, 4, 4, 41, 4, 22, 4, 4, 4, 40, 10, 39, 4, 39, 20, 31, 4, 38, 4, 28, 37, 36, 35, 2, 3, 30, 29, 31, 32, 4, 28, 4, 27, 23, 33, 4, 33, 17, 34, 4,
  4, 4, 21, 4, 20, 4, 4, 4, 20, 26, 13, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 12, 25,
  20, 4, 4, 4, 20, 4, 24, 4, 4, 4, 4, 4, 4, 4, 4, 4, 21, 4, 20, 4, 23, 22, 18, 19, 5, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4,
  4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 17, 33, 34, 33, 23, 4, 4, 4, 4, 32, 31, 4, 30, 3, 29, 4, 28, 27, 4, 4, 4, 4, 21, 20, 26, 20, 13, 4,
  4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 25, 12, 20, 4, 20, 24, 23, 4, 22, 4, 21, 20, 19, 18, 5, 7, 15, 14, 16, 17, 4, 10, 4, 13, 4, 4, 4, 4, 4,
  4, 4, 4, 4, 12, 4, 10, 4, 4, 4, 10, 11, 9, 4, 4, 4, 4, 4, 4, 4, 4, 4, 17, 16, 4, 15, 7, 14, 4, 10, 13, 4, 4, 4, 4, 12, 10, 11, 10, 9,
  7, 8, 6, 4, 4, 4, 6, 4, 5, 4, 4, 4, 8, 7, 6, 4, 6, 5, 3, 4, 2, 4, 3, 2, 1, 1, 0]

private def wordClasses : Array Nat := #[
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 5, 6, 0, 7, 0, 0, 0, 0, 0, 0, 8, 0, 9, 2, 10, 0, 0, 11, 12, 0, 0, 0, 13, 5, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 14, 0, 0, 0, 15, 12, 0, 0, 16, 3, 17, 0, 9, 0, 0, 0, 0, 0, 0, 6, 0, 18, 13, 14,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 10, 19, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 10, 8,
  9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 11, 13, 0, 5, 0, 0, 0, 0, 0, 0, 2, 0, 3, 0, 1, 0, 0, 5, 4, 0, 0, 0, 6, 7, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 16, 0, 0, 0, 17, 9, 0, 0, 14, 4, 15, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 14, 6, 18, 0, 0, 10, 16, 0, 0, 0, 19, 1, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 3, 2, 0, 0, 6, 7, 4, 0, 5, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 12, 5, 13, 0, 0, 8, 9, 0, 0, 0, 10,
  2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 18, 0, 0, 0, 14, 13, 0, 0, 19, 1, 16, 0, 10, 0, 0, 0, 0, 0,
  0, 4, 0, 14, 12, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 9, 16, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 3, 0, 16, 9, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 12, 14, 0, 4, 0, 0, 0, 0, 0, 0, 10, 0, 16, 1, 19, 0, 0, 13,
  14, 0, 0, 0, 18, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 10, 0, 0, 0, 9, 8, 0, 0, 13, 5, 12, 0, 11,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 4, 7, 6, 0, 0,
  2, 3, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 19, 0, 0, 0, 16, 10, 0, 0, 18, 6,
  14, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 15, 4,
  14, 0, 0, 9, 17, 0, 0, 0, 16, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 6, 0, 0, 0, 4, 5, 0, 0, 1,
  0, 3, 0, 2, 0, 0, 0, 0, 0, 0, 5, 0, 13, 11, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 8, 10, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 19, 10, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 13, 18, 0, 6, 0, 0, 0, 0, 0, 0, 9, 0,
  17, 3, 16, 0, 0, 12, 15, 0, 0, 0, 14, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 13, 0, 0, 0, 12, 11,
  0, 0, 10, 2, 9, 0, 8, 0, 0, 0, 0, 0, 0, 7, 0, 6, 5, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def columnRows : Array (List Nat) := #[
  [0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 12, 12, 12, 12, 13, 13, 13, 13, 14, 14, 14, 14, 18, 18, 18, 18, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 21, 21, 21, 21, 24, 24, 27, 27, 28, 28, 28, 28, 29, 29, 29, 29, 35, 35, 35, 35, 37, 37, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 43, 43, 43, 43, 43, 43, 43, 43, 46, 46],
  [0, 1, 2, 3, 3, 5, 5, 6, 6, 7, 7, 9, 10, 10, 10, 12, 12, 13, 13, 14, 18, 20, 20, 20, 20, 20, 21, 21, 24, 27, 28, 29],
  [0, 1, 2, 3, 5, 6, 6, 7, 7, 9, 10, 10, 10, 12, 13, 14],
  [0, 1, 1, 2, 3, 5, 6, 6, 7, 7, 8, 9, 10, 10, 10, 11, 12, 13, 14, 15, 19, 25, 26, 30, 36, 40, 40, 40, 44, 44, 45, 47],
  [],
  [0, 1, 1, 2, 3, 5, 6, 6, 7, 14, 18, 29, 35, 43, 43, 46],
  [0, 1, 2, 3, 5, 6, 6, 7],
  [0, 1, 1, 2, 2, 3, 3, 5, 6, 6, 7, 15, 16, 17, 19, 22, 23, 30, 30, 31, 31, 32, 33, 33, 36, 36, 38, 41, 41, 44, 44, 47],
  [3, 17, 23, 30, 31, 32, 33, 33],
  [0, 1, 1, 2, 2, 3, 3, 27, 28, 28, 29, 29, 35, 35, 37, 46],
  [0, 1, 2, 3],
  [3, 27, 28, 29],
  [0, 1, 1, 2, 3, 30, 36, 47],
  [0, 1, 1, 2, 3, 29, 35, 46],
  [0, 1, 2, 3, 5, 19, 22, 23],
  [3, 7, 15, 16, 17, 30, 31, 32],
  [7, 15, 16, 17],
  [7, 8, 15, 16, 17, 34, 42, 48],
  [0, 1, 5, 18],
  [3, 7, 14, 29],
  [0, 1],
  [0, 1, 1, 47],
  [7, 14],
  [7, 8, 14, 45],
  [0, 1, 1, 46],
  [3, 30],
  [3, 29],
  [0, 1, 1, 9, 11, 11, 46, 49],
  [0, 1, 9, 11],
  [0, 1, 5, 9, 11, 13, 19, 26],
  [3, 7, 7, 8, 12, 15, 25, 30],
  [7, 7, 8, 15],
  [7, 7, 8, 8, 15, 15, 48, 48],
  [7, 8],
  [17, 34],
  [0, 5, 9, 13],
  [3, 7, 7, 12],
  [0, 9],
  [7, 7],
  [0],
  [3],
  [7],
  [17],
  [0, 5],
  [3, 7],
  [3, 23],
  [0, 5, 5, 9, 13, 13, 24, 27],
  [3, 3, 7, 7, 12, 12, 21, 21],
  [17, 32],
  [27]]

private def wordRows : Array (List Nat) := #[
  [0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 5, 5, 6, 6, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 13, 13, 17, 18, 18, 19, 19],
  [0, 0, 1, 1, 1, 1, 2, 2, 3, 5, 6, 6, 6, 6, 7, 7, 8, 9, 9, 10, 13, 17, 18, 18, 19, 19],
  [0, 0, 1, 1, 2, 2, 2, 2, 3, 3, 4, 5, 6, 7, 8, 8, 9, 9, 10, 10, 13, 14, 16, 16],
  [0, 1, 2, 2, 3, 3, 4, 5, 8, 9, 10, 10, 13, 14, 16, 16],
  [2, 3, 4, 5, 10, 11, 12, 13, 14, 16],
  [0, 1, 2, 3, 4, 5, 5, 6, 7, 10, 11, 12, 13, 14, 16],
  [0, 0, 1, 1, 1, 1, 2, 5, 6, 6, 6, 6, 7, 7, 10, 13, 18, 18, 19, 19],
  [0, 0, 1, 1, 1, 1, 2, 2, 5, 5, 6, 6, 6, 6, 7, 7, 10, 10, 11, 13, 13, 18, 18, 19, 19],
  [0, 0, 1, 1, 2, 2, 2, 2, 3, 3, 8, 8, 9, 9, 10, 10, 17, 19],
  [0, 1, 1, 2, 2, 3, 8, 9, 9, 10, 17, 19],
  [0, 1, 2, 2, 3, 3, 4, 5, 6, 7, 8, 9, 10, 10, 13, 14, 16, 16],
  [4, 4, 5, 5, 7, 11, 12, 12, 15],
  [4, 5, 11, 12, 12, 15],
  [0, 1, 2, 3, 4, 5, 6, 7, 10, 13, 14, 16],
  [2, 3, 4, 5, 10, 13, 14, 16],
  [11, 12, 12, 15],
  [2, 2, 3, 3, 4, 5, 10, 10, 13, 14, 16, 16],
  [0, 1, 1, 8, 9, 9, 17, 19],
  [0, 0, 1, 1, 1, 1, 6, 6, 6, 6, 7, 7, 18, 18, 19, 19],
  [0, 0, 1, 1, 1, 1, 6, 6, 6, 6, 7, 7, 8, 9, 9, 17, 18, 18, 19, 19]]

private def digit (a i : Nat) : Nat := a / 3^i % 3

private def proper (a : Nat) : Bool := (List.range 6).all fun i => digit a i != digit a (i+1)

private def bond (word : Bool) (i j : Nat) : Bool :=
  if word then i+1 == j || j+1 == i else decide (i ≤ j+1) && decide (j ≤ i+1)

private def choices (word : Bool) (a j : Nat) : List Nat :=
  [0,1,2].filter fun c => (List.range 7).all fun i => !bond word i j || digit a i != c

private def extend (word : Bool) (a : Nat) (partialCodes : List Nat) (j : Nat) : List Nat :=
  partialCodes.flatMap fun p => (choices word a j).map fun c => p + c * 3^j

private def successors (word : Bool) (a : Nat) : List Nat :=
  if word && !proper a then [] else
    let ls := (List.range 7).foldl (extend word a) [0]
    if word then ls.filter proper else ls

private def eraseOne (x : Nat) : List Nat → Option (List Nat)
  | [] => none
  | y :: ys => if x == y then some ys else (eraseOne x ys).map (List.cons y)

private def sameBag : List Nat → List Nat → Bool
  | [], ys => ys.isEmpty
  | x :: xs, ys => match eraseOne x ys with
    | none => false
    | some zs => sameBag xs zs

private def check (word : Bool) (a : Nat) : Bool :=
  if word && !proper a then true else
    let labels := if word then wordClasses else columnClasses
    let rows := if word then wordRows else columnRows
    let cs := (successors word a).map fun q => labels[q]!
    sameBag cs rows[labels[a]!]!

private def checkBlock (word : Bool) (i : Nat) : Bool :=
  (List.range 27).all fun j => check word (i*27+j)

private theorem wordBlock0 : checkBlock true 0 = true := by rfl
private theorem wordBlock1 : checkBlock true 1 = true := by rfl
private theorem wordBlock2 : checkBlock true 2 = true := by rfl
private theorem wordBlock3 : checkBlock true 3 = true := by rfl
private theorem wordBlock4 : checkBlock true 4 = true := by rfl
private theorem wordBlock5 : checkBlock true 5 = true := by rfl
private theorem wordBlock6 : checkBlock true 6 = true := by rfl
private theorem wordBlock7 : checkBlock true 7 = true := by rfl
private theorem wordBlock8 : checkBlock true 8 = true := by rfl
private theorem wordBlock9 : checkBlock true 9 = true := by rfl
private theorem wordBlock10 : checkBlock true 10 = true := by rfl
private theorem wordBlock11 : checkBlock true 11 = true := by rfl
private theorem wordBlock12 : checkBlock true 12 = true := by rfl
private theorem wordBlock13 : checkBlock true 13 = true := by rfl
private theorem wordBlock14 : checkBlock true 14 = true := by rfl
private theorem wordBlock15 : checkBlock true 15 = true := by rfl
private theorem wordBlock16 : checkBlock true 16 = true := by rfl
private theorem wordBlock17 : checkBlock true 17 = true := by rfl
private theorem wordBlock18 : checkBlock true 18 = true := by rfl
private theorem wordBlock19 : checkBlock true 19 = true := by rfl
private theorem wordBlock20 : checkBlock true 20 = true := by rfl
private theorem wordBlock21 : checkBlock true 21 = true := by rfl
private theorem wordBlock22 : checkBlock true 22 = true := by rfl
private theorem wordBlock23 : checkBlock true 23 = true := by rfl
private theorem wordBlock24 : checkBlock true 24 = true := by rfl
private theorem wordBlock25 : checkBlock true 25 = true := by rfl
private theorem wordBlock26 : checkBlock true 26 = true := by rfl
private theorem wordBlock27 : checkBlock true 27 = true := by rfl
private theorem wordBlock28 : checkBlock true 28 = true := by rfl
private theorem wordBlock29 : checkBlock true 29 = true := by rfl
private theorem wordBlock30 : checkBlock true 30 = true := by rfl
private theorem wordBlock31 : checkBlock true 31 = true := by rfl
private theorem wordBlock32 : checkBlock true 32 = true := by rfl
private theorem wordBlock33 : checkBlock true 33 = true := by rfl
private theorem wordBlock34 : checkBlock true 34 = true := by rfl
private theorem wordBlock35 : checkBlock true 35 = true := by rfl
private theorem wordBlock36 : checkBlock true 36 = true := by rfl
private theorem wordBlock37 : checkBlock true 37 = true := by rfl
private theorem wordBlock38 : checkBlock true 38 = true := by rfl
private theorem wordBlock39 : checkBlock true 39 = true := by rfl
private theorem wordBlock40 : checkBlock true 40 = true := by rfl
private theorem wordBlock41 : checkBlock true 41 = true := by rfl
private theorem wordBlock42 : checkBlock true 42 = true := by rfl
private theorem wordBlock43 : checkBlock true 43 = true := by rfl
private theorem wordBlock44 : checkBlock true 44 = true := by rfl
private theorem wordBlock45 : checkBlock true 45 = true := by rfl
private theorem wordBlock46 : checkBlock true 46 = true := by rfl
private theorem wordBlock47 : checkBlock true 47 = true := by rfl
private theorem wordBlock48 : checkBlock true 48 = true := by rfl
private theorem wordBlock49 : checkBlock true 49 = true := by rfl
private theorem wordBlock50 : checkBlock true 50 = true := by rfl
private theorem wordBlock51 : checkBlock true 51 = true := by rfl
private theorem wordBlock52 : checkBlock true 52 = true := by rfl
private theorem wordBlock53 : checkBlock true 53 = true := by rfl
private theorem wordBlock54 : checkBlock true 54 = true := by rfl
private theorem wordBlock55 : checkBlock true 55 = true := by rfl
private theorem wordBlock56 : checkBlock true 56 = true := by rfl
private theorem wordBlock57 : checkBlock true 57 = true := by rfl
private theorem wordBlock58 : checkBlock true 58 = true := by rfl
private theorem wordBlock59 : checkBlock true 59 = true := by rfl
private theorem wordBlock60 : checkBlock true 60 = true := by rfl
private theorem wordBlock61 : checkBlock true 61 = true := by rfl
private theorem wordBlock62 : checkBlock true 62 = true := by rfl
private theorem wordBlock63 : checkBlock true 63 = true := by rfl
private theorem wordBlock64 : checkBlock true 64 = true := by rfl
private theorem wordBlock65 : checkBlock true 65 = true := by rfl
private theorem wordBlock66 : checkBlock true 66 = true := by rfl
private theorem wordBlock67 : checkBlock true 67 = true := by rfl
private theorem wordBlock68 : checkBlock true 68 = true := by rfl
private theorem wordBlock69 : checkBlock true 69 = true := by rfl
private theorem wordBlock70 : checkBlock true 70 = true := by rfl
private theorem wordBlock71 : checkBlock true 71 = true := by rfl
private theorem wordBlock72 : checkBlock true 72 = true := by rfl
private theorem wordBlock73 : checkBlock true 73 = true := by rfl
private theorem wordBlock74 : checkBlock true 74 = true := by rfl
private theorem wordBlock75 : checkBlock true 75 = true := by rfl
private theorem wordBlock76 : checkBlock true 76 = true := by rfl
private theorem wordBlock77 : checkBlock true 77 = true := by rfl
private theorem wordBlock78 : checkBlock true 78 = true := by rfl
private theorem wordBlock79 : checkBlock true 79 = true := by rfl
private theorem wordBlock80 : checkBlock true 80 = true := by rfl

private theorem wordBlocks : (List.range 81).all (checkBlock true) = true := by
  change [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80].all (checkBlock true) = true
  simp only [List.all_cons, List.all_nil, Bool.true_and,
    wordBlock0, wordBlock1, wordBlock2, wordBlock3, wordBlock4, wordBlock5, wordBlock6, wordBlock7,
    wordBlock8, wordBlock9, wordBlock10, wordBlock11, wordBlock12, wordBlock13, wordBlock14, wordBlock15,
    wordBlock16, wordBlock17, wordBlock18, wordBlock19, wordBlock20, wordBlock21, wordBlock22, wordBlock23,
    wordBlock24, wordBlock25, wordBlock26, wordBlock27, wordBlock28, wordBlock29, wordBlock30, wordBlock31,
    wordBlock32, wordBlock33, wordBlock34, wordBlock35, wordBlock36, wordBlock37, wordBlock38, wordBlock39,
    wordBlock40, wordBlock41, wordBlock42, wordBlock43, wordBlock44, wordBlock45, wordBlock46, wordBlock47,
    wordBlock48, wordBlock49, wordBlock50, wordBlock51, wordBlock52, wordBlock53, wordBlock54, wordBlock55,
    wordBlock56, wordBlock57, wordBlock58, wordBlock59, wordBlock60, wordBlock61, wordBlock62, wordBlock63,
    wordBlock64, wordBlock65, wordBlock66, wordBlock67, wordBlock68, wordBlock69, wordBlock70, wordBlock71,
    wordBlock72, wordBlock73, wordBlock74, wordBlock75, wordBlock76, wordBlock77, wordBlock78, wordBlock79,
    wordBlock80]

private theorem allCodes (a : Nat) (ha : a < 2187) : check true a = true := by
  have hd : a / 27 < 81 := by omega
  have hm : a % 27 < 27 := Nat.mod_lt _ (by decide)
  have hblock := List.all_eq_true.mp wordBlocks (a / 27) (List.mem_range.mpr hd)
  have hindex := List.all_eq_true.mp hblock (a % 27) (List.mem_range.mpr hm)
  have he : a / 27 * 27 + a % 27 = a := by omega
  simpa only [he] using hindex

private theorem allProperWordCodes (a : Nat) (ha : a < 2187) (hp : proper a = true) :
    sameBag ((successors true a).map fun q => wordClasses[q]!) wordRows[wordClasses[a]!]! = true := by
  simpa [check, hp] using allCodes a ha

private theorem digit_eq_mod (a i : Nat) : digit a i = a % 3^(i+1) / 3^i := by
  unfold digit
  rw [Nat.pow_succ, Nat.mod_mul_right_div_self]

private theorem digit_restrict (a i n : Nat) (hi : i < n) :
    digit (a % 3^n) i = digit a i := by
  rw [digit_eq_mod, digit_eq_mod]
  have e : 3^n = 3^(i+1) * 3^(n-(i+1)) := by
    rw [← Nat.pow_add]
    congr 1
    omega
  rw [e, Nat.mod_mul_right_mod]

private theorem digit_top (p d n : Nat) (hp : p < 3^n) (hd : d < 3) :
    digit (p + d*3^n) n = d := by
  unfold digit
  rw [Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hp,
    Nat.zero_add, Nat.mod_eq_of_lt hd]

private theorem digit_lower (p d i n : Nat) (hp : p < 3^n) (hi : i < n) :
    digit (p + d*3^n) i = digit p i := by
  rw [← digit_restrict (p+d*3^n) i n hi, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp]

private theorem choice_bound (word : Bool) (a j d : Nat) (h : d ∈ choices word a j) : d < 3 := by
  unfold choices at h
  have h0 := (List.mem_filter.mp h).1
  simp at h0
  omega

private def enumerate (word : Bool) (a n : Nat) : List Nat :=
  (List.range n).foldl (extend word a) [0]

private theorem enumerate_succ (word : Bool) (a n : Nat) :
    enumerate word a (n+1) = (enumerate word a n).flatMap
      (fun p => (choices word a n).map fun d => p + d*3^n) := by
  simp [enumerate, List.range_succ, extend]

/-- The numeric sparse enumeration contains precisely the bounded codes whose
    every coordinate is one of the allowed digits. -/
private theorem mem_enumerate (word : Bool) (a n q : Nat) :
    q ∈ enumerate word a n ↔ q < 3^n ∧ ∀ i, i < n → digit q i ∈ choices word a i := by
  induction n generalizing q with
  | zero => simp [enumerate] <;> omega
  | succ n ih =>
    rw [enumerate_succ, List.mem_flatMap]
    constructor
    · rintro ⟨p, hp, hmem⟩
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hmem
      obtain ⟨hpBound, hpDigits⟩ := (ih p).mp hp
      have hdBound := choice_bound word a n d hd
      have hmul : d*3^n ≤ 2*3^n := Nat.mul_le_mul_right _ (by omega)
      refine ⟨?_, ?_⟩
      · rw [Nat.pow_succ]
        omega
      · intro i hi
        by_cases e : i = n
        · subst i
          rwa [digit_top p d n hpBound hdBound]
        · rw [digit_lower p d i n hpBound (by omega)]
          exact hpDigits i (by omega)
    · rintro ⟨hq, hqDigits⟩
      let p := q % 3^n
      let d := q / 3^n
      have hp : p < 3^n := Nat.mod_lt _ (Nat.pow_pos (by decide))
      have hd : d < 3 := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ] using hq)
      have hsplit : p + d*3^n = q := by
        dsimp [p,d]
        rw [Nat.add_comm]
        exact Nat.div_add_mod' q (3^n)
      have htop : digit q n = d := Nat.mod_eq_of_lt hd
      refine ⟨p, (ih p).mpr ⟨hp, ?_⟩, List.mem_map.mpr ⟨d, ?_, hsplit⟩⟩
      · intro i hi
        change digit (q % 3^n) i ∈ _
        rw [digit_restrict q i n hi]
        exact hqDigits i (by omega)
      · rw [← htop]
        exact hqDigits n (by omega)

/-- The exact membership criterion for the list generated by the arithmetic checker. -/
private theorem mem_successors (word : Bool) (a q : Nat) :
    q ∈ successors word a ↔ q < 2187 ∧
      (∀ i, i < 7 → digit q i ∈ choices word a i) ∧
      (word = true → proper a = true ∧ proper q = true) := by
  cases word
  · simpa [successors, enumerate] using mem_enumerate false a 7 q
  · by_cases h : proper a = true
    · simp [successors, h, List.mem_filter]
      change (q ∈ enumerate true a 7 ∧ proper q = true) ↔ _
      rw [mem_enumerate]
      simp [and_assoc]
    · simp [successors, h]

private theorem choose_nodup (word : Bool) (a j : Nat) : (choices word a j).Nodup := by
  unfold choices
  exact (show ([0,1,2] : List Nat).Nodup by decide).filter _

private theorem enumerate_succ' (word : Bool) (a n : Nat) :
    enumerate word a (n+1) = (enumerate word a n).flatMap
      (fun p => (choices word a n).map fun d => p + d*3^n) := by
  simp [enumerate, List.range_succ, extend]

private theorem enumerate_nodup (word : Bool) (a n : Nat) : (enumerate word a n).Nodup := by
  induction n with
  | zero => simp [enumerate]
  | succ n ih =>
    rw [enumerate_succ']
    change List.Pairwise (fun x y : Nat => x ≠ y) _
    rw [List.pairwise_flatMap]
    constructor
    · intro p hp
      rw [List.pairwise_map]
      apply List.Pairwise.imp (R := fun x y : Nat => x ≠ y) _ (choose_nodup word a n)
      intro d e hne he
      have hmul : d * 3^n = e * 3^n := Nat.add_left_cancel he
      exact hne (Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide)) hmul)
    · apply List.Pairwise.imp_of_mem _ ih
      intro p q hp hq hpq x hx y hy hxy
      obtain ⟨d, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp hy
      have hpb := ((mem_enumerate word a n p).mp hp).1
      have hqb := ((mem_enumerate word a n q).mp hq).1
      have h := congrArg (fun z : Nat => z % 3^n) hxy
      simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hpb, Nat.mod_eq_of_lt hqb] at h
      exact hpq h

private theorem successors_nodup (word : Bool) (a : Nat) : (successors word a).Nodup := by
  cases word
  · simpa [successors, enumerate] using enumerate_nodup false a 7
  · by_cases h : proper a = true
    · simpa [successors, h, enumerate, List.Nodup] using (enumerate_nodup true a 7).filter proper
    · simp [successors, h]

private theorem digit_bound (a i : Nat) : digit a i < 3 := Nat.mod_lt _ (by decide)

private theorem proper_iff (a : Nat) : proper a = true ↔ ∀ i, i < 6 → digit a i ≠ digit a (i+1) := by
  unfold proper
  simp only [List.all_eq_true, List.mem_range, bne_iff_ne]

/-- Each list of choices is exactly the allowable ternary digits at the specified coordinate. -/
private theorem mem_choices (word : Bool) (a j c : Nat) :
    c ∈ choices word a j ↔ c < 3 ∧
      ∀ i, i < 7 → bond word i j = true → digit a i ≠ c := by
  unfold choices
  rw [List.mem_filter]
  have hRange : c ∈ ([0,1,2] : List Nat) ↔ c < 3 := by simp; omega
  rw [hRange]
  constructor
  · rintro ⟨hc, h⟩
    refine ⟨hc, ?_⟩
    intro i hi hb
    have h' := List.all_eq_true.mp h i (List.mem_range.mpr hi)
    simpa [hb] using h'
  · rintro ⟨hc, h⟩
    refine ⟨hc, List.all_eq_true.mpr ?_⟩
    intro i hi
    have hi' := List.mem_range.mp hi
    cases hb : bond word i j with
    | false => simp [hb]
    | true => simpa [hb] using h i hi' hb

private theorem column_membership (a q : Nat) :
    q ∈ successors false a ↔ q < 2187 ∧
      ∀ i, i < 7 → ∀ j, j < 7 → i ≤ j+1 → j ≤ i+1 → digit a i ≠ digit q j := by
  rw [mem_successors]
  simp only [Bool.false_eq_true, false_implies, and_true]
  constructor
  · rintro ⟨hq, h⟩
    refine ⟨hq, ?_⟩
    intro i hi j hj h1 h2
    exact ((mem_choices false a j (digit q j)).mp (h j hj)).2 i hi (by simp [bond, h1, h2])
  · rintro ⟨hq, h⟩
    refine ⟨hq, fun j hj => (mem_choices false a j (digit q j)).mpr ⟨digit_bound q j, ?_⟩⟩
    intro i hi hb
    have h' : i ≤ j+1 ∧ j ≤ i+1 := by simpa [bond] using hb
    exact h i hi j hj h'.1 h'.2

private theorem word_membership (a q : Nat) :
    q ∈ successors true a ↔ q < 2187 ∧ proper a = true ∧ proper q = true ∧
      ∀ i, i < 7 → ∀ j, j < 7 → (i+1 = j ∨ j+1 = i) → digit a i ≠ digit q j := by
  rw [mem_successors]
  simp only [true_implies]
  constructor
  · rintro ⟨hq, h, hp, hqProper⟩
    refine ⟨hq, hp, hqProper, ?_⟩
    intro i hi j hj hb
    exact ((mem_choices true a j (digit q j)).mp (h j hj)).2 i hi (by simpa [bond] using hb)
  · rintro ⟨hq, hp, hqProper, h⟩
    refine ⟨hq, fun j hj => (mem_choices true a j (digit q j)).mpr ⟨digit_bound q j, ?_⟩,
      hp, hqProper⟩
    intro i hi hb
    exact h i hi j hj (by simpa [bond] using hb)

/-- Successful deletion identifies one occurrence, preserving all other occurrences. -/
private theorem eraseOne_perm (x : Nat) (xs ys : List Nat) (h : eraseOne x xs = some ys) :
    List.Perm xs (x :: ys) := by
  induction xs generalizing ys with
  | nil => simp [eraseOne] at h
  | cons a rest ih =>
    by_cases hxa : x = a
    · subst a
      simp [eraseOne] at h
      subst ys
      exact List.Perm.refl _
    · have hb : (x == a) = false := by simp [hxa]
      cases e : eraseOne x rest with
      | none => simp [eraseOne, hb, e] at h
      | some zs =>
        simp [eraseOne, hb, e] at h
        subst ys
        exact (List.Perm.cons a (ih zs e)).trans (List.Perm.swap x a zs)

/-- The structural Boolean checker certifies exact equality of multisets. -/
private theorem sameBag_perm (xs ys : List Nat) (h : sameBag xs ys = true) : List.Perm xs ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys <;> simp [sameBag] at h ⊢
  | cons x rest ih =>
    cases e : eraseOne x ys with
    | none => simp [sameBag, e] at h
    | some zs =>
      have h' : sameBag rest zs = true := by simpa [sameBag, e] using h
      exact (List.Perm.cons x (ih zs h')).trans (eraseOne_perm x ys zs e).symm

private theorem allProperWordPermutations (a : Nat) (ha : a < 2187) (hp : proper a = true) :
    List.Perm ((successors true a).map fun q => wordClasses[q]!)
      wordRows[wordClasses[a]!]! :=
  sameBag_perm _ _ (allProperWordCodes a ha hp)

/-- Ordered original width-seven quotient power table. -/
private def powerTable : Array (Array Int) := #[
  #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  #[34, 26, 24, 16, 10, 15, 20, 25, 18, 12, 18, 9, 6, 12, 8, 4, 12, 8, 16, 20],
  #[694, 533, 458, 275, 130, 250, 443, 521, 372, 238, 320, 100, 50, 220, 115, 25, 185, 156, 374, 424],
  #[13962, 10915, 8745, 5028, 2103, 4544, 9178, 10526, 7276, 4699, 5992, 1506, 605, 4144, 1953, 225, 3191, 3188, 7930, 8934],
  #[278572, 220136, 169554, 95508, 37811, 86936, 186501, 211432, 142846, 93098, 115212, 26761, 9588, 80281, 35700, 2941, 58656, 64588, 163076, 182938],
  #[5547722, 4409259, 3324933, 1853240, 716007, 1699584, 3750567, 4229311, 2816486, 1845240, 2251173, 509804, 173625, 1576299, 679658, 48878, 1118588, 1295412, 3298584, 3692214],
  #[110401876, 88007506, 65634574, 36386123, 13902911, 33539354, 75026955, 84388748, 55733598, 36615111, 44366001, 9966425, 3321523, 31156341, 13219482, 905932, 21767416, 25860832, 66174966, 73977344],
  #[2196417772, 1753565331, 1300327349, 718884407, 273260150, 664624589, 1496719982, 1681382677, 1105396902, 727240156, 878300110, 196788681, 64957668, 617797287, 259972202, 17515403, 428126316, 515218884, 1322023712, 1476848364],
  #[43691919256, 34909843491, 25810928271, 14249550753, 5403038759, 13195749110, 29815535637, 33473373653, 21952986000, 14453332111, 17427653412, 3901371575, 1282104159, 12269378172, 5141292410, 344219420, 8466930592, 10255492896, 26354486302, 29429582400],
  #[869088664086, 694679570841, 512846512055, 282927665365, 107147997213, 262234418360, 593503948699, 666109029239, 436299358426, 287355392463, 346216574655, 77480748704, 25408587182, 243855193516, 101964521479, 6809799313, 167919584507, 204056331756, 524800239734, 585915382852],
  #[17286868959614, 13820554061096, 10195174777412, 5622445789548, 2128001803036, 5213617434261, 11809713408568, 13252346855858, 8674492214500, 5714266927858, 6882058767486, 1539981582766, 504490137954, 4848493680015, 2025112467150, 135107722381, 3335022803732, 4059429663728, 10444560709982, 11659627185090],
  #[343845624660070, 274927298259822, 202729403806204, 111780811823886, 42294399243360, 103677499962757, 234947221958918, 263626548200858, 172501129398670, 113644914112698, 136842872088312, 30619654911507, 10025688818352, 96419410807776, 40249927522640, 2684069581055, 66284629660818, 80750060000840, 207807877299744, 231970333033688],
  #[6839245423537604, 5468719267183725, 4031787182929677, 2222835638726233, 840924298645612, 2061948491688037, 4673668033928729, 5243956875505285, 3430723308946260, 2260294063362914, 2721409408886009, 608925448742358, 199327001335383, 1917625647995421, 800278954915753, 53355102129266, 1317916672294973, 1606211571838308, 4133998847263680, 4614539864888586],
  #[136035310073144494, 108777947787505576, 80187838600272981, 44207657261949110, 16722978746159456, 41010516838002836, 92965801958339270, 104307498138580772, 68234354389731092, 44956566243775632, 54125282171383124, 12110637009714973, 3963807343876039, 38140315896237058, 15914726296081715, 1060934553542390, 26208675198918607, 31948746830304036, 82233031226840126, 91790554234350522],
  #[2705792583235909370, 2163663469404915694, 1594904778527308301, 879251622735685503, 332592435362595899, 815689510158168847, 1849171739835107211, 2074746330350718183, 1357164891320724538, 894186610223970756, 1076524922832605545, 240873675557914797, 78832681835171733, 758604548966574999, 316517991009004887, 21099186251009441, 521247444241528709, 635477993590092560, 1635707786329211212, 1825804020036797604],
  #[53819176180276059868, 43036338543971774464, 31722604757782083460, 17488069576356121106, 6615039611226559220, 16224103244211378525, 36781166037350022050, 41267763473392594539, 26994069327243746180, 17785525750064204622, 21411987646541946500, 4790948446871515379, 1567920171000032450, 15088707376660123148, 6295333253833472690, 419638225479267704, 10367262022170600748, 12639939647441296972, 32535442276865364358, 36316458382224122968],
  #[1070482159651804200364, 856010836784950658117, 630967390121051390988, 347838141293188822345, 131571976106653833226, 322700523585855662672, 731595101975999001155, 820833453448066048167, 536917151109701459260, 353758638863719418686, 425887070803931438934, 95292476198619318012, 31185569869788785728, 300117551723772736318, 125213107488782285397, 8346427014350847983, 206203031491633037211, 251413372125257184160, 647147698950803469522, 722352759425616921918],
  #[21292259145017985941936, 17026381766607628840067, 12550095334811193200721, 6918563212734849632996, 2616976838683277310831, 6418598914129952881306, 14551728434230991145942, 16326693446664221692866, 10679423689049671665442, 7036364385948942962563, 8470991768158914682318, 1895388495785632777414, 620282542645057233349, 5969420344475689114894, 2490498792614869207091, 166010042952547737451, 4101394426324673896569, 5000704393609719919308, 12872055897996379917030, 14367903698958777397822],
  #[423510334687497730386510, 338660886944308280066176, 249625054897729109399596, 137612013360587280749338, 52052210670364109937489, 127667872377014890439606, 289439371542204959722583, 324743866399566342379236, 212416957366849257570658, 139955528882265449246524, 168490435241482493588146, 37699808576318977058703, 12337539376841525173700, 118733602424454247547537, 49536539631933419926726, 3301963624028294981563, 81577584373963051339330, 99465783231749298529768, 256030265180629209843344, 285783122035186487353220],
  #[8423765367367283203877936, 6736084042113939084796949, 4965121164350361493444925, 2737144108732211255274046, 1035332660930689105160171, 2539354992881281308154282, 5757053175492493240054541, 6459269949009492958088129, 4225041437823833206696076, 2783761587371958225602232, 3351327346673982557375865, 749860883448354665521092, 245396934001409322764761, 2361649772551105915482273, 985295312977528602927768, 65676850954030322387666, 1622600400851290538004178, 1978409028974430232465556, 5092536210551812499079656, 5684330008914941953673130],
  #[167551569487924694876136402, 133983044133194274442386074, 98757889103113033246901428, 54442671215233310340895715, 20593083577398214764109361, 50508611104262704559081198, 114509805218569521803301007, 128477119378474607743279444, 84037471475457233227164594, 55369950886159200017050821, 66658994339735296539038385, 14914976859038637418155315, 4881019256217174046752733, 46973998293931659262641063, 19597825759948450775823508, 1306331602405203633438280, 32274018780556296619922522, 39351237102052283217511060, 101292351942112790528843662, 113063325583654970419209758]]

private def coefficients : Array Int := #[42, -590, 3167, -1918, -37505, 95138, 67348, -449955, 266387, 629595, -841378, -28007, 588908, -332461, 7999, 44409, -11184, -342, 380, -32]

private def quotientStep (t j : Nat) : Int :=
  (wordRows[j]!).foldl (fun z k => z + (powerTable[t]!)[k]!) 0

private def terminalLag (j : Nat) : Int :=
  (List.range 20).foldl (fun z k => z + coefficients[k]! * (powerTable[20-(k+1)]!)[j]!) 0

private theorem tableShape : powerTable.size = 21 ∧ coefficients.size = 20 := by decide

private theorem initialChecked : (List.range 20).all (fun j => (powerTable[0]!)[j]! == 1) = true := by rfl

private theorem initial (j : Nat) (hj : j < 20) : (powerTable[0]!)[j]! = 1 := by
  simpa using (List.all_eq_true.mp initialChecked j (List.mem_range.mpr hj))

private theorem stepsChecked : (List.range 20).all (fun t =>
    (List.range 20).all (fun j => (powerTable[t+1]!)[j]! == quotientStep t j)) = true := by rfl

private theorem everyStep (t j : Nat) (ht : t < 20) (hj : j < 20) :
    (powerTable[t+1]!)[j]! = quotientStep t j := by
  simpa using (List.all_eq_true.mp (List.all_eq_true.mp stepsChecked t (List.mem_range.mpr ht)) j (List.mem_range.mpr hj))

private theorem lagChecked : (List.range 20).all (fun j => (powerTable[20]!)[j]! == terminalLag j) = true := by rfl

private theorem everyTerminalLag (j : Nat) (hj : j < 20) : (powerTable[20]!)[j]! = terminalLag j := by
  simpa using (List.all_eq_true.mp lagChecked j (List.mem_range.mpr hj))

end Arithmetic

namespace PackedColumns

open Arithmetic (columnClasses columnRows successors column_membership)

-- Six bits per label. The following theorem checks every digit against the
-- ordered arithmetic copy of the actual vector before any certificate uses it.
private def packedLabels : Nat := 0x410831021031461061c810410510610410620724a2ca30410410d2843873c44111041041041041092ca10410a10c10410410410410d10a11140e3c71524d45445845d850450c64410410410410410410d51a5151041046dc11d0de11f8041041178628511041041041041041041041041041041041041041054d259711411510410410410411811410411464c10410410410410410410410410410410410410410d6941041141151041224611215db11c1207dd7830a39257049847d49c49caa04104584a44104a6a40a9e89d410410452712b1ac129844104104104104104104104104104104104104104104104104104106aec9d41291215271272a81041041041041041043abb6b48410411d8c4b81bc491e1041044ecc2c3c41041041041041041312e812866212a11aa30b4810410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410292399f12511c5a912942a104114127104127a0a10410410410410410410410410410410410410410aa27104127114104104104104114127121a6bb06104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104106b2ba61127114104104104104114127104127a0a104104104104122a84c08b44a1a104104668c682ceb6b10412b1121041303ec12c4dd12311e92ebc106ebe3744904792ac4aceb441044c4b04104b303ca9e89d410410452712b1ac1298441041041041042f1a04104a04644104104104104684a048aab70206aec9d41291215271272a81041041041041041042a7a2750410411c9448c290499f1041045a9aa940410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410375e71b11f12055411435a1041171211041218913146546041041155044854c45971041041041041041041041041041041041041041041041041041041ce3ca34440444c2842892c41041041041041041071881851041040c21010011020c41041051881871041041041041041042c928428c44440434a3ce1c41041041041041041041041041041041041041041041041041041175844c54845151041046146543118a110412111710411a35411456011f11b71e743104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104429aa958410411f9849028c495c104104527a272841041041041041041282a71275211291149ecac6230b6a884a04684104104104104644a04104a312c410410410410486912c1ab1275041041149e89ca3f0b04104b044c4104b4eac4ad2784904763bee041bee91e12311d4ec12c3f010411212b10412bb4e2e8c6864410411aa04b48c04aa210410410410410aa27104127114104104104104114127121a6bb06104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104106b2ba61127114104104104104114127104127a0a10410410410410410410410410410410410410410aa2710412711410412a42912959c12511f9a3902104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104108b70a1a12a1226681282f11041041041041041043ecc2c4c410411e904bc1b848dd1041044abb6b3841041041041041041282a71275211291149ecac610410410410410410410410410410410410410410410410410410486912c1ab1275041041149e89ca42aa44104a44584104a0a9c49d47c498472592308379d7e011c11b5e112146210411511410411468d10410410410410410410410410410410410410410c6541041141181041041041041151141175924c510410410410410410410410410410410410410411186285710410481f11e0dd11c6c410411551a50d10410410410410410464c5045185c45845544d21473ce41110a10d10410410410410c10a10410a2c91041041041041114043c738428d10410430a2ca2472061041061051041081c6106143102103081040
private def label (a : Nat) : Nat := (packedLabels >>> (6*a)) % 64

private theorem unpacked :
    (List.range 2187).map label = columnClasses.toList := by rfl

private theorem label_eq (a : Nat) (ha : a < 2187) : label a = columnClasses[a]! := by
  have hr : a < ((List.range 2187).map label).length := by simpa
  have ht : a < columnClasses.size := by
    rw [← Array.length_toList, ← unpacked]
    exact hr
  have he := congrArg (fun xs : List Nat => xs[a]!) unpacked
  have hright : a < columnClasses.toList.length := by simpa using ht
  change (((List.range 2187).map label)[a]!) = columnClasses.toList[a]! at he
  rw [getElem!_pos ((List.range 2187).map label) a hr,
    getElem!_pos columnClasses.toList a hright] at he
  have hl : ((List.range 2187).map label)[a]'hr = label a :=
    (List.getElem_map label (h := hr)).trans (congrArg label (List.getElem_range _))
  exact hl.symm.trans (he.trans ((Array.getElem_toList hright).trans (getElem!_pos columnClasses a ht).symm))

private def check (a : Nat) : Bool :=
  Arithmetic.sameBag ((successors false a).map label) columnRows[label a]!

private def block (b : Nat) : Bool :=
  (List.range 27).all fun j => check (27*b+j)

private theorem block0 : block 0 = true := by rfl
private theorem block1 : block 1 = true := by rfl
private theorem block2 : block 2 = true := by rfl
private theorem block3 : block 3 = true := by rfl
private theorem block4 : block 4 = true := by rfl
private theorem block5 : block 5 = true := by rfl
private theorem block6 : block 6 = true := by rfl
private theorem block7 : block 7 = true := by rfl
private theorem block8 : block 8 = true := by rfl
private theorem block9 : block 9 = true := by rfl
private theorem block10 : block 10 = true := by rfl
private theorem block11 : block 11 = true := by rfl
private theorem block12 : block 12 = true := by rfl
private theorem block13 : block 13 = true := by rfl
private theorem block14 : block 14 = true := by rfl
private theorem block15 : block 15 = true := by rfl
private theorem block16 : block 16 = true := by rfl
private theorem block17 : block 17 = true := by rfl
private theorem block18 : block 18 = true := by rfl
private theorem block19 : block 19 = true := by rfl
private theorem block20 : block 20 = true := by rfl
private theorem block21 : block 21 = true := by rfl
private theorem block22 : block 22 = true := by rfl
private theorem block23 : block 23 = true := by rfl
private theorem block24 : block 24 = true := by rfl
private theorem block25 : block 25 = true := by rfl
private theorem block26 : block 26 = true := by rfl
private theorem block27 : block 27 = true := by rfl
private theorem block28 : block 28 = true := by rfl
private theorem block29 : block 29 = true := by rfl
private theorem block30 : block 30 = true := by rfl
private theorem block31 : block 31 = true := by rfl
private theorem block32 : block 32 = true := by rfl
private theorem block33 : block 33 = true := by rfl
private theorem block34 : block 34 = true := by rfl
private theorem block35 : block 35 = true := by rfl
private theorem block36 : block 36 = true := by rfl
private theorem block37 : block 37 = true := by rfl
private theorem block38 : block 38 = true := by rfl
private theorem block39 : block 39 = true := by rfl
private theorem block40 : block 40 = true := by rfl
private theorem block41 : block 41 = true := by rfl
private theorem block42 : block 42 = true := by rfl
private theorem block43 : block 43 = true := by rfl
private theorem block44 : block 44 = true := by rfl
private theorem block45 : block 45 = true := by rfl
private theorem block46 : block 46 = true := by rfl
private theorem block47 : block 47 = true := by rfl
private theorem block48 : block 48 = true := by rfl
private theorem block49 : block 49 = true := by rfl
private theorem block50 : block 50 = true := by rfl
private theorem block51 : block 51 = true := by rfl
private theorem block52 : block 52 = true := by rfl
private theorem block53 : block 53 = true := by rfl
private theorem block54 : block 54 = true := by rfl
private theorem block55 : block 55 = true := by rfl
private theorem block56 : block 56 = true := by rfl
private theorem block57 : block 57 = true := by rfl
private theorem block58 : block 58 = true := by rfl
private theorem block59 : block 59 = true := by rfl
private theorem block60 : block 60 = true := by rfl
private theorem block61 : block 61 = true := by rfl
private theorem block62 : block 62 = true := by rfl
private theorem block63 : block 63 = true := by rfl
private theorem block64 : block 64 = true := by rfl
private theorem block65 : block 65 = true := by rfl
private theorem block66 : block 66 = true := by rfl
private theorem block67 : block 67 = true := by rfl
private theorem block68 : block 68 = true := by rfl
private theorem block69 : block 69 = true := by rfl
private theorem block70 : block 70 = true := by rfl
private theorem block71 : block 71 = true := by rfl
private theorem block72 : block 72 = true := by rfl
private theorem block73 : block 73 = true := by rfl
private theorem block74 : block 74 = true := by rfl
private theorem block75 : block 75 = true := by rfl
private theorem block76 : block 76 = true := by rfl
private theorem block77 : block 77 = true := by rfl
private theorem block78 : block 78 = true := by rfl
private theorem block79 : block 79 = true := by rfl
private theorem block80 : block 80 = true := by rfl

private theorem blocks : (List.range 81).all block = true := by
  change [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80].all block = true
  simp only [List.all_cons, List.all_nil, Bool.true_and, block0, block1, block2, block3, block4, block5, block6, block7, block8,
    block9, block10, block11, block12, block13, block14, block15, block16, block17,
    block18, block19, block20, block21, block22, block23, block24, block25, block26,
    block27, block28, block29, block30, block31, block32, block33, block34, block35,
    block36, block37, block38, block39, block40, block41, block42, block43, block44,
    block45, block46, block47, block48, block49, block50, block51, block52, block53,
    block54, block55, block56, block57, block58, block59, block60, block61, block62,
    block63, block64, block65, block66, block67, block68, block69, block70, block71,
    block72, block73, block74, block75, block76, block77, block78, block79, block80]

private theorem permutations (a : Nat) (ha : a < 2187) :
    List.Perm ((successors false a).map (fun q => columnClasses[q]!))
      columnRows[columnClasses[a]!]! := by
  have hb : a / 27 < 81 := by omega
  have hj : a % 27 < 27 := Nat.mod_lt _ (by decide)
  have hblock := List.all_eq_true.mp blocks (a / 27) (List.mem_range.mpr hb)
  have hd := List.all_eq_true.mp hblock (a % 27) (List.mem_range.mpr hj)
  have he : 27 * (a / 27) + a % 27 = a := by omega
  rw [he] at hd
  have hp : List.Perm ((successors false a).map label) columnRows[label a]! :=
    Arithmetic.sameBag_perm _ _ hd
  have hm : (successors false a).map label =
        (successors false a).map (fun q => columnClasses[q]!) := by
    apply List.map_congr_left
    intro q hq
    exact label_eq q ((column_membership a q).mp hq).1
  rwa [hm, label_eq a ha] at hp

end PackedColumns

namespace Successors

private theorem digit_eq (a : Fin 2187) (i : Fin 7) :
    ((code 7).symm a i).val = Arithmetic.digit a.val i.val := rfl

private theorem proper_iff (a : Fin 2187) :
    HardinThinGraphTransport.proper ((code 7).symm a) ↔
      Arithmetic.proper a.val = true := by
  rw [Arithmetic.proper_iff]
  constructor
  · intro hp i hi he
    let j : Fin 6 := ⟨i, hi⟩
    apply hp j
    apply Fin.ext
    simpa only [digit_eq, Fin.val_castSucc, Fin.val_succ, j] using he
  · intro hp j he
    apply hp j.val j.isLt
    exact congrArg Fin.val he

private theorem column_mem (a q : Fin 2187) :
    q ∈ columnSuccessors 6 a ↔ q.val ∈ Arithmetic.successors false a.val := by
  rw [Arithmetic.column_membership]
  have hm :
      q ∈ columnSuccessors 6 a ↔
        ∀ i j : Fin 7, i.val ≤ j.val + 1 ∧ j.val ≤ i.val + 1 →
          (code 7).symm a i ≠ (code 7).symm q j := by
    rw [columnSuccessors, Finset.mem_map_equiv]
    change (code 7).symm q ∈ Fintype.piFinset (fun j : Fin 7 =>
      Finset.univ.filter fun c : Fin 3 => ∀ i : Fin 7,
        i.val ≤ j.val + 1 ∧ j.val ≤ i.val + 1 → (code 7).symm a i ≠ c) ↔ _
    simp only [Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h i j => h j i, fun h j i => h i j⟩
  rw [hm]
  constructor
  · intro h
    refine ⟨q.isLt, ?_⟩
    intro i hi j hj hij hji hEq
    exact h ⟨i,hi⟩ ⟨j,hj⟩ ⟨hij,hji⟩ (Fin.ext hEq)
  · rintro ⟨_, h⟩ i j hij hEq
    exact h i.val i.isLt j.val j.isLt hij.1 hij.2 (congrArg Fin.val hEq)

private theorem word_mem (a q : Fin 2187) :
    q ∈ wordSuccessors true 6 a ↔
      proper ((code 7).symm a) ∧ proper ((code 7).symm q) ∧
      ∀ i j : Fin 7, (i.val + 1 = j.val ∨ j.val + 1 = i.val) →
        (code 7).symm a i ≠ (code 7).symm q j := by
  unfold wordSuccessors
  dsimp only
  split_ifs with hp
  · rw [Finset.mem_map_equiv, Finset.mem_filter]
    change
      ((code 7).symm q ∈ Fintype.piFinset (fun j : Fin 7 =>
        Finset.univ.filter fun c : Fin 3 => ∀ i : Fin 7,
          (i.val + 1 = j.val ∨ j.val + 1 = i.val) → (code 7).symm a i ≠ c) ∧
        proper ((code 7).symm q)) ↔ _
    simp only [Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_univ, true_and, hp]
    exact ⟨fun h => ⟨h.2, fun i j => h.1 j i⟩, fun h => ⟨fun j i => h.2 i j, h.1⟩⟩
  · simp only [Finset.notMem_empty, hp, false_and]

private theorem diagonal_word_mem (a q : Fin 2187) :
    q ∈ wordSuccessors true 6 a ↔ q.val ∈ Arithmetic.successors true a.val := by
  rw [word_mem, Arithmetic.word_membership, proper_iff, proper_iff]
  constructor
  · rintro ⟨ha, hq, h⟩
    refine ⟨q.isLt, ha, hq, ?_⟩
    intro i hi j hj hij he
    exact h ⟨i,hi⟩ ⟨j,hj⟩ hij (Fin.ext he)
  · rintro ⟨_, ha, hq, h⟩
    refine ⟨ha, hq, ?_⟩
    intro i j hij he
    exact h i.val i.isLt j.val j.isLt hij (congrArg Fin.val he)

private def codeValue : Fin 2187 ↪ Nat := ⟨Fin.val, Fin.val_injective⟩

private theorem map_val_eq {s : Finset (Fin 2187)} {l : List Nat}
    (hl : l.Nodup) (bound : ∀ q ∈ l, q < 2187)
    (same : ∀ q : Fin 2187, q ∈ s ↔ q.val ∈ l) :
    s.val.map Fin.val = (l : Multiset Nat) := by
  let t : Finset Nat := ⟨l, Multiset.coe_nodup.mpr hl⟩
  have ht : s.map codeValue = t := by
    ext x
    change (x ∈ s.map codeValue) ↔ x ∈ l
    rw [Finset.mem_map]
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact (same q).mp hq
    · intro hx
      let q : Fin 2187 := ⟨x, bound x hx⟩
      exact ⟨q, (same q).mpr hx, rfl⟩
  exact congrArg Finset.val ht

private theorem column_values (a : Fin 2187) :
    (columnSuccessors 6 a).val.map Fin.val =
      (Arithmetic.successors false a.val : Multiset Nat) :=
  map_val_eq (Arithmetic.successors_nodup false a.val)
    (fun q h => (Arithmetic.column_membership a.val q |>.mp h).1)
    (column_mem a)

private theorem word_values (a : Fin 2187) :
    (wordSuccessors true 6 a).val.map Fin.val =
      (Arithmetic.successors true a.val : Multiset Nat) :=
  map_val_eq (Arithmetic.successors_nodup true a.val)
    (fun q h => (Arithmetic.word_membership a.val q |>.mp h).1)
    (diagonal_word_mem a)

end Successors

private theorem vector_value {α β : Type} [Inhabited β] {n : Nat}
    (v : Vector α n) (f : α → β) (a : Fin n) :
    (v.toArray.map f)[a.val]! = f v[a.val] := by
  have h : a.val < (v.toArray.map f).size := by simp [v.size_toArray, a.isLt]
  exact (getElem!_pos (v.toArray.map f) a.val h).trans (Array.getElem_map f h)

private theorem bag_of_codes {K : Nat}
    (s : Finset (Fin 2187)) (l : List Nat) (h : s.val.map Fin.val = (l : Multiset Nat))
    (a : Fin 2187)
    (classes : Vector (Fin K) 2187) (rows : Vector (List (Fin K)) K)
    (numericClass : Array Nat) (numericRows : Array (List Nat))
    (hc : classes.toArray.map Fin.val = numericClass)
    (hr : rows.toArray.map (List.map Fin.val) = numericRows)
    (perm : List.Perm (l.map fun q => numericClass[q]!) numericRows[numericClass[a.val]!]!) :
    s.val.map (fun q => classes[q.val]) =
      (rows[classes[a.val].val] : Multiset (Fin K)) := by
  apply Multiset.map_injective (f := Fin.val) Fin.val_injective
  rw [Multiset.map_map, Multiset.map_coe]
  have value (q : Fin 2187) : numericClass[q.val]! = (classes[q.val]).val := by
    rw [← hc]
    exact vector_value classes Fin.val q
  have row : numericRows[numericClass[a.val]!]! = (rows[classes[a.val].val]).map Fin.val := by
    rw [value, ← hr]
    exact vector_value rows (List.map Fin.val) classes[a.val]
  have hs : s.val.map (Fin.val ∘ fun q : Fin 2187 => classes[q.val]) =
      (l.map fun q => numericClass[q]! : Multiset Nat) := by
    calc
      _ = s.val.map ((fun q : Nat => numericClass[q]!) ∘ Fin.val) := by
        simp only [Function.comp_def, value]
      _ = _ := by rw [← Multiset.map_map, h, Multiset.map_coe]
  exact hs.trans (Multiset.coe_eq_coe.mpr (row ▸ perm))



/-- The sparse column enumeration verifies the whole multiset of successor
classes for every height-seven ternary code. -/
theorem column_bag
    (classes : Vector (Fin 50) 2187) (rows : Vector (List (Fin 50)) 50)
    (classData : classes.toArray.map Fin.val = Arithmetic.columnClasses)
    (rowData : rows.toArray.map (List.map Fin.val) = Arithmetic.columnRows)
    (a : Fin 2187) :
    (columnSuccessors 6 a).val.map (fun q => classes[q.val]) =
      (rows[classes[a.val].val] : Multiset (Fin 50)) :=
  bag_of_codes _ _ (Successors.column_values a) a classes rows _ _ classData rowData
    (PackedColumns.permutations a.val a.isLt)

/-- The sparse word enumeration verifies the whole multiset of successor
classes for every proper width-seven ternary word. -/
theorem word_bag
    (classes : Vector (Fin 20) 2187) (rows : Vector (List (Fin 20)) 20)
    (classData : classes.toArray.map Fin.val = Arithmetic.wordClasses)
    (rowData : rows.toArray.map (List.map Fin.val) = Arithmetic.wordRows)
    (a : Fin 2187) (hp : proper ((code 7).symm a)) :
    (wordSuccessors true 6 a).val.map (fun q => classes[q.val]) =
      (rows[classes[a.val].val] : Multiset (Fin 20)) :=
  bag_of_codes _ _ (Successors.word_values a) a classes rows _ _ classData rowData
    (Arithmetic.allProperWordPermutations a.val a.isLt ((Successors.proper_iff a).mp hp))

open Arithmetic (powerTable wordRows coefficients)

private theorem coefficients_value (c : Fin 20 → ℤ)
    (coefficients_ordered : coefficients.toList = List.ofFn c) (i : Fin 20) : coefficients[i.val]! = c i := by
  have h : i.val < coefficients.size := by
    rw [Arithmetic.tableShape.2]
    exact i.isLt
  have hlist : i.val < coefficients.toList.length := by simpa using h
  have hofn : i.val < (List.ofFn c).length := by simp
  have he := congrArg (fun xs : List Int => xs[i.val]!) coefficients_ordered
  change coefficients.toList[i.val]! = (List.ofFn c)[i.val]! at he
  rw [getElem!_pos coefficients.toList i.val hlist,
    getElem!_pos (List.ofFn c) i.val hofn] at he
  exact (getElem!_pos coefficients i.val h).trans
    ((Array.getElem_toList hlist).symm.trans (he.trans (List.getElem_ofFn hofn)))

private theorem powers_value (powers : Vector (Vector ℤ 20) 21)
    (powers_ordered : powers.toArray.map Vector.toArray = powerTable) (i : Fin 21) (j : Fin 20) :
    (powerTable[i.val]!)[j.val]! = asPowerTable powers i j := by
  have hi := vector_value powers Vector.toArray i
  rw [powers_ordered] at hi
  rw [hi]
  have hj : j.val < powers[i.val].toArray.size := by simp [j.isLt]
  exact getElem!_pos powers[i.val].toArray j.val hj

private theorem quotientStep_eq (rows : Vector (List (Fin 20)) 20)
    (wordRows_ordered : rows.toArray.map (List.map Fin.val) = wordRows)
    (powers : Vector (Vector ℤ 20) 21)
    (powers_ordered : powers.toArray.map Vector.toArray = powerTable) (i : Fin 20) (j : Fin 20) :
    Arithmetic.quotientStep i.val j.val =
      (quotientTransfer rows).mulVec (asPowerTable powers i.castSucc) j := by
  rw [Arithmetic.quotientStep, ← wordRows_ordered, vector_value, quotient_mulVec,
    Multiset.map_coe, Multiset.sum_coe, List.sum_eq_foldl, List.foldl_map]
  have hp (k : Fin 20) : (powerTable[i.val]!)[k.val]! =
      asPowerTable powers i.castSucc k := powers_value powers powers_ordered i.castSucc k
  simp only [hp, List.foldl_map]

private theorem terminalLag_eq (c : Fin 20 → ℤ)
    (coefficients_ordered : coefficients.toList = List.ofFn c)
    (powers : Vector (Vector ℤ 20) 21)
    (powers_ordered : powers.toArray.map Vector.toArray = powerTable) (j : Fin 20) :
    Arithmetic.terminalLag j.val =
      ∑ k : Fin 20, c k •
        asPowerTable powers ⟨20-(k.val+1), by omega⟩ j := by
  let f (k : Nat) := coefficients[k]! * (powerTable[20-(k+1)]!)[j.val]!
  have hf (k : Fin 20) :
      f k.val = c k • asPowerTable powers ⟨20-(k.val+1), by omega⟩ j := by
    change coefficients[k.val]! * (powerTable[20-(k.val+1)]!)[j.val]! = _
    rw [coefficients_value c coefficients_ordered, smul_eq_mul]
    exact congrArg (c k * ·) (powers_value powers powers_ordered ⟨20-(k.val+1), by omega⟩ j)
  have hr : (List.finRange 20).map (fun k : Fin 20 => k.val) = List.range 20 := by rfl
  simp only [Arithmetic.terminalLag]
  change (List.range 20).foldl (fun z k => z+f k) 0 = _
  rw [← hr, List.foldl_map, ← List.foldl_map, ← List.sum_eq_foldl, ← List.ofFn_eq_map,
    List.sum_ofFn]
  exact Finset.sum_congr rfl (fun k _ => hf k)



/-- The exact power table begins at the all-ones vector, advances by the
quotient matrix at every step, and satisfies the terminal lag relation. -/
theorem word_power_table
    (rows : Vector (List (Fin 20)) 20)
    (rowData : rows.toArray.map (List.map Fin.val) = wordRows)
    (powers : Vector (Vector ℤ 20) 21)
    (powerData : powers.toArray.map Vector.toArray = powerTable)
    (c : Fin 20 → ℤ) (lagData : coefficients.toList = List.ofFn c) :
    asPowerTable powers 0 = 1 ∧
      (∀ i : Fin 20, asPowerTable powers i.succ =
        (quotientTransfer rows).mulVec (asPowerTable powers i.castSucc)) ∧
      asPowerTable powers (Fin.last 20) =
        ∑ j : Fin 20, c j • asPowerTable powers ⟨20 - (j.val + 1), by omega⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · funext j
    exact (powers_value powers powerData 0 j).symm.trans (Arithmetic.initial j.val j.isLt)
  · intro i
    funext j
    exact (powers_value powers powerData i.succ j).symm.trans
      ((Arithmetic.everyStep i.val j.val i.isLt j.isLt).trans
        (quotientStep_eq rows rowData powers powerData i j))
  · funext j
    simp only [Finset.sum_apply, Pi.smul_apply]
    exact (powers_value powers powerData (Fin.last 20) j).symm.trans
      ((Arithmetic.everyTerminalLag j.val j.isLt).trans
        (terminalLag_eq c lagData powers powerData j))

end D5.S3.Combinatorics.TraceAvoidingArrays.HardinSevenCertificate
