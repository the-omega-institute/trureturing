/- GID: D5/S0/FiniteGeometry/JohnsonRaviEighteenCertificate
   generality: G
   mirror-B: D5/B/S0/FiniteGeometry/JohnsonRaviEighteenCertificate
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S0/FiniteGeometry/JohnsonRaviEighteenShiftMaximum.result_eighteen; instance=D5/S0/FiniteGeometry/JohnsonRaviEighteenCertificate.rows
   digest: Strong nine-shift deficit profile and checked transverse occupancy inequalities for eighteen shifts. -/

import D5.S0.FiniteGeometry.JohnsonRaviSeventeenCertificate
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Finite min-plus certificate for transverse eighteen-shift cases. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.EighteenCertificate

open scoped BigOperators
open Finset Module
open SeventeenCertificate (tripleResidue)

/-- Target horizontal deficit for eighteen shifts. -/
def eighteenDeficit (r : ZMod 27) : ℕ :=
  18 * r.val + 9 * omittedMin r.val - r.val ^ 2

/-- Strengthened nine-shift cube deficit, indexed by occupancy 0 through 27. -/
def strongNine (m : ℕ) : ℕ :=
  (#[0, 8, 14, 18, 22, 24, 24, 24, 22, 18, 24, 28, 30, 32, 32, 30, 28, 24, 18, 22, 24, 24, 24, 22, 18, 14, 8, 0] : Array ℕ).getD m 0

/-- The horizontal cube bound for a prefix of size `s`. -/
def horizontal (s m : ℕ) : ℕ :=
  match s with
  | 9 => strongNine m
  | 17 => SeventeenCertificate.seventeenDeficit (m : ZMod 27)
  | _ => SeventeenCertificate.horizontal s m

/-- Occupancy multisets (0,1,3) and (24,26,27), with arbitrary slice order. -/
def SevenLowExceptional (a b c : Fin 28) : Prop :=
  (a = 0 ∧ b = 1 ∧ c = 3) ∨ (a = 0 ∧ b = 3 ∧ c = 1) ∨
  (a = 1 ∧ b = 0 ∧ c = 3) ∨ (a = 1 ∧ b = 3 ∧ c = 0) ∨
  (a = 3 ∧ b = 0 ∧ c = 1) ∨ (a = 3 ∧ b = 1 ∧ c = 0) ∨
  (a = 24 ∧ b = 26 ∧ c = 27) ∨ (a = 24 ∧ b = 27 ∧ c = 26) ∨
  (a = 26 ∧ b = 24 ∧ c = 27) ∨ (a = 26 ∧ b = 27 ∧ c = 24) ∨
  (a = 27 ∧ b = 24 ∧ c = 26) ∨ (a = 27 ∧ b = 26 ∧ c = 24)

instance (a b c : Fin 28) : Decidable (SevenLowExceptional a b c) := by
  unfold SevenLowExceptional
  infer_instance

/-- Occupancy multisets (1,1,9) and (18,26,26), with arbitrary slice order. -/
def ElevenExceptional (a b c : Fin 28) : Prop :=
  (a = 1 ∧ b = 1 ∧ c = 9) ∨ (a = 1 ∧ b = 9 ∧ c = 1) ∨
  (a = 9 ∧ b = 1 ∧ c = 1) ∨
  (a = 18 ∧ b = 26 ∧ c = 26) ∨ (a = 26 ∧ b = 18 ∧ c = 26) ∨
  (a = 26 ∧ b = 26 ∧ c = 18)

instance (a b c : Fin 28) : Decidable (ElevenExceptional a b c) := by
  unfold ElevenExceptional
  infer_instance

/-- Local horizontal bound, incorporating the refinements under cap `q`.
The eleven-shift refinement is used only under the terminal cap `q ≤ 8`. -/
def tripleHorizontal (s q : ℕ) (a b c : Fin 28) : ℕ :=
  horizontal s a.val + horizontal s b.val + horizontal s c.val +
    (if (s = 7 ∧ q ≤ 3 ∧ SevenLowExceptional a b c) ∨
        (s = 7 ∧ q ≤ 4 ∧ SeventeenCertificate.Exceptional a b c) ∨
        (s = 11 ∧ ElevenExceptional a b c) then 2 else 0)

private inductive Profile
  | sevenLow | sevenMed | seven | nine | eleven | thirteen | fifteen | seventeen
  deriving DecidableEq

private def Profile.shiftCount : Profile → ℕ
  | .sevenLow | .sevenMed | .seven => 7
  | .nine => 9
  | .eleven => 11
  | .thirteen => 13
  | .fifteen => 15
  | .seventeen => 17

private def Profile.cap : Profile → ℕ
  | .sevenLow => 3
  | .sevenMed => 4
  | _ => 8

private def selectProfile (s q : ℕ) : Profile :=
  match s with
  | 7 => if q ≤ 3 then .sevenLow else if q ≤ 4 then .sevenMed else .seven
  | 9 => .nine
  | 11 => .eleven
  | 13 => .thirteen
  | 15 => .fifteen
  | _ => .seventeen

/-- Rows indexed by exact spread 0 through 8 and residues 0 through 26.
The preregistered probe uses 1000 for unreachable states. -/
private def rows : Profile → Array (Array ℕ)
  | .sevenLow => #[
      #[0, 1000, 1000, 18, 1000, 1000, 30, 1000, 1000, 36, 1000, 1000, 48, 1000, 1000, 48, 1000, 1000, 36, 1000, 1000, 30, 1000, 1000, 18, 1000, 1000],
      #[1000, 6, 12, 1000, 22, 26, 1000, 32, 34, 1000, 40, 44, 1000, 50, 50, 1000, 44, 40, 1000, 34, 32, 1000, 26, 22, 1000, 12, 6],
      #[12, 18, 10, 16, 20, 24, 28, 30, 36, 38, 42, 42, 46, 48, 48, 46, 42, 42, 38, 36, 30, 28, 24, 20, 16, 10, 18],
      #[22, 16, 22, 12, 20, 22, 26, 32, 34, 38, 40, 44, 42, 46, 46, 42, 44, 40, 38, 34, 32, 26, 22, 20, 12, 22, 16],
      #[20, 24, 18, 26, 16, 22, 26, 28, 32, 36, 38, 40, 44, 44, 44, 44, 40, 38, 36, 32, 28, 26, 22, 16, 26, 18, 24],
      #[28, 22, 28, 22, 28, 18, 24, 28, 30, 34, 36, 40, 42, 42, 42, 42, 40, 36, 34, 30, 28, 24, 18, 28, 22, 28, 22],
      #[24, 32, 26, 30, 24, 30, 18, 24, 28, 30, 34, 36, 36, 42, 42, 36, 36, 34, 30, 28, 24, 18, 30, 24, 30, 26, 32],
      #[36, 28, 34, 28, 30, 24, 30, 20, 26, 30, 32, 36, 38, 38, 38, 38, 36, 32, 30, 26, 20, 30, 24, 30, 28, 34, 28],
      #[32, 38, 30, 34, 28, 32, 26, 32, 20, 26, 30, 30, 34, 36, 36, 34, 30, 30, 26, 20, 32, 26, 32, 28, 34, 30, 38]]
  | .sevenMed => #[
      #[0, 1000, 1000, 18, 1000, 1000, 30, 1000, 1000, 36, 1000, 1000, 48, 1000, 1000, 48, 1000, 1000, 36, 1000, 1000, 30, 1000, 1000, 18, 1000, 1000],
      #[1000, 6, 12, 1000, 22, 26, 1000, 32, 34, 1000, 40, 44, 1000, 50, 50, 1000, 44, 40, 1000, 34, 32, 1000, 26, 22, 1000, 12, 6],
      #[12, 18, 10, 16, 20, 24, 28, 30, 36, 38, 42, 42, 46, 48, 48, 46, 42, 42, 38, 36, 30, 28, 24, 20, 16, 10, 18],
      #[22, 16, 22, 12, 18, 22, 26, 32, 34, 38, 40, 44, 42, 46, 46, 42, 44, 40, 38, 34, 32, 26, 22, 18, 12, 22, 16],
      #[20, 24, 18, 24, 16, 22, 26, 28, 32, 36, 38, 40, 44, 44, 44, 44, 40, 38, 36, 32, 28, 26, 22, 16, 24, 18, 24],
      #[28, 22, 28, 22, 28, 18, 24, 28, 30, 34, 36, 40, 42, 42, 42, 42, 40, 36, 34, 30, 28, 24, 18, 28, 22, 28, 22],
      #[24, 30, 26, 30, 24, 30, 18, 24, 28, 30, 34, 36, 36, 42, 42, 36, 36, 34, 30, 28, 24, 18, 30, 24, 30, 26, 30],
      #[34, 28, 34, 28, 30, 24, 30, 20, 26, 30, 32, 36, 38, 38, 38, 38, 36, 32, 30, 26, 20, 30, 24, 30, 28, 34, 28],
      #[32, 36, 30, 34, 28, 32, 26, 32, 20, 26, 30, 30, 34, 36, 36, 34, 30, 30, 26, 20, 32, 26, 32, 28, 34, 30, 36]]
  | .seven => #[
      #[0, 1000, 1000, 18, 1000, 1000, 30, 1000, 1000, 36, 1000, 1000, 48, 1000, 1000, 48, 1000, 1000, 36, 1000, 1000, 30, 1000, 1000, 18, 1000, 1000],
      #[1000, 6, 12, 1000, 22, 26, 1000, 32, 34, 1000, 40, 44, 1000, 50, 50, 1000, 44, 40, 1000, 34, 32, 1000, 26, 22, 1000, 12, 6],
      #[12, 18, 10, 16, 20, 24, 28, 30, 36, 38, 42, 42, 46, 48, 48, 46, 42, 42, 38, 36, 30, 28, 24, 20, 16, 10, 18],
      #[22, 16, 22, 12, 18, 22, 24, 32, 34, 38, 40, 44, 42, 46, 46, 42, 44, 40, 38, 34, 32, 24, 22, 18, 12, 22, 16],
      #[20, 24, 18, 24, 16, 22, 26, 28, 32, 36, 38, 40, 44, 44, 44, 44, 40, 38, 36, 32, 28, 26, 22, 16, 24, 18, 24],
      #[28, 22, 28, 22, 28, 18, 24, 28, 30, 34, 36, 40, 42, 42, 42, 42, 40, 36, 34, 30, 28, 24, 18, 28, 22, 28, 22],
      #[24, 30, 26, 30, 24, 30, 18, 24, 28, 30, 34, 36, 36, 42, 42, 36, 36, 34, 30, 28, 24, 18, 30, 24, 30, 26, 30],
      #[34, 28, 34, 28, 30, 24, 30, 20, 26, 30, 32, 36, 38, 38, 38, 38, 36, 32, 30, 26, 20, 30, 24, 30, 28, 34, 28],
      #[32, 36, 30, 34, 28, 32, 26, 32, 20, 26, 30, 30, 34, 36, 36, 34, 30, 30, 26, 20, 32, 26, 32, 28, 34, 30, 36]]
  | .nine => #[
      #[0, 1000, 1000, 24, 1000, 1000, 42, 1000, 1000, 54, 1000, 1000, 66, 1000, 1000, 66, 1000, 1000, 54, 1000, 1000, 42, 1000, 1000, 24, 1000, 1000],
      #[1000, 8, 16, 1000, 30, 36, 1000, 46, 50, 1000, 58, 62, 1000, 68, 68, 1000, 62, 58, 1000, 50, 46, 1000, 36, 30, 1000, 16, 8],
      #[16, 24, 14, 22, 28, 34, 40, 44, 50, 54, 58, 60, 64, 66, 66, 64, 60, 58, 54, 50, 44, 40, 34, 28, 22, 14, 24],
      #[30, 22, 30, 18, 26, 32, 36, 44, 48, 52, 56, 60, 60, 64, 64, 60, 60, 56, 52, 48, 44, 36, 32, 26, 18, 30, 22],
      #[28, 34, 26, 34, 22, 30, 36, 40, 44, 50, 52, 56, 60, 60, 60, 60, 56, 52, 50, 44, 40, 36, 30, 22, 34, 26, 34],
      #[40, 32, 38, 30, 38, 24, 32, 38, 40, 46, 48, 52, 56, 56, 56, 56, 52, 48, 46, 40, 38, 32, 24, 38, 30, 38, 32],
      #[36, 44, 36, 40, 32, 40, 24, 32, 38, 40, 46, 48, 48, 54, 54, 48, 48, 46, 40, 38, 32, 24, 40, 32, 40, 36, 44],
      #[48, 40, 46, 38, 40, 32, 40, 24, 32, 38, 38, 44, 48, 46, 46, 48, 44, 38, 38, 32, 24, 40, 32, 40, 38, 46, 40],
      #[44, 50, 42, 46, 38, 40, 32, 40, 22, 30, 36, 34, 40, 44, 44, 40, 34, 36, 30, 22, 40, 32, 40, 38, 46, 42, 50]]
  | .eleven => #[
      #[0, 1000, 1000, 30, 1000, 1000, 54, 1000, 1000, 72, 1000, 1000, 84, 1000, 1000, 84, 1000, 1000, 72, 1000, 1000, 54, 1000, 1000, 30, 1000, 1000],
      #[1000, 10, 20, 1000, 38, 46, 1000, 60, 66, 1000, 76, 80, 1000, 86, 86, 1000, 80, 76, 1000, 66, 60, 1000, 46, 38, 1000, 20, 10],
      #[20, 30, 18, 28, 36, 44, 52, 58, 64, 70, 74, 78, 82, 84, 84, 82, 78, 74, 70, 64, 58, 52, 44, 36, 28, 18, 30],
      #[38, 28, 38, 24, 34, 42, 48, 56, 62, 66, 72, 76, 78, 82, 82, 78, 76, 72, 66, 62, 56, 48, 42, 34, 24, 38, 28],
      #[36, 44, 34, 44, 28, 38, 46, 50, 56, 64, 66, 70, 76, 76, 76, 76, 70, 66, 64, 56, 50, 46, 38, 28, 44, 34, 44],
      #[52, 42, 48, 38, 48, 30, 40, 48, 50, 58, 60, 64, 70, 70, 70, 70, 64, 60, 58, 50, 48, 40, 30, 48, 38, 48, 42],
      #[48, 56, 46, 50, 40, 50, 30, 40, 48, 48, 56, 60, 60, 66, 66, 60, 60, 56, 48, 48, 40, 30, 50, 40, 50, 46, 56],
      #[62, 52, 58, 48, 50, 40, 50, 28, 38, 46, 44, 52, 58, 54, 54, 58, 52, 44, 46, 38, 28, 50, 40, 50, 48, 58, 52],
      #[56, 64, 54, 58, 48, 48, 38, 48, 24, 34, 42, 40, 46, 52, 52, 46, 40, 42, 34, 24, 48, 38, 48, 48, 58, 54, 64]]
  | .thirteen => #[
      #[0, 1000, 1000, 36, 1000, 1000, 66, 1000, 1000, 90, 1000, 1000, 108, 1000, 1000, 108, 1000, 1000, 90, 1000, 1000, 66, 1000, 1000, 36, 1000, 1000],
      #[1000, 12, 24, 1000, 46, 56, 1000, 74, 82, 1000, 96, 102, 1000, 112, 112, 1000, 102, 96, 1000, 82, 74, 1000, 56, 46, 1000, 24, 12],
      #[24, 36, 22, 34, 44, 54, 64, 72, 80, 88, 94, 100, 106, 110, 110, 106, 100, 94, 88, 80, 72, 64, 54, 44, 34, 22, 36],
      #[46, 34, 46, 30, 42, 52, 60, 70, 78, 84, 92, 98, 102, 108, 108, 102, 98, 92, 84, 78, 70, 60, 52, 42, 30, 46, 34],
      #[44, 54, 42, 54, 36, 48, 58, 64, 72, 82, 86, 92, 100, 102, 102, 100, 92, 86, 82, 72, 64, 58, 48, 36, 54, 42, 54],
      #[64, 52, 60, 48, 60, 40, 52, 62, 66, 76, 80, 86, 94, 96, 96, 94, 86, 80, 76, 66, 62, 52, 40, 60, 48, 60, 52],
      #[60, 70, 58, 64, 52, 64, 42, 54, 64, 66, 76, 82, 84, 92, 92, 84, 82, 76, 66, 64, 54, 42, 64, 52, 64, 58, 70],
      #[78, 66, 74, 62, 66, 54, 66, 42, 54, 64, 64, 74, 82, 80, 80, 82, 74, 64, 64, 54, 42, 66, 54, 66, 62, 74, 66],
      #[72, 82, 70, 76, 64, 66, 54, 66, 40, 52, 62, 60, 70, 78, 78, 70, 60, 62, 52, 40, 66, 54, 66, 64, 76, 70, 82]]
  | .fifteen => #[
      #[0, 1000, 1000, 42, 1000, 1000, 78, 1000, 1000, 108, 1000, 1000, 132, 1000, 1000, 132, 1000, 1000, 108, 1000, 1000, 78, 1000, 1000, 42, 1000, 1000],
      #[1000, 14, 28, 1000, 54, 66, 1000, 88, 98, 1000, 116, 124, 1000, 138, 138, 1000, 124, 116, 1000, 98, 88, 1000, 66, 54, 1000, 28, 14],
      #[28, 42, 26, 40, 52, 64, 76, 86, 96, 106, 114, 122, 130, 136, 136, 130, 122, 114, 106, 96, 86, 76, 64, 52, 40, 26, 42],
      #[54, 40, 54, 36, 50, 62, 72, 84, 94, 102, 112, 120, 126, 134, 134, 126, 120, 112, 102, 94, 84, 72, 62, 50, 36, 54, 40],
      #[52, 64, 50, 64, 44, 58, 70, 78, 88, 100, 106, 114, 124, 128, 128, 124, 114, 106, 100, 88, 78, 70, 58, 44, 64, 50, 64],
      #[76, 62, 72, 58, 72, 50, 64, 76, 82, 94, 100, 108, 118, 122, 122, 118, 108, 100, 94, 82, 76, 64, 50, 72, 58, 72, 62],
      #[72, 84, 70, 78, 64, 78, 54, 68, 80, 84, 96, 104, 108, 118, 118, 108, 104, 96, 84, 80, 68, 54, 78, 64, 78, 70, 84],
      #[94, 80, 90, 76, 82, 68, 82, 56, 70, 82, 84, 96, 106, 106, 106, 106, 96, 84, 82, 70, 56, 82, 68, 82, 76, 90, 80],
      #[88, 100, 86, 94, 80, 84, 70, 84, 56, 70, 82, 82, 94, 104, 104, 94, 82, 82, 70, 56, 84, 70, 84, 80, 94, 86, 100]]
  | .seventeen => #[
      #[0, 1000, 1000, 48, 1000, 1000, 90, 1000, 1000, 126, 1000, 1000, 156, 1000, 1000, 156, 1000, 1000, 126, 1000, 1000, 90, 1000, 1000, 48, 1000, 1000],
      #[1000, 16, 32, 1000, 62, 76, 1000, 102, 114, 1000, 136, 146, 1000, 164, 164, 1000, 146, 136, 1000, 114, 102, 1000, 76, 62, 1000, 32, 16],
      #[32, 48, 30, 46, 60, 74, 88, 100, 112, 124, 134, 144, 154, 162, 162, 154, 144, 134, 124, 112, 100, 88, 74, 60, 46, 30, 48],
      #[62, 46, 62, 42, 58, 72, 84, 98, 110, 120, 132, 142, 150, 160, 160, 150, 142, 132, 120, 110, 98, 84, 72, 58, 42, 62, 46],
      #[60, 74, 58, 74, 52, 68, 82, 92, 104, 118, 126, 136, 148, 154, 154, 148, 136, 126, 118, 104, 92, 82, 68, 52, 74, 58, 74],
      #[88, 72, 84, 68, 84, 60, 76, 90, 98, 112, 120, 130, 142, 148, 148, 142, 130, 120, 112, 98, 90, 76, 60, 84, 68, 84, 72],
      #[84, 98, 82, 92, 76, 92, 66, 82, 96, 102, 116, 126, 132, 144, 144, 132, 126, 116, 102, 96, 82, 66, 92, 76, 92, 82, 98],
      #[110, 94, 106, 90, 98, 82, 98, 70, 86, 100, 104, 118, 130, 132, 132, 130, 118, 104, 100, 86, 70, 98, 82, 98, 90, 106, 94],
      #[104, 118, 102, 112, 96, 102, 86, 102, 72, 88, 102, 104, 118, 130, 130, 118, 104, 102, 88, 72, 102, 86, 102, 96, 112, 102, 118]]

private def M (p : Profile) (r : ZMod 27) (f : ℕ) : ℕ :=
  ((rows p).getD f #[]).getD r.val 1000

private theorem all_range {n : ℕ} {p : ℕ → Bool}
    (check : (List.range n).all p = true) (i : ℕ) (hi : i < n) : p i = true :=
  List.all_eq_true.mp check i (List.mem_range.mpr hi)

private def localCheck (p : Profile) (a b c : ℕ) : Bool :=
  if ha : a < 28 then
    if hb : b < 28 then
      if hc : c < 28 then
        let a : Fin 28 := ⟨a, ha⟩
        let b : Fin 28 := ⟨b, hb⟩
        let c : Fin 28 := ⟨c, hc⟩
        decide (spread a.val b.val c.val ≤ 8 →
          M p (tripleResidue a b c) (spread a.val b.val c.val) ≤
            tripleHorizontal p.shiftCount p.cap a b c)
      else false
    else false
  else false

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem local_checked (p : Profile) :
    ((List.range 28).all fun a => (List.range 28).all fun b =>
      (List.range 28).all (localCheck p a b)) = true := by
  cases p <;> decide +kernel

private theorem M_le_horizontal (p : Profile) (a b c : Fin 28)
    (hf : spread a.val b.val c.val ≤ 8) :
    M p (tripleResidue a b c) (spread a.val b.val c.val) ≤
      tripleHorizontal p.shiftCount p.cap a b c := by
  have h := all_range (all_range (all_range (local_checked p) a.val a.isLt) b.val b.isLt)
    c.val c.isLt
  simp only [localCheck, dite_eq_left a.isLt, dite_eq_left b.isLt, dite_eq_left c.isLt,
    decide_eq_true_eq] at h
  exact h hf

private def compositionCheck (p : Profile) (f g a b : ℕ) : Bool :=
  decide (f + g ≤ 8 →
    M p ((a : ZMod 27) + (b : ZMod 27)) (f + g) ≤ M p a f + M p b g)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem composition_checked (p : Profile) :
    ((List.range 9).all fun f => (List.range 9).all fun g =>
      (List.range 27).all fun a => (List.range 27).all (compositionCheck p f g a)) = true := by
  cases p <;> decide +kernel

private theorem M_add_le (p : Profile) (r t : ZMod 27) (f g : ℕ) (hfg : f + g ≤ 8) :
    M p (r + t) (f + g) ≤ M p r f + M p t g := by
  have h := all_range (all_range
      (all_range (all_range (composition_checked p) f (by omega)) g (by omega))
      r.val (ZMod.val_lt r)) t.val (ZMod.val_lt t)
  have hle := of_decide_eq_true h hfg
  simpa only [ZMod.natCast_zmod_val] using hle

private theorem M_zero (p : Profile) : M p 0 0 = 0 := by
  cases p <;> decide +kernel

private theorem M_sum_le {ι : Type*} (I : Finset ι) (a b c : ι → Fin 28) (p : Profile)
    (hf : (∑ i ∈ I, spread (a i).val (b i).val (c i).val) ≤ 8) :
    M p (∑ i ∈ I, tripleResidue (a i) (b i) (c i))
        (∑ i ∈ I, spread (a i).val (b i).val (c i).val) ≤
      ∑ i ∈ I, tripleHorizontal p.shiftCount p.cap (a i) (b i) (c i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty, M_zero] using (Nat.le_refl 0)
  | @insert i I hi ih =>
    simp only [Finset.sum_insert hi] at hf ⊢
    exact (M_add_le p _ _ _ _ hf).trans
      (Nat.add_le_add (M_le_horizontal p (a i) (b i) (c i) (by omega)) (ih (by omega)))

private def strictCheck (p : Profile) (r : ZMod 27) (q f : ℕ) : Bool :=
  let h := M p r f
  decide (selectProfile p.shiftCount q = p → q + 1 ≤ min (cyclicDistance r) 9 →
    f ≤ q → h ≤ (p.shiftCount - 1) * q →
    eighteenDeficit r ≤ h + (18 - p.shiftCount) * q)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem strict_checked (p : Profile) :
    ((List.range 27).all fun r => (List.range 9).all fun q =>
      (List.range 9).all (strictCheck p r q)) = true := by
  cases p <;> decide +kernel

private theorem strict_case (p : Profile) (r : ZMod 27) (q f : ℕ)
    (hp : selectProfile p.shiftCount q = p)
    (hq : q + 1 ≤ min (cyclicDistance r) 9) (hf : f ≤ q)
    (hh : M p r f ≤ (p.shiftCount - 1) * q)
    (hstrict : M p r f + (18 - p.shiftCount) * q < eighteenDeficit r) : False := by
  have h := all_range (all_range (all_range (strict_checked p) r.val (ZMod.val_lt r))
    q (by omega)) f (by omega)
  simp only [strictCheck, ZMod.natCast_zmod_val, decide_eq_true_eq] at h
  exact (not_lt_of_ge (h hp hq hf hh)) hstrict

private theorem profile_of_shiftCount (s q : ℕ)
    (hs : s = 7 ∨ s = 9 ∨ s = 11 ∨ s = 13 ∨ s = 15 ∨ s = 17) :
    ∃ p : Profile, p.shiftCount = s ∧ selectProfile s q = p ∧
      ∀ a b c : Fin 28, tripleHorizontal p.shiftCount p.cap a b c = tripleHorizontal s q a b c := by
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · by_cases h3 : q ≤ 3
    · have h4 : q ≤ 4 := by omega
      exact ⟨.sevenLow, rfl, by simp [selectProfile, h3], by
        intro a b c
        simp [tripleHorizontal, Profile.shiftCount, Profile.cap, h3, h4]⟩
    · by_cases h4 : q ≤ 4
      · exact ⟨.sevenMed, rfl, by simp [selectProfile, h3, h4], by
          intro a b c
          simp [tripleHorizontal, Profile.shiftCount, Profile.cap, h3, h4]⟩
      · exact ⟨.seven, rfl, by simp [selectProfile, h3, h4], by
          intro a b c
          simp [tripleHorizontal, Profile.shiftCount, Profile.cap, h3, h4]⟩
  · exact ⟨.nine, rfl, rfl, by intro a b c; simp [tripleHorizontal, Profile.shiftCount]⟩
  · exact ⟨.eleven, rfl, rfl, by intro a b c; simp [tripleHorizontal, Profile.shiftCount]⟩
  · exact ⟨.thirteen, rfl, rfl, by intro a b c; simp [tripleHorizontal, Profile.shiftCount]⟩
  · exact ⟨.fifteen, rfl, rfl, by intro a b c; simp [tripleHorizontal, Profile.shiftCount]⟩
  · exact ⟨.seventeen, rfl, rfl, by intro a b c; simp [tripleHorizontal, Profile.shiftCount]⟩

/-- The local bounds and aggregate spread cap rule out a strict eighteen-shift deficit. -/
theorem strict_deficit_impossible {ι : Type*}
    (I : Finset ι) (a b c : ι → Fin 28) (s q h : ℕ) (r : ZMod 27)
    (hs : s = 7 ∨ s = 9 ∨ s = 11 ∨ s = 13 ∨ s = 15 ∨ s = 17)
    (hr : (∑ i ∈ I, tripleResidue (a i) (b i) (c i)) = r)
    (hh : (∑ i ∈ I, tripleHorizontal s q (a i) (b i) (c i)) ≤ h)
    (hf : (∑ i ∈ I, spread (a i).val (b i).val (c i).val) ≤ q)
    (hq : q + 1 ≤ min (cyclicDistance r) 9)
    (hhq : h ≤ (s - 1) * q)
    (hstrict : h + (18 - s) * q < eighteenDeficit r) : False := by
  let totalSpread := ∑ i ∈ I, spread (a i).val (b i).val (c i).val
  have hSpread : totalSpread ≤ q := hf
  have hEight : totalSpread ≤ 8 := by omega
  obtain ⟨p, hps, hp, hlocal⟩ := profile_of_shiftCount s q hs
  have hM := M_sum_le I a b c p hEight
  simp only [hr, hlocal] at hM
  have hM' : M p r totalSpread ≤ h := hM.trans hh
  exact strict_case p r q totalSpread (by simpa only [hps] using hp) hq hSpread
    (hM'.trans (by simpa only [hps] using hhq))
    ((Nat.add_le_add_right hM' _).trans_lt (by simpa only [hps] using hstrict))

/-- Deficit from the two omitted shifts of a seven-shift plane. -/
private def planeSevenDeficit (m : ℕ) : ℕ := 7 * m + 2 * sixShiftOmittedMin m - m ^ 2

/-- The array is a lower bound for every allocation of occupancy among the three planes. -/
private theorem strongNine_le_plane_cost : ∀ a b c : Fin 10,
    strongNine (a.val + b.val + c.val) ≤
      planeSevenDeficit a.val + planeSevenDeficit b.val + planeSevenDeficit c.val +
        2 * spread a.val b.val c.val := by
  decide +kernel

/-- The maximum of the old nine-shift profile and the rounded average dominates the array. -/
private theorem strongNine_le_independent_comparison : ∀ m : Fin 28,
    strongNine m.val ≤ max (deficitNine (m.val : ZMod 9))
      (2 * ((2 * independentTripleDeficit (m.val : ZMod 27) + 2) / 3)) := by
  decide +kernel

private theorem plane_seven_bound (D C : Finset Plane) (hD : D.card = 7) (hz : 0 ∈ D) :
    shiftTripleCount D C + planeSevenDeficit C.card ≤ 7 * C.card := by
  have h := shiftTripleCount_plane_add_omittedMin_le D C hz
  rw [hD] at h
  have hcap : shiftTripleCount D C ≤ 7 * C.card := by
    rw [shiftTripleCount_eq_sum_shiftCount]
    calc
      _ ≤ ∑ _a ∈ D, C.card := Finset.sum_le_sum fun a _ => shiftCount_le_card C a
      _ = _ := by simp [hD]
  unfold planeSevenDeficit
  omega

private theorem shiftTripleCount_map_equiv {G H : Type*}
    [Add G] [Add H] [DecidableEq G] [DecidableEq H]
    (e : G ≃+ H) (A C : Finset G) :
    shiftTripleCount (A.map e.toEmbedding) (C.map e.toEmbedding) = shiftTripleCount A C := by
  simp only [shiftTripleCount_eq_sum_shiftCount, Finset.sum_map]
  exact Finset.sum_congr rfl fun a _ => shiftCount_map e C a

private theorem plane_slice_upper (D : Finset Plane) (C : Finset Cube)
    (hD : D.card = 7) (hz : 0 ∈ D) :
    shiftTripleCount
      (insertOppositePair (D.map (liftProductShift (AddEquiv.refl Cube))) cubeThird) C +
        strongNine C.card ≤ 9 * C.card := by
  let S := cubeSlice C
  let D₀ := D.map (liftProductShift (AddEquiv.refl Cube))
  have hpos : cubeThird ∉ D₀ := by
    rintro hp
    obtain ⟨a, _, ha⟩ := Finset.mem_map.mp hp
    exact (by decide : (0 : F) ≠ 1) (congrArg Prod.snd ha)
  have hneg : -cubeThird ∉ D₀ := by
    rintro hp
    obtain ⟨a, _, ha⟩ := Finset.mem_map.mp hp
    exact (by decide : (0 : F) ≠ -1) (congrArg Prod.snd ha)
  have hScore :
      shiftTripleCount (insertOppositePair D₀ cubeThird) C =
        shiftTripleCount D (S 0) + shiftTripleCount D (S 1) +
          shiftTripleCount D (S 2) + 2 * shiftCount C cubeThird := by
    rw [shiftTripleCount_eq_sum_shiftCount, sum_insertOppositePair hpos hneg (by decide),
      shiftCount_neg, ← shiftTripleCount_eq_sum_shiftCount]
    dsimp only [D₀]
    rw [shiftTripleCount_liftProductShift, ternary_sum]
    change _ + _ + (shiftTripleCount D (S 0) + shiftTripleCount D (S 1) +
      shiftTripleCount D (S 2)) = _
    omega
  have hcard := cube_card_eq_slices C
  have hthird := cubeThird_le_pairwise_min C
  have hS (z : F) : (S z).card < 10 :=
    ((S z).card_le_univ.trans_eq card_plane).trans_lt (by decide)
  have hocc := strongNine_le_plane_cost
    ⟨(S 0).card, hS 0⟩ ⟨(S 1).card, hS 1⟩ ⟨(S 2).card, hS 2⟩
  have h0 := plane_seven_bound D (S 0) hD hz
  have h1 := plane_seven_bound D (S 1) hD hz
  have h2 := plane_seven_bound D (S 2) hD hz
  change shiftTripleCount (insertOppositePair D₀ cubeThird) C + strongNine C.card ≤ _
  rw [hScore, hcard]
  dsimp only [S] at hocc h0 h1 h2 ⊢
  unfold spread at hocc
  omega

private theorem cube_finrank : Module.finrank F Cube = 3 := by
  rw [← cubeCoordinates.finrank_eq, Module.finrank_fin_fun]

/-- Normalize any ordered independent triple in the cube. -/
private theorem cube_basis_coordinates {u v w : Cube}
    (h : LinearIndependent F ![u, v, w]) :
    ∃ e : Cube ≃ₗ[F] Cube, e u = cubeFirst ∧ e v = cubeSecond ∧ e w = cubeThird := by
  let b := basisOfLinearIndependentOfCardEqFinrank h (by rw [Fintype.card_fin, cube_finrank])
  let e := b.equivFun.trans cubeCoordinates
  have hb (i : Fin 3) : b i = ![u, v, w] i :=
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank h _) i
  have he (i : Fin 3) : e (![u, v, w] i) = cubeCoordinates (Pi.single i 1) := by
    rw [← hb i]
    simp [e]
    funext j
    simp [Finsupp.single_apply, Pi.single_apply, eq_comm]
  exact ⟨e, he 0, he 1, he 2⟩

private theorem independent_triple_bound (C : Finset Cube) {u v w : Cube}
    (h : LinearIndependent F ![u, v, w]) :
    independentTripleDeficit (C.card : ZMod 27) ≤
      2 * ((C.card - shiftCount C u) + (C.card - shiftCount C v) +
        (C.card - shiftCount C w)) := by
  obtain ⟨e, hu, hv, hw⟩ := cube_basis_coordinates h
  let f := e.toAddEquiv
  have hBound := independent_triple_cube (C.map f.toEmbedding)
  change f u = _ at hu
  change f v = _ at hv
  change f w = _ at hw
  rw [Finset.card_map, ← hu, ← hv, ← hw, shiftCount_map, shiftCount_map,
    shiftCount_map] at hBound
  have h₁ := shiftCount_le_card C u
  have h₂ := shiftCount_le_card C v
  have h₃ := shiftCount_le_card C w
  omega

private theorem independent_case (A C : Finset Cube) (hA : A.card = 9)
    (u v w x : Cube)
    (hScore : shiftTripleCount A C = C.card + 2 * shiftCount C u +
      2 * shiftCount C v + 2 * shiftCount C w + 2 * shiftCount C x)
    (huvw : LinearIndependent F ![u, v, w]) (huvx : LinearIndependent F ![u, v, x])
    (huwx : LinearIndependent F ![u, w, x]) (hvwx : LinearIndependent F ![v, w, x]) :
    shiftTripleCount A C + strongNine C.card ≤ 9 * C.card := by
  let m := C.card
  let loss := (m - shiftCount C u) + (m - shiftCount C v) +
      (m - shiftCount C w) + (m - shiftCount C x)
  have hsize : m < 28 := (C.card_le_univ.trans_eq card_cube).trans_lt (by decide)
  have h₁ := independent_triple_bound C huvw
  have h₂ := independent_triple_bound C huvx
  have h₃ := independent_triple_bound C huwx
  have h₄ := independent_triple_bound C hvwx
  have hAvg : (2 * independentTripleDeficit (m : ZMod 27) + 2) / 3 ≤ loss := by
    dsimp [m, loss]
    omega
  have hLoss : shiftTripleCount A C + 2 * loss = 9 * m := by
    have hu := shiftCount_le_card C u
    have hv := shiftCount_le_card C v
    have hw := shiftCount_le_card C w
    have hx := shiftCount_le_card C x
    dsimp [m, loss]
    omega
  have hOld := nine_cube_upper A C hA
  have hcompare := strongNine_le_independent_comparison ⟨m, hsize⟩
  dsimp only [m] at hAvg hLoss hcompare
  omega

private def triplePairs (u v w : Cube) : Finset Cube :=
  insertOppositePair (insertOppositePair (insertOppositePair {0} u) v) w

private theorem map_triplePairs (e : Cube ≃+ Cube) (u v w : Cube) :
    (triplePairs u v w).map e.toEmbedding = triplePairs (e u) (e v) (e w) := by
  simp [triplePairs, Finset.map_insert, Finset.map_singleton]

private theorem basis_pairs_card {u v w : Cube} (h : LinearIndependent F ![u, v, w]) :
    (triplePairs u v w).card = 7 := by
  obtain ⟨e, hu, hv, hw⟩ := cube_basis_coordinates h
  rw [← Finset.card_map e.toAddEquiv.toEmbedding, map_triplePairs]
  change (triplePairs (e u) (e v) (e w)).card = 7
  rw [hu, hv, hw]
  decide

private theorem basis_pairs_score (C : Finset Cube) {u v w : Cube}
    (h : LinearIndependent F ![u, v, w]) :
    shiftTripleCount (triplePairs u v w) C = C.card + 2 * shiftCount C u +
      2 * shiftCount C v + 2 * shiftCount C w := by
  obtain ⟨e, hu, hv, hw⟩ := cube_basis_coordinates h
  let f := e.toAddEquiv
  have hmap := shiftTripleCount_map_equiv f (triplePairs u v w) C
  rw [map_triplePairs] at hmap
  change f u = _ at hu
  change f v = _ at hv
  change f w = _ at hw
  have hAxes (T : Finset Cube) :
      shiftTripleCount (triplePairs cubeFirst cubeSecond cubeThird) T =
        T.card + 2 * shiftCount T cubeFirst + 2 * shiftCount T cubeSecond +
          2 * shiftCount T cubeThird := by
    rw [triplePairs, shiftTripleCount_eq_sum_shiftCount,
      sum_insertOppositePair (by decide) (by decide) (by decide),
      sum_insertOppositePair (by decide) (by decide) (by decide),
      sum_insertOppositePair (by decide) (by decide) (by decide),
      shiftCount_neg, shiftCount_neg, shiftCount_neg, Finset.sum_singleton, shiftCount_zero]
    omega
  rw [hu, hv, hw, hAxes, Finset.card_map, ← hu, ← hv, ← hw,
    shiftCount_map, shiftCount_map, shiftCount_map] at hmap
  exact hmap.symm

private theorem plane_case (A C : Finset Cube) (hA : A.card = 9) {u v w x : Cube}
    (hAx : A = insertOppositePair (triplePairs u v w) x)
    (hbasis : LinearIndependent F ![u, v, x])
    (hw : w ∈ Submodule.span F (Set.range ![u, v])) :
    shiftTripleCount A C + strongNine C.card ≤ 9 * C.card := by
  obtain ⟨e, hu, hv, hx⟩ := cube_basis_coordinates hbasis
  let f := e.toAddEquiv
  let B := triplePairs (e u) (e v) (e w)
  let D := B.image Prod.fst
  have hws : (e w).2 = 0 := by
    let g : Cube →ₗ[F] F := (LinearMap.snd F Plane F).comp e.toLinearMap
    have hspan : Submodule.span F (Set.range ![u, v]) ≤ g.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      fin_cases i <;> simp [g, LinearMap.mem_ker, hu, hv, cubeFirst, cubeSecond]
    exact LinearMap.mem_ker.mp (hspan hw)
  have hB (p : Cube) (hp : p ∈ B) : p.2 = 0 := by
    simp only [B, triplePairs, insertOppositePair, Finset.mem_insert,
      Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [hu, hv, hws, cubeFirst, cubeSecond]
  have hD : D.map (liftProductShift (AddEquiv.refl Cube)) = B := by
    ext p
    simp only [D, Finset.mem_map, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, h⟩
      have heq : (y.1, (0 : F)) = y := Prod.ext rfl (hB y hy).symm
      change (y.1, (0 : F)) = p at h
      rw [heq] at h
      exact h ▸ hy
    · intro hp
      exact ⟨p.1, ⟨p, hp, rfl⟩, Prod.ext rfl (hB p hp).symm⟩
  have hmap : A.map f.toEmbedding = insertOppositePair B cubeThird := by
    rw [hAx, insertOppositePair, Finset.map_insert, Finset.map_insert, map_triplePairs]
    change insert (e x) (insert (e (-x)) B) = _
    rw [map_neg, hx]
  have hpos : cubeThird ∉ B := fun h => (by decide : (1 : F) ≠ 0) (hB _ h)
  have hneg : -cubeThird ∉ B := fun h => (by decide : (-1 : F) ≠ 0) (hB _ h)
  have hne : cubeThird ≠ -cubeThird := by decide
  have hCardB : B.card = 7 := by
    have h := Finset.card_map f.toEmbedding (s := A)
    rw [hmap, hA, insertOppositePair, Finset.card_insert_of_notMem (by simp [hpos, hne]),
      Finset.card_insert_of_notMem hneg] at h
    omega
  have hCardD : D.card = 7 := by rw [← Finset.card_map (liftProductShift (AddEquiv.refl Cube)),
    hD, hCardB]
  have hz : 0 ∈ D := by
    exact Finset.mem_image.mpr ⟨0, by simp [B, triplePairs], rfl⟩
  have h := plane_slice_upper D (C.map f.toEmbedding) hCardD hz
  rw [hD, ← hmap, shiftTripleCount_map_equiv, Finset.card_map] at h
  exact h

private theorem pair_independent_of_triple {u v w : Cube}
    (h : LinearIndependent F ![u, v, w]) (i j : Fin 3) (hij : i ≠ j) :
    LinearIndependent F ![![u, v, w] i, ![u, v, w] j] := by
  have hinj : Function.Injective (![i, j] : Fin 2 → Fin 3) := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact (hij hab).elim
    · exact (hij hab.symm).elim
    · rfl
  convert h.comp ![i, j] hinj using 1
  funext k
  fin_cases k <;> rfl

private theorem mem_pair_span_of_dependent {u v w : Cube}
    (huv : LinearIndependent F ![u, v]) (h : ¬ LinearIndependent F ![u, v, w]) :
    w ∈ Submodule.span F (Set.range ![u, v]) := by
  by_contra hw
  apply h
  convert huv.finSnoc hw using 1
  funext i
  fin_cases i <;> rfl

private theorem exists_basis_of_shifts (A : Finset Cube)
    (hspan : Submodule.span F (A : Set Cube) = ⊤) :
    ∃ u v w : Cube, u ∈ A ∧ v ∈ A ∧ w ∈ A ∧ LinearIndependent F ![u, v, w] := by
  have hbasis := Submodule.exists_fun_fin_finrank_span_eq F (A : Set Cube)
  have hrank : Module.finrank F (Submodule.span F (A : Set Cube)) = 3 := by
    rw [hspan, finrank_top, cube_finrank]
  rw [hrank] at hbasis
  obtain ⟨a, ha, _, hli⟩ := hbasis
  refine ⟨a 0, a 1, a 2, ha 0, ha 1, ha 2, ?_⟩
  convert hli using 1
  funext i
  fin_cases i <;> rfl

/-- Nine symmetric shifts spanning the cube obey the strong occupancy profile. -/
theorem nine_cube_strong_upper (A C : Finset Cube) (hA : A.card = 9)
    (hzero : 0 ∈ A) (hneg : ∀ a ∈ A, -a ∈ A)
    (hspan : Submodule.span F (A : Set Cube) = ⊤) :
    shiftTripleCount A C + strongNine C.card ≤ 9 * C.card := by
  obtain ⟨u, v, w, hu, hv, hw, hUVW⟩ := exists_basis_of_shifts A hspan
  let S := triplePairs u v w
  have hS : S ⊆ A := by
    simp [S, triplePairs, insertOppositePair, Finset.insert_subset_iff, hzero, hu, hv, hw,
      hneg u hu, hneg v hv, hneg w hw]
  have hSCard : S.card = 7 := basis_pairs_card hUVW
  obtain ⟨x, hx⟩ := Finset.sdiff_nonempty_of_card_lt_card
    (show S.card < A.card by omega)
  obtain ⟨hxA, hxS⟩ := Finset.mem_sdiff.mp hx
  have hSNeg : ∀ a ∈ S, -a ∈ S := by
    intro a ha
    exact neg_mem_insertOppositePair
      (fun _ hb => neg_mem_insertOppositePair
        (fun _ hc => neg_mem_insertOppositePair (by simp) hc) hb) ha
  have hnxS : -x ∉ S := fun hn => hxS (by simpa using hSNeg _ hn)
  have hne : x ≠ -x := by
    have h := (by decide : ∀ a : Cube, a = -a → a = 0) x
    exact fun he => hxS (by simp [S, triplePairs, h he])
  have hAx : A = insertOppositePair S x := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · simp only [insertOppositePair, Finset.insert_subset_iff]
      exact ⟨hxA, hneg x hxA, hS⟩
    · rw [insertOppositePair, Finset.card_insert_of_notMem (by simp [hxS, hne]),
        Finset.card_insert_of_notMem hnxS, hSCard, hA]
  have hScore : shiftTripleCount A C = C.card + 2 * shiftCount C u +
      2 * shiftCount C v + 2 * shiftCount C w + 2 * shiftCount C x := by
    rw [hAx, shiftTripleCount_eq_sum_shiftCount, sum_insertOppositePair hxS hnxS hne,
      shiftCount_neg, ← shiftTripleCount_eq_sum_shiftCount]
    change _ + _ + shiftTripleCount (triplePairs u v w) C = _
    rw [basis_pairs_score C hUVW]
    omega
  have hUV : LinearIndependent F ![u, v] := pair_independent_of_triple hUVW 0 1 (by decide)
  have hUW : LinearIndependent F ![u, w] := pair_independent_of_triple hUVW 0 2 (by decide)
  have hVW : LinearIndependent F ![v, w] := pair_independent_of_triple hUVW 1 2 (by decide)
  by_cases hUVX : LinearIndependent F ![u, v, x]
  · by_cases hUWX : LinearIndependent F ![u, w, x]
    · by_cases hVWX : LinearIndependent F ![v, w, x]
      · exact independent_case A C hA u v w x hScore hUVW hUVX hUWX hVWX
      · have hbasis : LinearIndependent F ![v, w, u] := by
          convert hUVW.comp ![1, 2, 0] (by decide : Function.Injective (![1, 2, 0] : Fin 3 → Fin 3)) using 1
          funext i
          fin_cases i <;> rfl
        refine plane_case A C hA (u := v) (v := w) (w := x) (x := u)
          ?_ hbasis (mem_pair_span_of_dependent hVW hVWX)
        rw [hAx]
        ext a
        simp only [S, triplePairs, insertOppositePair, Finset.mem_insert, Finset.mem_singleton]
        simp only [or_left_comm]
    · have hbasis : LinearIndependent F ![u, w, v] := by
        convert hUVW.comp ![0, 2, 1] (by decide : Function.Injective (![0, 2, 1] : Fin 3 → Fin 3)) using 1
        funext i
        fin_cases i <;> rfl
      refine plane_case A C hA (u := u) (v := w) (w := x) (x := v)
        ?_ hbasis (mem_pair_span_of_dependent hUW hUWX)
      rw [hAx]
      ext a
      simp only [S, triplePairs, insertOppositePair, Finset.mem_insert, Finset.mem_singleton]
      simp only [or_left_comm]
  · refine plane_case A C hA (u := u) (v := v) (w := x) (x := w)
      ?_ hUVW (mem_pair_span_of_dependent hUV hUVX)
    rw [hAx]
    ext a
    simp only [S, triplePairs, insertOppositePair, Finset.mem_insert, Finset.mem_singleton]
    simp only [or_left_comm]

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.EighteenCertificate
