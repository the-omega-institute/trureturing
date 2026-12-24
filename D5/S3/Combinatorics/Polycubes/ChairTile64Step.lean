/- GID: D5/S3/Combinatorics/Polycubes/ChairTile64Step
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Polycubes/ChairTile64Step
   mirror-E: none(waiver:chairtile64-stencil-readout)
   anchors: []
   utility: none
   digest: The guarded six-direction bitboard stencil reads the bounded voxel neighborhood exactly. -/

import Init.Data.BitVec.Lemmas
import Lean.Elab.Tactic.Omega

set_option autoImplicit false

namespace ChairTile64Step

def step (wall field : BitVec 64) : BitVec 64 :=
  (field ||| ((field &&& 0x7777777777777777) <<< 1) |||
    ((field &&& 0xEEEEEEEEEEEEEEEE) >>> 1) |||
    ((field &&& 0x0FFF0FFF0FFF0FFF) <<< 4) |||
    ((field &&& 0xFFF0FFF0FFF0FFF0) >>> 4) |||
    ((field &&& 0x0000FFFFFFFFFFFF) <<< 16) ||| (field >>> 16)) &&& ~~~wall

private theorem xLow (i : Fin 64) :
    (!decide (i.val < 1) && (0x7777777777777777 : BitVec 64).getLsbD (i.val - 1)) =
      decide (0 < i.val % 4) := by
  have all : ∀ j : Fin 64,
      (!decide (j.val < 1) && (0x7777777777777777 : BitVec 64).getLsbD (j.val - 1)) =
        decide (0 < j.val % 4) := by decide +kernel
  exact all i

private theorem xHigh (i : Fin 64) :
    (0xEEEEEEEEEEEEEEEE : BitVec 64).getLsbD (1 + i.val) =
      decide (i.val % 4 < 3) := by
  have all : ∀ j : Fin 64, (0xEEEEEEEEEEEEEEEE : BitVec 64).getLsbD (1 + j.val) =
      decide (j.val % 4 < 3) := by decide +kernel
  exact all i

private theorem yLow (i : Fin 64) :
    (!decide (i.val < 4) && (0x0FFF0FFF0FFF0FFF : BitVec 64).getLsbD (i.val - 4)) =
      decide (0 < i.val / 4 % 4) := by
  have all : ∀ j : Fin 64,
      (!decide (j.val < 4) && (0x0FFF0FFF0FFF0FFF : BitVec 64).getLsbD (j.val - 4)) =
        decide (0 < j.val / 4 % 4) := by decide +kernel
  exact all i

private theorem yHigh (i : Fin 64) :
    (0xFFF0FFF0FFF0FFF0 : BitVec 64).getLsbD (4 + i.val) =
      decide (i.val / 4 % 4 < 3) := by
  have all : ∀ j : Fin 64, (0xFFF0FFF0FFF0FFF0 : BitVec 64).getLsbD (4 + j.val) =
      decide (j.val / 4 % 4 < 3) := by decide +kernel
  exact all i

private theorem zLow (i : Fin 64) :
    (!decide (i.val < 16) && (0x0000FFFFFFFFFFFF : BitVec 64).getLsbD (i.val - 16)) =
      decide (0 < i.val / 16) := by
  have all : ∀ j : Fin 64,
      (!decide (j.val < 16) && (0x0000FFFFFFFFFFFF : BitVec 64).getLsbD (j.val - 16)) =
        decide (0 < j.val / 16) := by decide +kernel
  exact all i

/-- The scalar update at one voxel, with each incoming neighbor guarded by its coordinate. -/
def voxelStep (wall field : BitVec 64) (i : Fin 64) : Bool :=
  ((field.getLsbD i.val ||
    (decide (0 < i.val % 4) && field.getLsbD (i.val - 1)) ||
    (decide (i.val % 4 < 3) && field.getLsbD (1 + i.val)) ||
    (decide (0 < i.val / 4 % 4) && field.getLsbD (i.val - 4)) ||
    (decide (i.val / 4 % 4 < 3) && field.getLsbD (4 + i.val)) ||
    (decide (0 < i.val / 16) && field.getLsbD (i.val - 16)) ||
    (decide (i.val / 16 < 3) && field.getLsbD (16 + i.val))) && !wall.getLsbD i.val)

/-- Every destination bit of the word update agrees with the scalar open-boundary rule. -/
theorem read_step (wall field : BitVec 64) (i : Fin 64) :
    (step wall field).getLsbD i.val = voxelStep wall field i := by
  have hi : decide (i.val < 64) = true := decide_eq_true i.isLt
  have zHigh :
      field.getLsbD (16 + i.val) = (decide (i.val / 16 < 3) && field.getLsbD (16 + i.val)) := by
    by_cases hz : i.val / 16 < 3
    · simp [hz]
    · have hge : 64 ≤ 16 + i.val := by omega
      simp only [hz, decide_false, Bool.false_and, BitVec.getLsbD_of_ge field _ hge]
  rw [step, voxelStep]
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, hi, Bool.true_and]
  rw [Bool.and_comm (field.getLsbD (i.val - 1)),
    Bool.and_comm (field.getLsbD (i.val - 4)), Bool.and_comm (field.getLsbD (i.val - 16)),
    Bool.and_comm (field.getLsbD (1 + i.val)), Bool.and_comm (field.getLsbD (4 + i.val))]
  rw [← Bool.and_assoc, xLow, ← Bool.and_assoc, yLow, ← Bool.and_assoc, zLow, xHigh, yHigh]
  rw [← zHigh]

end ChairTile64Step
