/- GID: D5/S3/Combinatorics/Polycubes/GroupedRounding/SevenAxisInventoryBounds
   generality: I
   mirror-B: none(waiver:covered-by-seven-axis-cutoff-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The seven-axis inventory consists of bounded masks. -/
import Mathlib.Tactic
import D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisCertificateCore

/-! The seven-axis inventory consists of bounded masks. -/

namespace D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisCutoffDetails
namespace SevenPackedInventory

theorem families_bounded (fuel : Nat) (branch : PackedBranch)
    (pBound : branch.pending < 2^128) (iBound : branch.included < 2^128) :
    ∀ family ∈ packedEnumerate fuel branch, family < 2^128 := by
  induction fuel generalizing branch with
  | zero =>
    intro family mem
    by_cases empty : branch.pending = 0
    · have eq : family = branch.included := by simpa [packedEnumerate, empty] using mem
      exact eq ▸ iBound
    · simp [packedEnumerate, empty] at mem
  | succ fuel ih =>
    intro family mem
    by_cases empty : branch.pending = 0
    · have eq : family = branch.included := by simpa [packedEnumerate, empty] using mem
      exact eq ▸ iBound
    · simp only [packedEnumerate, beq_iff_eq, ite_eq_right empty, List.mem_append] at mem
      rcases mem with present | present
      · exact ih (winningBranch branch branch.pending.log2) (Nat.and_le_left.trans_lt pBound)
          (Nat.or_lt_two_pow iBound (Nat.and_le_left.trans_lt pBound)) _ present
      · exact ih (losingBranch branch branch.pending.log2) (Nat.and_le_left.trans_lt pBound) iBound _ present

theorem inventory_bounded :
    ∀ family ∈ packedEnumerate 128 ⟨fullMask, 0⟩, family < 2^128 :=
  families_bounded 128 _ (by decide) (by decide)

end SevenPackedInventory
end D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisCutoffDetails
