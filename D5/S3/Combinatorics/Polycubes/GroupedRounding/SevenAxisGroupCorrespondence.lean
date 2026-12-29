/- GID: D5/S3/Combinatorics/Polycubes/GroupedRounding/SevenAxisGroupCorrespondence
   generality: I
   mirror-B: none(waiver:covered-by-seven-axis-cutoff-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Packed column masks recover the exceptional group and the ordinary axes. -/
import D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisMembershipMasks
import D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisThresholdInventory
import D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisRegularPrices
import D5.S3.Combinatorics.Polycubes.GroupedRounding.FiniteOddRadiusOnset

/-! Packed column masks recover the exceptional group and the ordinary axes. -/

namespace D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisCutoffDetails

open Finset D5.S3.Combinatorics.Polycubes
open GroupedFillTick IntervalGroupedScore IntervalRowFiber MembershipParityFill
open SevenPackedGroup
open GroupedRounding.SixAxisCutoffSix (ordinaryAxes)
open SevenRegularPrice (mem_ordinaryAxes)
set_option maxHeartbeats 900000

namespace PackedGroupCover

theorem packed_pattern_eq (M : Finset (Finset (Fin 7))) (packed : Nat)
    (bound : packed < 2^128) (full : M = ((unpackRows 128 packed).map SevenPackedGroup.decode).toFinset)
    (axis j : Fin 7) :
    (packedGroup packed axis.val).testBit j.val = true ↔ mask M axis = mask M j := by
  rw [exceptional_mask_sound packed bound axis j]
  have covers : ∀ a : Fin 128, packed.testBit a.val = true ↔ SevenPackedGroup.decode a.val ∈ M := by
    intro a
    constructor
    · intro bit
      rw [full]
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨a.val,
        (SevenInventoryCoverage.unpack_contains _ _ bound _).mpr bit, rfl⟩)
    · intro row
      rw [full, List.mem_toFinset, List.mem_map] at row
      obtain ⟨b, hb, eq⟩ := row
      let b' : Fin 128 := ⟨b, SevenInventoryCoverage.row_list_bounded packed bound b hb⟩
      have same : b' = a := by
        apply Fin.ext
        have h := congrArg SevenInventoryCoverage.encode eq
        change SevenInventoryCoverage.encode (SevenPackedGroup.decode b'.val) =
          SevenInventoryCoverage.encode (SevenPackedGroup.decode a.val) at h
        rwa [SevenInventoryCoverage.encode_decode, SevenInventoryCoverage.encode_decode] at h
      exact same ▸ (SevenInventoryCoverage.unpack_contains _ _ bound _).mp hb
  constructor
  · intro agrees
    ext row
    have rep : SevenPackedGroup.decode (SevenInventoryCoverage.encode row) = row :=
      SevenInventoryCoverage.decode_encode row
    simp only [mask, mem_filter]
    apply and_congr_right
    intro present
    let a : Fin 128 := ⟨SevenInventoryCoverage.encode row, SevenInventoryCoverage.encode_bound row⟩
    have same : a.val.testBit axis.val = a.val.testBit j.val :=
      agrees a ((covers a).mpr (rep ▸ present))
    have h : axis ∈ decode a.val ↔ j ∈ decode a.val := by
      simp only [decode, mem_filter, mem_univ, true_and, same]
    exact rep ▸ h
  · intro same a selected
    have member := (covers a).mp selected
    have h := Finset.ext_iff.mp same (SevenPackedGroup.decode a.val)
    rw [mask, mask, mem_filter, mem_filter] at h
    simp only [member, true_and] at h
    simp only [decode, mem_filter, mem_univ, true_and] at h
    exact Bool.eq_iff_iff.mpr h

theorem ordinary_masks (M : Finset (Finset (Fin 7))) (packed : Nat)
    (bound : packed < 2^128) (full : M = ((unpackRows 128 packed).map SevenPackedGroup.decode).toFinset)
    (axis : Fin 7) (exception : ↥(groups M)) (which : mask M axis = exception.val) :
    let block := packedGroup packed axis.val
    decode block = axesAt M exception.val ∧ decode (127 ^^^ block) = ordinaryAxes M exception := by
  intro block
  have bits (g : Fin 7) : block.testBit g.val = true ↔ mask M g = exception.val := by
    rw [show block = packedGroup packed axis.val from rfl, packed_pattern_eq M packed bound full, which, eq_comm]
  have ones (g : Fin 7) : (127 : Nat).testBit g.val = true :=
    (Nat.testBit_two_pow_sub_one 7 g.val).trans (decide_eq_true g.isLt)
  constructor
  · ext g
    simpa [decode, axesAt] using bits g
  · ext g
    simp only [decode, mem_ordinaryAxes, mem_filter, mem_univ, true_and, Nat.testBit_xor, ones]
    cases h : block.testBit g.val <;> simpa [h] using not_congr (bits g)

end PackedGroupCover
end D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisCutoffDetails
