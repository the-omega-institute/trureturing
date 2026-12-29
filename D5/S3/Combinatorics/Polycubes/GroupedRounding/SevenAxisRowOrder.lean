/- GID: D5/S3/Combinatorics/Polycubes/GroupedRounding/SevenAxisRowOrder
   generality: I
   mirror-B: none(waiver:covered-by-seven-axis-cutoff-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: An eligible physical row listing passes the packed order filter. -/
import D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisGroupCorrespondence
import D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisCertificateEligibility
import D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisThresholdInventory
import D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisProjectionBudget
import D5.S3.Combinatorics.Polycubes.GroupedRounding.FiniteOddRadiusOnset

/-! An eligible physical row listing passes the packed order filter. -/

namespace D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisCutoffDetails

open Finset D5.S3.Combinatorics.Polycubes
open GroupedFillTick IntervalGroupedScore IntervalRowFiber MembershipParityFill
open SevenBudget (readMask verticesOf mem_vertices)
open SevenInventoryCoverage (encode encode_bound decode_encode unpack_contains row_list_bounded)
open SevenEligibility
open SevenPackedGroup
set_option maxHeartbeats 500000

namespace SevenEligibilityPhysical

theorem sequence_mask_exact {n : Nat} (M : Finset (Finset (Fin 7))) (rows : Fin (n+1) → ↥M)
    (complete : Function.Surjective rows) (packed : Nat) (bounded : packed < 2^128)
    (full : M = ((unpackRows 128 packed).map decode).toFinset) :
    let codes (i : Fin (n+1)) : Fin 128 := ⟨encode (rows i).val, encode_bound _⟩
    univ.image codes = verticesOf packed := by
  intro codes
  ext a
  rw [mem_image, mem_vertices]
  constructor
  · rintro ⟨i, _, rfl⟩
    have row : (rows i).val ∈ ((unpackRows 128 packed).map decode).toFinset := full ▸ (rows i).property
    obtain ⟨mask, member, eq⟩ := List.mem_map.mp (List.mem_toFinset.mp row)
    let m : Fin 128 := ⟨mask, row_list_bounded packed bounded _ member⟩
    have same : m.val = (codes i).val := by
      have h := congrArg encode eq
      change encode (SevenInventoryCoverage.decode m.val) = (codes i).val at h
      rwa [SevenInventoryCoverage.encode_decode] at h
    rw [← same]
    exact (unpack_contains _ _ bounded _).mp member
  · intro bit
    have found := (unpack_contains _ _ bounded _).mpr bit
    have present : decode a.val ∈ M := full.symm ▸ List.mem_toFinset.mpr (List.mem_map_of_mem found)
    obtain ⟨i, hi⟩ := complete ⟨decode a.val, present⟩
    exact ⟨i, mem_univ _, Fin.ext (by
      change encode (rows i).val = a.val
      rw [congrArg Subtype.val hi]
      exact SevenInventoryCoverage.encode_decode a)⟩

private theorem membership_as_bits {n : Nat} (M : Finset (Finset (Fin 7))) (rows : Fin (n+1) → ↥M)
    (axis : Fin 7) (i : Fin (n+1)) :
    groupMember rows i ⟨mask M axis, mem_image_of_mem _ (mem_univ axis)⟩ =
      (encode (rows i).val).testBit axis.val := by
  have read : axis ∈ decode (encode (rows i).val) ↔ axis ∈ (rows i).val := by
    change axis ∈ SevenInventoryCoverage.decode _ ↔ _
    rw [decode_encode]
  apply Bool.eq_iff_iff.mpr
  simpa [groupMember, mask, (rows i).property, decode] using read.symm

theorem physical_eligible {n : Nat} (M : Finset (Finset (Fin 7))) (rows : Fin (n+1) → ↥M)
    (complete : Function.Surjective rows) (family : Nat) (familyBound : family < 2^128)
    (axis : Fin 7) (ex : ↥(groups M)) (selected : mask M axis = ex.val)
    (full : M = ((unpackRows 128 (minimalPacked family)).map decode).toFinset)
    (regular : ∀ g, g ≠ ex → (changes (groupMember rows) g).card ≤ 2) :
    let packed := minimalPacked family
    let signatures := columnMasks.map (fun column => column &&& packed)
    axisBudgetPasses packed (ordinaryMask signatures axis.val) = true := by
  intro packed signatures
  have bounded : packed < 2^128 := Nat.and_le_left.trans_lt familyBound
  let codes (i : Fin (n+1)) : Fin 128 := ⟨encode (rows i).val, encode_bound _⟩
  have image : univ.image codes = verticesOf packed := sequence_mask_exact M rows complete packed bounded full
  apply packed_seq_eligible packed bounded codes image axis
  intro g ⟨a, ha, different⟩
  let group : ↥(groups M) := ⟨mask M g, mem_image_of_mem _ (mem_univ g)⟩
  have hgroup : group ≠ ex := by
    intro eq
    have agrees : mask M axis = mask M g := selected.trans (congrArg Subtype.val eq).symm
    have bit := (PackedGroupCover.packed_pattern_eq M packed bounded full axis g).mpr agrees
    exact different (((exceptional_mask_sound packed bounded axis g).mp bit)
      a ((mem_vertices packed a).mp ha)).symm
  have h := regular group hgroup
  have identity : (univ.filter (fun i : Fin n => readMask (codes i.castSucc) g ≠ readMask (codes i.succ) g)) =
      changes (groupMember rows) group := by
    unfold changes
    apply Finset.filter_congr
    intro i _
    simp only [group, membership_as_bits, readMask, codes]
  rwa [identity]

end SevenEligibilityPhysical
end D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisCutoffDetails
