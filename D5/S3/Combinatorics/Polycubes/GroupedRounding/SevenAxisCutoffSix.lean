/- GID: D5/S3/Combinatorics/Polycubes/GroupedRounding/SevenAxisCutoffSix
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Polycubes/GroupedRounding/SevenAxisCutoffSix
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=terminal=gid:D5/S3/Combinatorics/Polycubes/GroupedRounding/SevenAxisCutoffSix.seven_axis_cutoff_six; instance=D5/S3/Combinatorics/Polycubes/GroupedRounding/SevenAxisCertificateCore.profileCatalog; result=D5/S3/Combinatorics/Polycubes/GroupedRounding/SevenAxisCutoffSix.seven_axis_cutoff_six
   digest: Six is the least natural uniform physical cutoff for seven bilateral axes. -/
import D5.S3.Combinatorics.Polycubes.GroupedRounding.SortedCoverCutoff
import D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisCertificateReplay
import D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisInventoryBounds
import D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisGroupCorrespondence
import D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisVaryingPattern
import D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisRowOrder
import D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisPairTransport
import D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisProfileTransfer
import Batteries.Tactic.OpenPrivate

/-! Six is the least natural uniform physical cutoff for seven bilateral axes. -/

open D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisCutoffDetails
namespace D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisCutoffSix

open Finset D5.S3.Combinatorics.Polycubes
open GroupedFillTick IntervalGroupedScore IntervalRowFiber MembershipParityFill
open GroupedRounding.FiniteOddRadiusOnset GroupedRounding.SortedCoverCutoff
open GroupedRounding.SixAxisAbsolutePairOptima GroupedRounding.OneExceptionOptima
open GroupedRounding.SixAxisEndpointArithmetic.Certificate
open SevenInventoryCoverage (row_list_bounded exact_sorted_inventory)
open SevenPackedInventory (inventory_bounded)
open PackedGroupCover PhysicalPatternVarying SevenEligibilityPhysical SevenProfileLink
open SevenEligibility (varying_implies_certificate)
open SevenRegularPrice (decode ordinaryAxes pop_eq_card)
open SevenPairFold (cellKey cellKey_min price_entry_bounded)
open SevenExactGap (odd_gap_from_prices)
open SevenExactGap.OddAxisRowParityProbe (oddGridPrice)
open private pair_transport from
  D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisPairTransport


private theorem ordinary_bound (M : Finset (Finset (Fin 7))) (ex : ↥(groups M)) (ordinary : Fin 128)
    (cover : decode ordinary.val = ordinaryAxes M ex) : popFast ordinary.val ≤ 6 := by
  obtain ⟨g, _, hg⟩ := mem_image.mp ex.property
  have notIn : g ∉ ordinaryAxes M ex := by simp [ordinaryAxes, hg]
  have less : (ordinaryAxes M ex).card < (univ : Finset (Fin 7)).card :=
    card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _, fun e => notIn (e ▸ mem_univ g)⟩)
  rw [pop_eq_card, cover]
  simp only [card_univ, Fintype.card_fin] at less
  omega

private theorem block_bounded (packed : Nat) (axis : Fin 7) :
    packedGroup packed axis.val < 128 := by
  unfold packedGroup
  exact SevenPackedGroup.build_mask_bounded _

set_option maxHeartbeats 500000 in
set_option maxRecDepth 8192 in
private theorem one_family {m : Nat} (M : Finset (Finset (Fin 7))) (rows : Fin (m + 1) → ↥M)
    (complete : Function.Surjective rows) (family : Nat)
    (inInventory : family ∈ packedEnumerate 128 ⟨fullMask, 0⟩)
    (full : M = ((unpackRows 128 (minimalPacked family)).map decode).toFinset)
    (ex : ↥(groups M)) (regular : ∀ g, g ≠ ex → (changes (groupMember rows) g).card ≤ 2)
    (varies : ∃ i, groupMember rows i ex ≠ groupMember rows 0 ex)
    (r : Nat) (lower : 6 ≤ r) (upper : r < 32 * 7 + 48) (odd : r % 2 = 1) :
    floorGap M rows (r + 4) = floorGap M rows r := by
  obtain ⟨axis, _, selected⟩ := mem_image.mp ex.property
  let packed := minimalPacked family
  let masks := unpackRows 128 packed
  have familyBound := inventory_bounded family inInventory
  have packedBound : packed < 2^128 := Nat.and_le_left.trans_lt familyBound
  have memBound := row_list_bounded packed packedBound
  have both := both_row_values M rows masks full axis ex selected varies
  have varyMask := packed_varies packed packedBound axis both
  have budget := physical_eligible M rows complete family familyBound axis ex selected full regular
  have cert := varying_implies_certificate family axis
    (List.all_eq_true.mp verifiedInventory family inInventory) varyMask budget
  let group := packedGroup packed axis.val
  let groupAsFin : Fin 128 := ⟨group, block_bounded packed axis⟩
  let ordinary : Fin 128 := ⟨127 ^^^ group, Nat.xor_lt_two_pow (n := 7) (by decide) groupAsFin.isLt⟩
  have groupsEq := ordinary_masks M packed packedBound full axis ex selected
  have axisIn : decode ordinary.val = ordinaryAxes M ex := groupsEq.2
  have sizeEq : popFast group = (axesAt M ex.val).card :=
    (pop_eq_card groupAsFin).trans (congrArg Finset.card groupsEq.1)
  have small := ordinary_bound M ex ordinary axisIn
  have mapsTo (i : Fin (m + 1)) : ∃ a ∈ masks, decode a = (rows i).val :=
    List.mem_map.mp (List.mem_toFinset.mp (full ▸ (rows i).property))
  have onto (a : Nat) (present : a ∈ masks) : ∃ i, decode a = (rows i).val := by
    have inCover : decode a ∈ M := full.symm ▸ List.mem_toFinset.mpr (List.mem_map_of_mem present)
    obtain ⟨i, eq⟩ := complete ⟨decode a, inCover⟩
    exact ⟨i, (congrArg Subtype.val eq).symm⟩
  have memberBit (a : Nat) (i : Fin (m + 1)) (eq : decode a = (rows i).val) :
      groupMember rows i ex = a.testBit axis.val := row_bit M rows axis ex selected a i eq
  let key (layer side : Fin 3) := cellKey ordinary.val axis.val masks side layer
  let real (side : Fin 3) := decoded (key 0 side)
  let grid (e : Fin 2) (side : Fin 3) := decoded (key ⟨e.val + 1, by omega⟩ side)
  have keyBound (layer side : Fin 3) : key layer side < 128 := by
    obtain ⟨a, ha, b, hb, cls, eq⟩ := (cellKey_min ordinary axis masks side layer memBound both).1
    change key layer side = _ at eq
    rw [eq]
    exact price_entry_bounded ordinary ⟨a, memBound a ha⟩ ⟨b, memBound b hb⟩ layer
  have sizeBound : popFast group < 128 := by
    rw [sizeEq]
    have h := card_le_univ (axesAt M ex.val)
    simp only [Fintype.card_fin] at h
    omega
  have decode_eq (n : Nat) : decodePrice n = decoded n := by
    unfold decodePrice decoded
    congr 1
  have sound (radius : Nat) (large : 7 ≤ radius) (oddRadius : radius % 2 = 1) :
      floorGap M rows radius = SevenCatalog.profileGap (popFast group) real grid radius := by
    have prices (layer side : Fin 3) := pair_transport M rows ex masks ordinary axis axisIn memBound
      mapsTo onto memberBit both small layer side radius large
    have hr (side : Fin 3) := prices 0 side
    have hg (e : Fin 2) (side : Fin 3) := prices ⟨e.val + 1, by omega⟩ side
    have fitReal (side : Fin 3) :
        IsLeast (pairCostsWithBits (fun i j => (regularPrice M rows radius ex i j : ℝ))
          (fun j => groupMember rows j ex) (sides side).1 (sides side).2)
          (priceAt radius (real side) : ℝ) := by
      simpa only [ite_true, decode_eq, real, key] using hr side
    have fitGrid (e : Fin 2) (side : Fin 3) :
        IsLeast (pairCostsWithBits (fun i j => (oddGridPrice M rows radius ex (e.val : ℤ) i j : ℝ))
          (fun j => groupMember rows j ex) (sides side).1 (sides side).2)
          (priceAt radius (grid e side) : ℝ) := by
      have nonzero : (⟨e.val + 1, by omega⟩ : Fin 3) ≠ 0 := by
        intro eq
        have h := congrArg Fin.val eq
        simp at h
      simpa only [ite_eq_right nonzero, Fin.val_mk, Nat.add_sub_cancel, grid, key, decode_eq]
        using hg e side
    exact odd_gap_from_prices (by decide) M rows radius oddRadius complete ex regular varies _
      (congrArg (fun n : Nat => (n : ℤ)) sizeEq) real grid fitReal fitGrid
  rw [sound r (by omega) odd, sound (r + 4) (by omega) (by omega)]
  exact certified_profile packed masks axis cert sizeBound keyBound r lower upper odd

theorem seven_axis_cutoff_six : PhysicalCutoff 7 6 := by
  apply (cutoff_window_sorted_weights 7 6).mpr
  intro M m rows ex w q anti sorted represents _ _ bij regular varies r lower upper odd
  obtain ⟨family, membership, full⟩ :=
    exact_sorted_inventory M w q anti sorted represents inventory_bounded
  exact one_family M rows bij.surjective family membership full ex regular varies r lower upper odd
end D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisCutoffSix
