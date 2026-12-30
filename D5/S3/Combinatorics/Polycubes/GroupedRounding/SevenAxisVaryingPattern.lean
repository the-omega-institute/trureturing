/- GID: D5/S3/Combinatorics/Polycubes/GroupedRounding/SevenAxisVaryingPattern
   generality: I
   mirror-B: none(waiver:covered-by-seven-axis-cutoff-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A varying exceptional pattern has both membership values on the minimal cover. -/
import D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisGroupCorrespondence
import D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisThresholdInventory
import D5.S3.Combinatorics.Polycubes.GroupedRounding.FiniteOddRadiusOnset

/-! A varying exceptional pattern has both membership values on the minimal cover. -/

namespace D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisCutoffDetails

open Finset D5.S3.Combinatorics.Polycubes
open GroupedFillTick IntervalGroupedScore IntervalRowFiber MembershipParityFill
open SevenPackedGroup (column_exact)
open SevenInventoryCoverage (unpack_contains row_list_bounded)

namespace PhysicalPatternVarying

theorem row_bit {n : Nat} (M : Finset (Finset (Fin 7))) (rows : Fin (n+1) → ↥M)
    (axis : Fin 7) (ex : ↥(groups M)) (exception : mask M axis = ex.val)
    (a : Nat) (i : Fin (n+1)) (same : SevenPackedGroup.decode a = (rows i).val) :
    groupMember rows i ex = a.testBit axis.val := by
  apply Bool.eq_iff_iff.mpr
  rw [groupMember, decide_eq_true_eq, ← exception, ← same]
  have h : SevenPackedGroup.decode a ∈ M := same ▸ (rows i).property
  rw [mask, mem_filter]
  exact ⟨fun p => (mem_filter.mp p.2).2, fun p => ⟨h, mem_filter.mpr ⟨mem_univ _, p⟩⟩⟩

theorem both_row_values {n : Nat} (M : Finset (Finset (Fin 7))) (rows : Fin (n+1) → ↥M)
    (masks : List Nat) (full : M = (masks.map SevenPackedGroup.decode).toFinset)
    (axis : Fin 7) (ex : ↥(groups M)) (exception : mask M axis = ex.val)
    (varies : ∃ i, groupMember rows i ex ≠ groupMember rows 0 ex) :
    ∀ bit : Bool, ∃ a ∈ masks, a.testBit axis.val = bit := by
  obtain ⟨j, distinct⟩ := varies
  have cover (i : Fin (n+1)) : ∃ a ∈ masks, SevenPackedGroup.decode a = (rows i).val :=
    List.mem_map.mp (List.mem_toFinset.mp (full ▸ (rows i).property))
  obtain ⟨a, ha, root⟩ := cover 0
  obtain ⟨b, hb, next⟩ := cover j
  rw [row_bit M rows axis ex exception a 0 root, row_bit M rows axis ex exception b j next] at distinct
  intro bit
  by_cases h : a.testBit axis.val = bit
  · exact ⟨a, ha, h⟩
  · refine ⟨b, hb, ?_⟩
    cases x : a.testBit axis.val <;> cases y : b.testBit axis.val <;> cases bit <;> simp_all

theorem packed_varies (packed : Nat) (bound : packed < 2^128) (axis : Fin 7)
    (both : ∀ b : Bool, ∃ a ∈ unpackRows 128 packed, a.testBit axis.val = b) :
    let pattern := (columnMasks.map (fun c => c &&& packed))[axis.val]!
    pattern ≠ 0 ∧ pattern ≠ packed := by
  intro pattern
  have idx : axis.val < columnMasks.size := axis.isLt
  have same : pattern = (columnMasks[axis.val]!) &&& packed := by
    change (columnMasks.map (fun c => c &&& packed))[axis.val]! = (columnMasks[axis.val]!) &&& packed
    let signatures : Array Nat := columnMasks.map (fun c => c &&& packed)
    change signatures[axis.val]! = _
    have lt : axis.val < signatures.size := by simpa [signatures] using idx
    rw [getElem!_pos signatures axis.val lt, getElem!_pos columnMasks axis.val idx]
    exact Array.getElem_map (fun c => c &&& packed) lt
  have atBit (a : Fin 128) : pattern.testBit a.val = (a.val.testBit axis.val && packed.testBit a.val) := by
    rw [same, Nat.testBit_and, column_exact]
  obtain ⟨a, ha, aYes⟩ := both true
  obtain ⟨b, hb, bNo⟩ := both false
  let A : Fin 128 := ⟨a, row_list_bounded packed bound a ha⟩
  let B : Fin 128 := ⟨b, row_list_bounded packed bound b hb⟩
  have pA : packed.testBit A.val = true := (unpack_contains _ _ bound _).mp ha
  have pB : packed.testBit B.val = true := (unpack_contains _ _ bound _).mp hb
  constructor
  · intro zero
    have hit : pattern.testBit A.val = true := by rw [atBit A, show A.val.testBit axis.val = true from aYes, pA]; rfl
    simp [zero] at hit
  · intro all
    have miss : pattern.testBit B.val = false := by rw [atBit B, show B.val.testBit axis.val = false from bNo]; rfl
    rw [all, pB] at miss
    contradiction

end PhysicalPatternVarying
end D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisCutoffDetails
