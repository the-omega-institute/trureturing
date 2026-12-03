/- GID: D5/S3/Combinatorics/GilLopezWeiner/FiniteSlots
   generality: G
   mirror-B: none(waiver:covered-by-gil-lopez-weiner-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Equivalence of Boolean masks and finite subsets of positions. -/

import D5.S3.Combinatorics.GilLopezWeiner.TupleCounts
import D5.S3.Combinatorics.GilLopezWeiner.DecorationSlots

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace GilLopezWeiner

open Decoration Finset

private theorem mask_count (k : ℕ) (bit : Fin k → Bool) :
    (List.ofFn bit).countP id = (univ.filter fun i => bit i).card := by
  rw [List.ofFn_eq_map, List.countP_map, List.countP_eq_length_filter]
  change ((List.finRange k).filter bit).length = _
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange k).filter _),
    List.toFinset_filter, List.toFinset_finRange]

/-- Boolean masks and subsets of the numbered primitive slots use the same order. -/
def slotsEquivMarkedPositions (k j : ℕ) : Slots k j ≃ MarkedPositions k j where
  toFun mask := by
    let bit (i : Fin k) := mask.val.get (i.cast mask.property.1.symm)
    have h : List.ofFn bit = mask.val := by
      obtain ⟨mask, hlen, _⟩ := mask
      subst k
      exact List.ofFn_get mask
    refine ⟨univ.filter fun i => bit i, mem_powersetCard.mpr ⟨subset_univ _, ?_⟩⟩
    rw [← mask_count, h, mask.property.2]
  invFun positions := by
    let bit (i : Fin k) := decide (i ∈ positions.val)
    have h : univ.filter (fun i => bit i) = positions.val := by
      ext i
      simp [bit]
    refine ⟨List.ofFn bit, List.length_ofFn, ?_⟩
    rw [mask_count, h]
    exact (mem_powersetCard.mp positions.property).2
  left_inv := by
    rintro ⟨mask, hlen, _⟩
    subst k
    apply Subtype.ext
    change List.ofFn (fun i => decide (i ∈ univ.filter (fun i => mask.get i))) = mask
    simp
  right_inv := by
    intro positions
    apply Subtype.ext
    ext i
    simp


end GilLopezWeiner
