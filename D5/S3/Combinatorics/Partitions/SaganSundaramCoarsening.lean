/- GID: D5/S3/Combinatorics/Partitions/SaganSundaramCoarsening
   generality: G
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Coarsenings correspond to partitions of the blocks. -/

import D5.S3.Combinatorics.Partitions.SaganSundaramPartitionInsertion

/-! A coarsening is a partition of the original block set. -/

open Finset
open scoped BigOperators

namespace SaganMobius
namespace Coarsening

variable {α : Type*} [DecidableEq α] {s : Finset α}

def union (G : Finset (Finset α)) : Finset α := G.sup id

private theorem mem_union {x : α} {G : Finset (Finset α)} :
    x ∈ union G ↔ ∃ B ∈ G, x ∈ B := by simp [union, mem_sup]

private theorem union_mono {G H : Finset (Finset α)} (h : G ⊆ H) : union G ⊆ union H :=
  fun _ hx => mem_union.mpr (let ⟨B, hB, hxB⟩ := mem_union.mp hx; ⟨B, h hB, hxB⟩)

private theorem union_subset_iff (p : Finpartition s)
    {G H : Finset (Finset α)} (hG : G ⊆ p.parts) (hH : H ⊆ p.parts) :
    union G ⊆ union H ↔ G ⊆ H := by
  refine ⟨?_, union_mono⟩
  intro h B hB
  obtain ⟨x, hx⟩ := p.nonempty_of_mem_parts (hG hB)
  obtain ⟨C, hC, hxC⟩ := mem_union.mp (h (mem_union.mpr ⟨B, hB, hx⟩))
  have he := p.part_eq_of_mem (hG hB) hx
  rw [p.part_eq_of_mem (hH hC) hxC] at he
  exact he ▸ hC

private theorem union_inj (p : Finpartition s) {G H : Finset (Finset α)}
    (hG : G ⊆ p.parts) (hH : H ⊆ p.parts) (h : union G = union H) : G = H :=
  Subset.antisymm ((union_subset_iff p hG hH).mp h.le)
    ((union_subset_iff p hH hG).mp h.ge)

/-- Merge the blocks in each part of a partition of the block set. -/
def merge (p : Finpartition s) (r : Finpartition p.parts) : Finpartition s where
  parts := r.parts.image union
  supIndep := by
    apply Set.PairwiseDisjoint.supIndep
    intro B hB C hC hBC
    obtain ⟨G, hG, rfl⟩ := mem_image.mp hB
    obtain ⟨H, hH, rfl⟩ := mem_image.mp hC
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨U, hU, hxU⟩ := mem_union.mp hx
    obtain ⟨V, hV, hxV⟩ := mem_union.mp hy
    have hv := p.part_eq_of_mem (r.le hG hU) hxU
    rw [p.part_eq_of_mem (r.le hH hV) hxV] at hv
    exact (disjoint_left.mp (r.disjoint hG hH (fun h => hBC (congrArg union h)))) (hv ▸ hU) hV
  sup_parts := by
    ext x
    simp only [mem_sup, id_eq, mem_image]
    constructor
    · rintro ⟨_, ⟨G, hG, rfl⟩, hx⟩
      obtain ⟨B, hB, hxB⟩ := mem_union.mp hx
      exact p.le (r.le hG hB) hxB
    · intro hx
      obtain ⟨B, hB, hxB⟩ := p.exists_mem hx
      obtain ⟨G, hG, hBG⟩ := r.exists_mem hB
      exact ⟨union G, ⟨G, hG, rfl⟩, mem_union.mpr ⟨B, hBG, hxB⟩⟩
  bot_notMem := by
    intro h
    obtain ⟨G, hG, he⟩ := mem_image.mp h
    obtain ⟨B, hB⟩ := r.nonempty_of_mem_parts hG
    obtain ⟨x, hx⟩ := p.nonempty_of_mem_parts (r.le hG hB)
    have hm : x ∈ union G := mem_union.mpr ⟨B, hB, hx⟩
    rw [he] at hm
    exact notMem_empty _ hm

theorem le_merge (p : Finpartition s) (r : Finpartition p.parts) : p ≤ merge p r := by
  intro B hB
  obtain ⟨G, hG, hBG⟩ := r.exists_mem hB
  exact ⟨union G, mem_image_of_mem union hG, fun x hx => mem_union.mpr ⟨B, hBG, hx⟩⟩

theorem card_merge (p : Finpartition s) (r : Finpartition p.parts) :
    (merge p r).parts.card = r.parts.card :=
  card_image_of_injOn (fun _ hG _ hH h => union_inj p (r.le hG) (r.le hH) h)

def group (p : Finpartition s) (C : Finset α) : Finset (Finset α) :=
  p.parts.filter (· ⊆ C)

private theorem union_group (p q : Finpartition s) (h : p ≤ q) {C : Finset α}
    (hC : C ∈ q.parts) : union (group p C) = C := by
  ext x
  simp only [mem_union, group, mem_filter]
  refine ⟨fun ⟨B, hB, hx⟩ => hB.2 hx, ?_⟩
  intro hx
  obtain ⟨B, hB, hxB⟩ := p.exists_mem (q.le hC hx)
  obtain ⟨D, hD, hBD⟩ := h hB
  have he := q.part_eq_of_mem hD (hBD hxB)
  rw [q.part_eq_of_mem hC hx] at he
  exact ⟨B, ⟨hB, he ▸ hBD⟩, hxB⟩

/-- Group original blocks according to their containing block in the coarsening. -/
def split (p q : Finpartition s) (h : p ≤ q) : Finpartition p.parts where
  parts := q.parts.image (group p)
  supIndep := by
    apply Set.PairwiseDisjoint.supIndep
    intro G hG H hH hGH
    obtain ⟨C, hC, rfl⟩ := mem_image.mp hG
    obtain ⟨D, hD, rfl⟩ := mem_image.mp hH
    apply disjoint_left.mpr
    intro B hB hB'
    obtain ⟨hp, hBC⟩ := mem_filter.mp hB
    obtain ⟨_, hBD⟩ := mem_filter.mp hB'
    have hand := q.disjoint hC hD (fun e => hGH (congrArg (group p) e))
    obtain ⟨x, hx⟩ := p.nonempty_of_mem_parts hp
    exact disjoint_left.mp hand (hBC hx) (hBD hx)
  sup_parts := by
    ext B
    simp only [mem_sup, id_eq, mem_image]
    refine ⟨fun ⟨_, ⟨C, _, rfl⟩, hB⟩ => (mem_filter.mp hB).1, ?_⟩
    intro hB
    obtain ⟨C, hC, hBC⟩ := h hB
    exact ⟨group p C, ⟨C, hC, rfl⟩, mem_filter.mpr ⟨hB, hBC⟩⟩
  bot_notMem := by
    intro hb
    obtain ⟨C, hC, he⟩ := mem_image.mp hb
    exact q.ne_bot hC (by rw [← union_group p q h hC, he]; rfl)

theorem merge_split (p q : Finpartition s) (h : p ≤ q) : merge p (split p q h) = q := by
  apply Finpartition.ext
  change (q.parts.image (group p)).image union = q.parts
  rw [image_image]
  exact image_congr (fun C hC => union_group p q h hC) |>.trans image_id

private theorem split_merge (p : Finpartition s) (r : Finpartition p.parts) :
    split p (merge p r) (le_merge p r) = r := by
  apply Finpartition.ext
  change (r.parts.image union).image (group p) = r.parts
  rw [image_image]
  refine (image_congr (fun G hG => ?_)).trans image_id
  change group p (union G) = G
  have hsub : group p (union G) ⊆ p.parts := filter_subset _ _
  have hu := union_group p (merge p r) (le_merge p r) (mem_image_of_mem union hG)
  exact union_inj p hsub (r.le hG) hu

/-- All coarsenings of a partition are indexed by ordinary partitions of its parts. -/
def equiv (p : Finpartition s) :
    Finpartition p.parts ≃ {q : Finpartition s // p ≤ q} where
  toFun r := ⟨merge p r, le_merge p r⟩
  invFun q := split p q.val q.property
  left_inv := split_merge p
  right_inv q := Subtype.ext (merge_split p q.val q.property)

/-- Merging parts preserves divisibility of the original block sizes. -/
theorem dvd_card_union (p : Finpartition s) {G : Finset (Finset α)}
    (hG : G ⊆ p.parts) {d : ℕ} (h : ∀ B ∈ p.parts, d ∣ B.card) :
    d ∣ (union G).card := by
  let q := p.ofSubset hG (rfl : G.sup id = union G)
  change d ∣ (G.sup id).card
  rw [← q.sum_card_parts]
  exact dvd_sum fun B hB => h B (hG hB)

end Coarsening
end SaganMobius
