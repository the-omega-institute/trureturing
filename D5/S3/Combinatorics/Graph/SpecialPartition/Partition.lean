/- GID: D5/S3/Combinatorics/Graph/SpecialPartition/Partition
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/SpecialPartition/Partition
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Special graph partitions have prescribed sizes and ambient distance bounds, and forcing regions split off from equal-size partitions. -/

import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Order.Partition.Finpartition

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.SpecialPartition

section

open Finset

variable {V : Type*} [DecidableEq V]

/-- All distances are measured in the ambient graph, including when the block
belongs to a partition of a proper subset of the vertices. -/
def BoundedBlock (G : SimpleGraph V) (d : ℕ) (block : Finset V) : Prop :=
  ∀ ⦃u⦄, u ∈ block → ∀ ⦃v⦄, v ∈ block → G.edist u v ≤ (d : ℕ∞)

/-- An equal-size partition with the same ambient distance bound on each block. -/
def GoodEqual (G : SimpleGraph V) (k d : ℕ) {s : Finset V} (P : Finpartition s) : Prop :=
  ∀ block ∈ P.parts, block.card = k ∧ BoundedBlock G d block

/-- A zero remainder gives only full blocks. A positive remainder gives one
block of that size and all the other blocks are full. -/
def SpecialSizes (k : ℕ) {s : Finset V} (P : Finpartition s) : Prop :=
  if s.card % k = 0 then
    ∀ block ∈ P.parts, block.card = k
  else
    ∃ short ∈ P.parts, short.card = s.card % k ∧
      ∀ block ∈ P.parts, block ≠ short → block.card = k

/-- A special graph admits a partition of its entire vertex set into nonempty
blocks with the prescribed sizes and original-graph distance bounds. -/
def IsSpecial [Fintype V] (G : SimpleGraph V) (k d : ℕ) : Prop :=
  0 < k ∧ 0 < d ∧ ∃ P : Finpartition (univ : Finset V),
    SpecialSizes k P ∧ ∀ block ∈ P.parts, BoundedBlock G d block

theorem card_parts_eq_ceilDiv {s : Finset V} {P : Finpartition s} {k : ℕ}
    (hk : 0 < k) (hsize : SpecialSizes k P) : P.parts.card = s.card ⌈/⌉ k := by
  classical
  have ceil_le {m : ℕ} : s.card ⌈/⌉ k ≤ m ↔ s.card ≤ k * m :=
    ceilDiv_le_iff_le_mul hk
  by_cases hr : s.card % k = 0
  · have hfull : ∀ block ∈ P.parts, block.card = k := by
      simpa [SpecialSizes, hr] using hsize
    have hn : s.card = P.parts.card * k := by
      rw [← P.sum_card_parts, sum_congr rfl hfull, sum_const, nsmul_eq_mul, Nat.cast_id]
    apply le_antisymm
    · by_contra! h
      have hle := (ceil_le (m := s.card ⌈/⌉ k)).mp le_rfl
      have hlt := Nat.mul_lt_mul_of_pos_right h hk
      have hlo : P.parts.card * k ≤ (s.card ⌈/⌉ k) * k := calc
        P.parts.card * k = s.card := hn.symm
        _ ≤ _ := by simpa [Nat.mul_comm k] using hle
      exact (not_lt_of_ge hlo) hlt
    · apply ceil_le.mpr
      simpa [Nat.mul_comm k] using hn.le
  · obtain ⟨short, hshort, hcard, hfull⟩ : ∃ short ∈ P.parts,
        short.card = s.card % k ∧ ∀ block ∈ P.parts, block ≠ short → block.card = k := by
      simpa [SpecialSizes, hr] using hsize
    have hsum : ∑ block ∈ P.parts.erase short, block.card =
        (P.parts.erase short).card * k := by
      rw [sum_congr rfl (fun block hb =>
        hfull block (mem_erase.mp hb).2 (mem_erase.mp hb).1), sum_const, nsmul_eq_mul, Nat.cast_id]
    have hn : s.card = (P.parts.erase short).card * k + s.card % k := by
      calc
        s.card = (∑ block ∈ P.parts.erase short, block.card) + short.card := by
          rw [sum_erase_add _ _ hshort, P.sum_card_parts]
        _ = _ := by rw [hsum, hcard]
    have hparts : P.parts.card = (P.parts.erase short).card + 1 :=
      (card_erase_add_one hshort).symm
    apply le_antisymm
    · by_contra! h
      have hle := (ceil_le (m := s.card ⌈/⌉ k)).mp le_rfl
      have hle' : s.card ⌈/⌉ k ≤ (P.parts.erase short).card := by omega
      have hmul := Nat.mul_le_mul_right k hle'
      rw [Nat.mul_comm k] at hle
      omega
    · apply ceil_le.mpr
      rw [Nat.mul_comm k, hparts, Nat.add_mul, Nat.one_mul, hn]
      exact Nat.add_le_add_left (Nat.mod_lt _ hk).le _

end

section

open Finset

variable {V : Type*} [DecidableEq V]

/-- The tip count is expressed by multiplication so this hypothesis includes
both divisibility by `k` and the prescribed quotient for positive `k`. -/
structure ForcingRegion (G : SimpleGraph V) (k d : ℕ)
    (s region tips : Finset V) : Prop where
  region_subset : region ⊆ s
  tips_subset : tips ⊆ region
  card_region : region.card = tips.card * k
  far_outside : ∀ ⦃tip⦄, tip ∈ tips → ∀ ⦃x⦄, x ∈ s → x ∉ region →
    (d : ℕ∞) < G.edist tip x
  far_tips : ∀ ⦃tip⦄, tip ∈ tips → ∀ ⦃other⦄, other ∈ tips → tip ≠ other →
    (d : ℕ∞) < G.edist tip other

/-- The full blocks containing tips exhaust the region. In particular no part
can meet both the region and its outside. -/
theorem forcingRegion_exhaustion {G : SimpleGraph V} {k d : ℕ} {s region tips : Finset V}
    {P : Finpartition s} (hgood : GoodEqual G k d P)
    (hregion : ForcingRegion G k d s region tips) :
    (tips.image P.part).biUnion id = region ∧
    ∀ block ∈ P.parts, block ⊆ region ∨ Disjoint block region := by
  have hmem {tip : V} (htip : tip ∈ tips) : tip ∈ s :=
    hregion.region_subset (hregion.tips_subset htip)
  have hparts : tips.image P.part ⊆ P.parts := by
    intro block hb
    obtain ⟨tip, ht, rfl⟩ := mem_image.mp hb
    exact P.part_mem.mpr (hmem ht)
  have hsubset : (tips.image P.part).biUnion id ⊆ region := by
    intro x hx
    obtain ⟨block, hb, hx⟩ := mem_biUnion.mp hx
    obtain ⟨tip, ht, rfl⟩ := mem_image.mp hb
    by_contra hout
    have hp := P.part_mem.mpr (hmem ht)
    exact (not_lt_of_ge ((hgood _ hp).2 (P.mem_part (hmem ht)) hx))
      (hregion.far_outside ht (P.subset hp hx) hout)
  have hinj : Set.InjOn P.part (↑tips : Set V) := by
    intro tip ht other ho heq
    by_contra hne
    have hother : other ∈ P.part tip := heq.symm ▸ P.mem_part (hmem ho)
    exact (not_lt_of_ge ((hgood _ (P.part_mem.mpr (hmem ht))).2
      (P.mem_part (hmem ht)) hother)) (hregion.far_tips ht ho hne)
  have hcard : ((tips.image P.part).biUnion id).card = region.card := by
    rw [card_biUnion (P.disjoint.subset hparts)]
    simp only [id_eq]
    rw [sum_congr rfl (fun block hb => (hgood block (hparts hb)).1),
      sum_const, nsmul_eq_mul, Nat.cast_id, card_image_of_injOn hinj, hregion.card_region]
  have hexhaust : (tips.image P.part).biUnion id = region :=
    eq_of_subset_of_card_le hsubset hcard.ge
  refine ⟨hexhaust, fun block hb => ?_⟩
  by_cases hd : Disjoint block region
  · exact Or.inr hd
  · obtain ⟨x, hx, hxr⟩ := not_disjoint_iff.mp hd
    rw [← hexhaust] at hxr
    obtain ⟨tipBlock, ht, hxt⟩ := mem_biUnion.mp hxr
    have heq := P.eq_of_mem_parts hb (hparts ht) hx hxt
    exact Or.inl fun y hy => hsubset (mem_biUnion.mpr ⟨tipBlock, ht, heq ▸ hy⟩)

private theorem mem_restrict_iff_of_blocks {s r : Finset V} {P : Finpartition s}
    (hrs : r ⊆ s) (hblocks : ∀ block ∈ P.parts, block ⊆ r ∨ Disjoint block r)
    {block : Finset V} :
    block ∈ (P.restrict hrs).parts ↔ block ∈ P.parts ∧ block ⊆ r := by
  rw [Finpartition.parts_restrict, mem_erase, mem_image]
  constructor
  · rintro ⟨hne, parent, hp, rfl⟩
    rcases hblocks parent hp with hsub | hdisj
    · rw [inf_eq_left.mpr hsub]
      exact ⟨hp, hsub⟩
    · exact (hne (disjoint_iff_inf_le.mp hdisj |>.antisymm bot_le)).elim
  · rintro ⟨hb, hsub⟩
    exact ⟨P.ne_bot hb, block, hb, inf_eq_left.mpr hsub⟩

/-- Every original block lies in exactly one region or wholly in the common
outside. Restricting to these pieces preserves the original blocks and
therefore their sizes and ambient distance bounds. -/
theorem forcingRegions_decompose {ι : Type*} {G : SimpleGraph V}
    {k d : ℕ} {s : Finset V} {P : Finpartition s} (hgood : GoodEqual G k d P)
    (indices : Finset ι) (region tips : ι → Finset V)
    (hregions : ∀ i ∈ indices, ForcingRegion G k d s (region i) (tips i))
    (hdisjoint : (↑indices : Set ι).PairwiseDisjoint region) :
    (∀ block ∈ P.parts, (∃! i, i ∈ indices ∧ block ⊆ region i) ∨
      block ⊆ s \ indices.biUnion region) ∧
    (∀ i (hi : i ∈ indices),
      GoodEqual G k d (P.restrict (hregions i hi).region_subset) ∧
      ∀ block, block ∈ (P.restrict (hregions i hi).region_subset).parts ↔
        block ∈ P.parts ∧ block ⊆ region i) ∧
    ∃ outside : Finpartition (s \ indices.biUnion region),
      GoodEqual G k d outside ∧
      ∀ block, block ∈ outside.parts ↔ block ∈ P.parts ∧ block ⊆ s \ indices.biUnion region := by
  have hside {i : ι} (hi : i ∈ indices) {block : Finset V} (hb : block ∈ P.parts) :
      block ⊆ region i ∨ Disjoint block (region i) :=
    (forcingRegion_exhaustion hgood (hregions i hi)).2 block hb
  have hsplit {block : Finset V} (hb : block ∈ P.parts) :
      (∃! i, i ∈ indices ∧ block ⊆ region i) ∨ block ⊆ s \ indices.biUnion region := by
    by_cases h : ∃ i ∈ indices, block ⊆ region i
    · obtain ⟨i, hi, hsub⟩ := h
      refine Or.inl ⟨i, ⟨hi, hsub⟩, ?_⟩
      rintro j ⟨hj, hsubj⟩
      by_contra hne
      obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts hb
      exact (Finset.disjoint_left.mp (hdisjoint hj hi hne)) (hsubj hx) (hsub hx)
    · refine Or.inr fun x hx => mem_sdiff.mpr ⟨P.subset hb hx, ?_⟩
      intro hinside
      obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hinside
      rcases hside hi hb with hsub | hdisj
      · exact h ⟨i, hi, hsub⟩
      · exact (Finset.disjoint_left.mp hdisj) hx hxi
  have houtside (block : Finset V) (hb : block ∈ P.parts) :
      block ⊆ s \ indices.biUnion region ∨ Disjoint block (s \ indices.biUnion region) := by
    rcases hsplit hb with ⟨i, ⟨hi, hsub⟩, _⟩ | hsub
    · refine Or.inr (Finset.disjoint_left.mpr fun x hx hxout => ?_)
      exact (mem_sdiff.mp hxout).2 (mem_biUnion.mpr ⟨i, hi, hsub hx⟩)
    · exact Or.inl hsub
  have houtsideParts := fun block : Finset V =>
    mem_restrict_iff_of_blocks (P := P) (block := block) sdiff_subset houtside
  refine ⟨fun _ => hsplit, ?_, P.restrict sdiff_subset, ?_, houtsideParts⟩
  · intro i hi
    have hregionParts := fun block : Finset V =>
      mem_restrict_iff_of_blocks (P := P) (block := block) (hregions i hi).region_subset
        (fun _ => hside hi)
    exact ⟨fun block hb => hgood block ((hregionParts block).mp hb).1, hregionParts⟩
  · intro block hb
    exact hgood block ((houtsideParts block).mp hb).1

end

section

open Finset

variable {V ι : Type*} [DecidableEq V] [Fintype V]

/-- A partition of the old region extends by the given attachment partitions,
and the forcing tips allow any ambient partition to be restricted to the old region. -/
theorem goodEqual_univ_iff_old (G : SimpleGraph V) (k d : ℕ)
    (old : Finset V) (indices : Finset ι) (region tips : ι → Finset V)
    (hcover : old ∪ indices.biUnion region = univ)
    (hold : Disjoint old (indices.biUnion region))
    (hdisjoint : (↑indices : Set ι).PairwiseDisjoint region)
    (hregions : ∀ i ∈ indices, ForcingRegion G k d univ (region i) (tips i))
    (localPartition : ∀ i ∈ indices, Finpartition (region i))
    (hlocal : ∀ i (hi : i ∈ indices), GoodEqual G k d (localPartition i hi)) :
    (∃ P : Finpartition (univ : Finset V), GoodEqual G k d P) ↔
      ∃ P : Finpartition old, GoodEqual G k d P := by
  classical
  constructor
  · rintro ⟨P, hP⟩
    obtain ⟨outside, houtside, _⟩ :=
      (forcingRegions_decompose hP indices region tips hregions hdisjoint).2.2
    have heq : (univ : Finset V) \ indices.biUnion region = old := by
      rw [← hcover]
      exact union_sdiff_cancel_right hold
    rw [← heq]
    exact ⟨outside, houtside⟩
  · rintro ⟨P, hP⟩
    let pieces := insert old (indices.image region)
    have hbetween {i : ι} (hi : i ∈ indices) : Disjoint old (region i) :=
      Finset.disjoint_left.mpr fun _ hx hr =>
        (Finset.disjoint_left.mp hold) hx (mem_biUnion.mpr ⟨i, hi, hr⟩)
    have hindep : pieces.SupIndep id := by
      rw [supIndep_iff_pairwiseDisjoint]
      intro a ha b hb hab
      change Disjoint a b
      rcases mem_insert.mp ha with rfl | ha
      · obtain ⟨j, hj, rfl⟩ := mem_image.mp ((mem_insert.mp hb).resolve_left (Ne.symm hab))
        exact hbetween hj
      · obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
        rcases mem_insert.mp hb with rfl | hb
        · exact (hbetween hi).symm
        · obtain ⟨j, hj, rfl⟩ := mem_image.mp hb
          exact hdisjoint hi hj (fun hij => hab (congrArg region hij))
    have hsup : pieces.sup id = (univ : Finset V) := by
      change (insert old (indices.image region)).sup id = univ
      rw [sup_insert, sup_image]
      simpa only [id_eq, Function.comp_id, Function.id_comp, sup_eq_biUnion, sup_eq_union] using hcover
    let coarse := Finpartition.ofErase pieces hindep hsup
    have hpiece (a : Finset V) (ha : a ∈ coarse.parts) :
        ∃ Q : Finpartition a, GoodEqual G k d Q := by
      have hm : a ∈ pieces := (mem_erase.mp ha).2
      rcases mem_insert.mp hm with rfl | hm
      · exact ⟨P, hP⟩
      · obtain ⟨i, hi, rfl⟩ := mem_image.mp hm
        exact ⟨localPartition i hi, hlocal i hi⟩
    let Q (a : Finset V) (ha : a ∈ coarse.parts) : Finpartition a :=
      (hpiece a ha).choose
    refine ⟨coarse.bind Q, fun block hb => ?_⟩
    obtain ⟨a, ha, hblock⟩ := Finpartition.mem_bind.mp hb
    exact (hpiece a ha).choose_spec block hblock

end

open Finset

/-- At divisible order, every special block has the full size. -/
theorem isSpecial_iff_goodEqual_of_dvd {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) {k d : ℕ} (hk : 0 < k) (hd : 0 < d)
    (horder : k ∣ Fintype.card W) :
    IsSpecial H k d ↔
      ∃ P : Finpartition (univ : Finset W), GoodEqual H k d P := by
  have hrem : (univ : Finset W).card % k = 0 := by
    simpa using Nat.mod_eq_zero_of_dvd horder
  constructor
  · rintro ⟨_, _, P, hsizes, hbound⟩
    refine ⟨P, fun B hB => ⟨?_, hbound B hB⟩⟩
    have hfull : ∀ A ∈ P.parts, A.card = k := by
      rw [SpecialSizes, ite_eq_left hrem] at hsizes
      exact hsizes
    exact hfull B hB
  · rintro ⟨P, hgood⟩
    refine ⟨hk, hd, P, ?_, fun B hB => (hgood B hB).2⟩
    rw [SpecialSizes, ite_eq_left hrem]
    exact fun B hB => (hgood B hB).1

end D5.S3.Combinatorics.Graph.SpecialPartition
