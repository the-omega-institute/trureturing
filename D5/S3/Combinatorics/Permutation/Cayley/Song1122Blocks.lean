/- GID: D5/S3/Combinatorics/Permutation/Cayley/Song1122Blocks
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Permutation/Cayley/Song1122Blocks
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Counting position masks with prescribed blocks. -/

module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

namespace Song1122.Threshold

open Finset

variable {α : Type*} [DecidableEq α]

/-- Three disjoint free blocks with prescribed numbers of selected positions,
plus a disjoint block whose positions are all selected. -/
abbrev BlockMask (a b c fixed : Finset α) (i j k : ℕ) :=
  {s : Finset α // s ⊆ a ∪ b ∪ c ∪ fixed ∧ fixed ⊆ s ∧
    (s ∩ a).card = i ∧ (s ∩ b).card = j ∧ (s ∩ c).card = k}

private theorem union_inter_block {s a r : Finset α} (hs : s ⊆ a)
    (hr : Disjoint r a) : (s ∪ r) ∩ a = s := by
  ext x
  simp only [mem_inter, mem_union]
  have hd : x ∈ r → x ∉ a := fun hx ha => Finset.disjoint_left.mp hr hx ha
  constructor
  · rintro ⟨hx | hx, ha⟩
    · exact hx
    · exact (hd hx ha).elim
  · intro hx
    exact ⟨Or.inl hx, hs hx⟩

theorem card_blockMask (a b c fixed : Finset α) (i j k : ℕ)
    (hab : Disjoint a b) (hac : Disjoint a c) (haf : Disjoint a fixed)
    (hbc : Disjoint b c) (hbf : Disjoint b fixed) (hcf : Disjoint c fixed) :
    Nat.card (BlockMask a b c fixed i j k) =
      a.card.choose i * b.card.choose j * c.card.choose k := by
  let e : BlockMask a b c fixed i j k ≃
      ↥(a.powersetCard i) × ↥(b.powersetCard j) × ↥(c.powersetCard k) :=
    { toFun := fun s =>
        ⟨⟨s.1 ∩ a, mem_powersetCard.mpr ⟨inter_subset_right, s.2.2.2.1⟩⟩,
         ⟨s.1 ∩ b, mem_powersetCard.mpr ⟨inter_subset_right, s.2.2.2.2.1⟩⟩,
         ⟨s.1 ∩ c, mem_powersetCard.mpr ⟨inter_subset_right, s.2.2.2.2.2⟩⟩⟩
      invFun := fun ⟨x, y, z⟩ =>
        have hx := mem_powersetCard.mp x.2
        have hy := mem_powersetCard.mp y.2
        have hz := mem_powersetCard.mp z.2
        have ha : Disjoint (y.1 ∪ z.1 ∪ fixed) a := by
          simp only [Finset.disjoint_union_left]
          exact ⟨⟨hab.symm.mono_left hy.1, hac.symm.mono_left hz.1⟩, haf.symm⟩
        have hb : Disjoint (x.1 ∪ z.1 ∪ fixed) b := by
          simp only [Finset.disjoint_union_left]
          exact ⟨⟨hab.mono_left hx.1, hbc.symm.mono_left hz.1⟩, hbf.symm⟩
        have hc : Disjoint (x.1 ∪ y.1 ∪ fixed) c := by
          simp only [Finset.disjoint_union_left]
          exact ⟨⟨hac.mono_left hx.1, hbc.mono_left hy.1⟩, hcf.symm⟩
        ⟨x.1 ∪ y.1 ∪ z.1 ∪ fixed, by
          refine ⟨?_, subset_union_right, ?_, ?_, ?_⟩
          · exact union_subset_union (union_subset_union (union_subset_union hx.1 hy.1) hz.1)
              (Subset.rfl)
          · simpa only [union_assoc] using
              congrArg card (union_inter_block hx.1 ha) |>.trans hx.2
          · simpa only [union_assoc, union_left_comm, union_comm] using
              congrArg card (union_inter_block hy.1 hb) |>.trans hy.2
          · simpa only [union_assoc, union_left_comm, union_comm] using
              congrArg card (union_inter_block hz.1 hc) |>.trans hz.2⟩
      left_inv := fun s => Subtype.ext (by
        ext x
        simp only [mem_union, mem_inter]
        constructor
        · rintro (((h | h) | h) | h)
          · exact h.1
          · exact h.1
          · exact h.1
          · exact s.2.2.1 h
        · intro hx
          have hm := s.2.1 hx
          simp only [mem_union] at hm
          tauto)
      right_inv := fun ⟨x,y,z⟩ => by
        have hx := mem_powersetCard.mp x.2
        have hy := mem_powersetCard.mp y.2
        have hz := mem_powersetCard.mp z.2
        apply Prod.ext
        · apply Subtype.ext
          change (x.1 ∪ y.1 ∪ z.1 ∪ fixed) ∩ a = x.1
          rw [show x.1 ∪ y.1 ∪ z.1 ∪ fixed = x.1 ∪ (y.1 ∪ z.1 ∪ fixed) by ac_rfl]
          exact union_inter_block hx.1 (by
            simp only [Finset.disjoint_union_left]
            exact ⟨⟨hab.symm.mono_left hy.1, hac.symm.mono_left hz.1⟩, haf.symm⟩)
        · apply Prod.ext
          · apply Subtype.ext
            change (x.1 ∪ y.1 ∪ z.1 ∪ fixed) ∩ b = y.1
            rw [show x.1 ∪ y.1 ∪ z.1 ∪ fixed = y.1 ∪ (x.1 ∪ z.1 ∪ fixed) by ac_rfl]
            exact union_inter_block hy.1 (by
              simp only [Finset.disjoint_union_left]
              exact ⟨⟨hab.mono_left hx.1, hbc.symm.mono_left hz.1⟩, hbf.symm⟩)
          · apply Subtype.ext
            change (x.1 ∪ y.1 ∪ z.1 ∪ fixed) ∩ c = z.1
            rw [show x.1 ∪ y.1 ∪ z.1 ∪ fixed = z.1 ∪ (x.1 ∪ y.1 ∪ fixed) by ac_rfl]
            exact union_inter_block hz.1 (by
              simp only [Finset.disjoint_union_left]
              exact ⟨⟨hac.mono_left hx.1, hbc.mono_left hy.1⟩, hcf.symm⟩) }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_prod]
  simp only [Nat.card_eq_fintype_card, Fintype.card_coe, card_powersetCard, mul_assoc]


end Song1122.Threshold
