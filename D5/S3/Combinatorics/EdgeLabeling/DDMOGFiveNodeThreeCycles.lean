/- GID: D5/S3/Combinatorics/EdgeLabeling/DDMOGFiveNodeThreeCycles
   generality: I
   mirror-B: D5/B/S3/Combinatorics/EdgeLabeling/DDMOGFiveNodeThreeCycles
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Attained minimum common length for three directed cycles with five attachment nodes. -/

import D5.S3.Combinatorics.EdgeLabeling.DDMOGFiveNodeFamilies
import D5.S3.Combinatorics.EdgeLabeling.DDMOGFiveNodeFiveCycles

/-! The three-cycle, five-attachment case of Question 1.10 of arXiv:2611.10196v1. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset
open scoped BigOperators

namespace D5.S3.Combinatorics.EdgeLabeling.DDMOGFiveNodeThreeCycles

open AceskaLortRippergerSparsest14
open DDMOGThreeNodeOrnaments DDMOGThreeNodeOrnaments.OrnamentBlocks
open DDMOGFiveNodeFamilies DDMOGFiveNodeFiveCycles

/-- Three directed cycles with five attachment vertices have minimum common
length seven, attained on the consecutively labeled edgeless base of order five. -/
theorem threeCycles_fiveNode_minimum : IsLeast (fiveNodeLengths 3) 7 := by
  constructor
  · let G : Digraph (Fin 5) := ⊥
    let g (i : Fin 5) : ℤ := i.val + 1
    have hG : Std.Asymm G.Adj := asymm_def.mpr (by simp [G])
    have hg : IsDDMLabeling G g := edgeless_ddm 5
    let e := table (p := 3) (L := 7)
      #v[0, 1, 3, 6, 5, 2, 4,  7, 19, 8, 15, 10, 12, 14,  9, 20, 13, 16, 18, 11, 17]
      (by decide)
    have hL : 3 ≤ 7 := by decide
    obtain ⟨h, hh⟩ := (WeightedSum.exists_cycleLabelAt_iff_attachment hL hG hg).mp
      ⟨oneBased e, (cycleLabelAt_iff (s := 5) hL 5 e).mpr
        ⟨by decide, by unfold Balanced; decide, by decide⟩⟩
    exact ⟨hL, Fin 5, inferInstance, G, g, h, hG, hg, hh⟩
  · rintro L ⟨hL, V, _, G, g, h, hG, hg, hh⟩
    letI : NeZero L := ⟨by omega⟩
    obtain ⟨o, ho⟩ := (WeightedSum.exists_cycleLabelAt_iff_attachment hL hG hg).mpr ⟨h, hh⟩
    obtain ⟨e, rfl⟩ := exists_oneBased ho.1
    obtain ⟨fits, bal, five⟩ := (cycleLabelAt_iff hL _ e).mp ho
    have bounds (k : ℕ) (hk : k ∈ magnitudes (rowWeight e)) :
        0 < k ∧ k ≤ Fintype.card V := by
      obtain ⟨v, _, rfl⟩ := mem_image.mp hk
      exact fits v
    have subset : magnitudes (rowWeight e) ⊆ Icc 1 (Fintype.card V) :=
      fun k hk => mem_Icc.mpr (bounds k hk)
    have hn : 5 ≤ Fintype.card V := by simpa [five] using card_le_card subset
    have enough : 15 ≤ 3 * L := calc
      15 = ∑ k ∈ magnitudes (rowWeight e), 3 := by simp [five]
      _ ≤ ∑ k ∈ magnitudes (rowWeight e), (group (rowWeight e) k).card :=
        sum_le_sum (fun k hk => group_card_ge_three e _ bal hk (bounds k hk).1)
      _ = 3 * L := card_groups e _
    by_contra! short
    rcases (show L = 5 ∨ L = 6 by omega) with rfl | rfl
    · exact fifteen_impossible e _ hn bal five (fun k hk => (bounds k hk).1)
    · have even := even_label_sum_of_balanced e (rowWeight e) (fun v => (fits v).1) bal
      change Even (18 * Fintype.card V + 171) at even
      obtain ⟨k, hk⟩ := even
      omega

end D5.S3.Combinatorics.EdgeLabeling.DDMOGFiveNodeThreeCycles
