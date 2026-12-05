/- GID: D5/S3/Combinatorics/EdgeLabeling/DDMOGFiveNodeSixCycleCounts
   generality: I
   mirror-B: D5/B/S3/Combinatorics/EdgeLabeling/DDMOGFiveNodeSixCycleCounts
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Attained minimum count of directed six-cycles with five attachment vertices. -/

import D5.S3.Combinatorics.EdgeLabeling.DDMOGFiveNodeCycleCounts
import D5.S3.Combinatorics.EdgeLabeling.DDMOGFiveNodeThreeCycles

/-! The length-six, five-attachment case of Question 1.9 of arXiv:2611.10196v1. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset

namespace D5.S3.Combinatorics.EdgeLabeling.DDMOGFiveNodeSixCycleCounts

open AceskaLortRippergerSparsest14
open DDMOGThreeNodeOrnaments DDMOGThreeNodeOrnaments.OrnamentBlocks
open DDMOGFiveNodeCycleCounts DDMOGFiveNodeThreeCycles

/-- The minimum number of directed six-cycles in an unshifted five-node
ornament is four, attained on the consecutively labeled edgeless base of order five. -/
theorem fiveNode_sixCycle_minimum_count : IsLeast (fiveNodeCycleCounts 6) 4 := by
  constructor
  · let G : Digraph (Fin 5) := ⊥
    let g (i : Fin 5) : ℤ := i.val + 1
    have hG : Std.Asymm G.Adj := asymm_def.mpr (by simp [G])
    have hg : IsDDMLabeling G g := edgeless_ddm 5
    -- Each row lists the cyclic labels minus six.
    let e := table (p := 4) (L := 6)
      #v[0, 2, 5, 3, 1, 7,
         18, 22, 21, 23, 19, 20,
         4, 6, 8, 11, 9, 10,
         12, 14, 13, 17, 15, 16]
      (by decide)
    have hL : 3 ≤ 6 := by decide
    obtain ⟨h, hh⟩ := (WeightedSum.exists_cycleLabelAt_iff_attachment hL hG hg).mp
      ⟨oneBased e, (cycleLabelAt_iff (s := 5) hL 5 e).mpr
        ⟨by decide, by unfold Balanced; decide, by decide⟩⟩
    exact ⟨hL, Fin 5, inferInstance, G, g, h, hG, hg, hh⟩
  · intro p feasible
    have witness := feasible
    rcases witness with ⟨hL, V, _, G, g, h, hG, hg, hh⟩
    obtain ⟨o, ho⟩ :=
      (WeightedSum.exists_cycleLabelAt_iff_attachment hL hG hg).mpr ⟨h, hh⟩
    obtain ⟨e, rfl⟩ := exists_oneBased ho.1
    obtain ⟨fits, bal, five⟩ := (cycleLabelAt_iff hL _ e).mp ho
    have sizes (k : ℕ) (hk : k ∈ magnitudes (rowWeight e)) :
        3 ≤ (group (rowWeight e) k).card := by
      obtain ⟨v, _, rfl⟩ := mem_image.mp hk
      exact group_card_ge_three e _ bal hk (fits v).1
    have enough : 15 ≤ p * 6 := labelCount_ge e _ five sizes
    by_contra! small
    obtain rfl : p = 3 := by omega
    exact (by decide : ¬ 7 ≤ 6) (threeCycles_fiveNode_minimum.2 feasible)

end D5.S3.Combinatorics.EdgeLabeling.DDMOGFiveNodeSixCycleCounts
