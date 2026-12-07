/- GID: D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeThreeCycles
   generality: I
   mirror-B: D5/B/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeThreeCycles
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Attained minimum common length for three directed cycles with four attachment nodes. -/

import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOrnaments

/-! The three-cycle, four-attachment case of Question 1.10 of arXiv:2611.10196v1. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset
open scoped BigOperators

namespace D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeThreeCycles

open DDMOGThreeNodeOrnaments
open DDMOGThreeNodeOrnaments.OrnamentBlocks
open AceskaLortRippergerSparsest14

/-- Three directed pentagons attach to every labeled oriented DDM base of order four.
Every feasible common length is at least five, and every feasible base has order
at least four. In particular, the minimum over bases and lengths is attained. -/
theorem threeCycles_fourNode_minimum :
    (∀ {V : Type} [Fintype V] (G : Digraph V) (g : V → ℤ),
      Std.Asymm G.Adj → IsDDMLabeling G g →
        (Fintype.card V = 4 →
          ∃ h, WeightedSum.UnshiftedAttachment 4 G g (WeightedSum.cycles 3 5) h) ∧
        (∀ L : ℕ, (∃ hL : 3 ≤ L, letI : NeZero L := ⟨by omega⟩
          ∃ h, WeightedSum.UnshiftedAttachment 4 G g (WeightedSum.cycles 3 L) h) →
          4 ≤ Fintype.card V ∧ 5 ≤ L)) ∧
    (∃ (G : Digraph (Fin 4)) (g : Fin 4 → ℤ),
      Std.Asymm G.Adj ∧ IsDDMLabeling G g ∧
        ∃ h, WeightedSum.UnshiftedAttachment 4 G g (WeightedSum.cycles 3 5) h) := by
  have upper {V : Type} [Fintype V] (G : Digraph V) (g : V → ℤ)
      (hG : Std.Asymm G.Adj) (hg : IsDDMLabeling G g) (hn : Fintype.card V = 4) :
      ∃ h, WeightedSum.UnshiftedAttachment 4 G g (WeightedSum.cycles 3 5) h := by
    apply (WeightedSum.exists_cycleLabelAt_iff_attachment (L := 5) (by decide) hG hg).mp
    rw [hn]
    -- The table takes zero-based offsets in cyclic order.
    let e := table (p := 3) (L := 5)
      #v[0, 1, 4, 3, 2, 5, 12, 6, 9, 8, 7, 13, 10, 11, 14] (by decide)
    have support : magnitudes (rowWeight e) = {1, 2, 3, 4} := by decide
    refine ⟨oneBased e, (cycleLabelAt_iff (by decide) 4 e).mpr ⟨by decide, ?_, ?_⟩⟩
    · let sums : Fin 4 → ℕ := ![17, 23, 18, 32]
      have signSums : ∀ i : Fin 4,
          (∑ v ∈ positive (rowWeight e) (i.val + 1), label 4 e v) = sums i ∧
          (∑ v ∈ negative (rowWeight e) (i.val + 1), label 4 e v) = sums i := by decide
      intro k hk
      rw [support] at hk
      simp only [mem_insert, mem_singleton] at hk
      let i : Fin 4 := ⟨k - 1, by omega⟩
      have hi : i.val + 1 = k := by dsimp [i]; omega
      have hs := signSums i
      rw [hi] at hs
      exact hs.1.trans hs.2.symm
    · rw [support]
      decide
  constructor
  · intro V _ G g hG hg
    refine ⟨upper G g hG hg, ?_⟩
    rintro L ⟨hL, h, hh⟩
    have : NeZero L := ⟨by omega⟩
    obtain ⟨o, ho⟩ :=
      (WeightedSum.exists_cycleLabelAt_iff_attachment hL hG hg).mpr ⟨h, hh⟩
    obtain ⟨e, rfl⟩ := exists_oneBased ho.1
    obtain ⟨fits, bal, four⟩ := (cycleLabelAt_iff hL _ e).mp ho
    let w := rowWeight e
    have bounds : ∀ k ∈ magnitudes w, 0 < k ∧ k ≤ Fintype.card V := by
      intro k hk
      obtain ⟨v, _, rfl⟩ := mem_image.mp hk
      exact fits v
    have subset : magnitudes w ⊆ Icc 1 (Fintype.card V) :=
      fun k hk => mem_Icc.mpr (bounds k hk)
    have hn : 4 ≤ Fintype.card V := by
      simpa [w, four] using card_le_card subset
    refine ⟨hn, ?_⟩
    have sizes : ∀ k ∈ magnitudes w, 3 ≤ (group w k).card :=
      fun k hk => group_card_ge_three e w bal hk (bounds k hk).1
    have sumSizes : ∑ k ∈ magnitudes w, 3 ≤ ∑ k ∈ magnitudes w, (group w k).card :=
      sum_le_sum sizes
    rw [card_groups e w] at sumSizes
    simp [w, four] at sumSizes
    by_contra! short
    obtain rfl : L = 4 := by omega
    exact DDMOGFourNodeOrnaments.twelve_impossible e w hn bal four
      (fun k hk => (bounds k hk).1) sizes
  · let G : Digraph (Fin 4) := ⊥
    let g (i : Fin 4) : ℤ := i.val + 1
    have hG : Std.Asymm G.Adj := asymm_def.mpr (by simp [G])
    have hg : IsDDMLabeling G g := edgeless_ddm 4
    exact ⟨G, g, hG, hg, upper G g hG hg (Fintype.card_fin 4)⟩

end D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeThreeCycles
