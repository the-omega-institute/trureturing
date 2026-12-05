/- GID: D5/S3/Combinatorics/EdgeLabeling/DDMOGSixNodeThreeCycles
   generality: I
   mirror-B: D5/B/S3/Combinatorics/EdgeLabeling/DDMOGSixNodeThreeCycles
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Attained minimum common length for three directed cycles with six attachment nodes. -/

import D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.Classification

/-! The three-cycle, six-attachment case of Question 1.10 of arXiv:2611.10196v1. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset
open scoped BigOperators

namespace D5.S3.Combinatorics.EdgeLabeling.DDMOGSixNodeThreeCycles

open DDMOGThreeNodeOrnaments
open DDMOGThreeNodeOrnaments.OrnamentBlocks
open AceskaLortRippergerSparsest14

/-- Three directed heptagons attach to every labeled oriented DDM base of order
seven. Every feasible base has order at least six and every feasible
common length is at least seven. The edgeless base of order seven attains the
minimum. -/
theorem threeCycles_sixNode_minimum :
    (∀ {V : Type} [Fintype V] (G : Digraph V) (g : V → ℤ),
      Std.Asymm G.Adj → IsDDMLabeling G g →
        (Fintype.card V = 7 →
          ∃ h, WeightedSum.UnshiftedAttachment 6 G g (WeightedSum.cycles 3 7) h) ∧
        (∀ L : ℕ, (∃ hL : 3 ≤ L, letI : NeZero L := ⟨by omega⟩
          ∃ h, WeightedSum.UnshiftedAttachment 6 G g (WeightedSum.cycles 3 L) h) →
          6 ≤ Fintype.card V ∧ 7 ≤ L)) ∧
    (∃ (G : Digraph (Fin 7)) (g : Fin 7 → ℤ),
      Std.Asymm G.Adj ∧ IsDDMLabeling G g ∧
        ∃ h, WeightedSum.UnshiftedAttachment 6 G g (WeightedSum.cycles 3 7) h) := by
  have upper {V : Type} [Fintype V] (G : Digraph V) (g : V → ℤ)
      (hG : Std.Asymm G.Adj) (hg : IsDDMLabeling G g) (hn : Fintype.card V = 7) :
      ∃ h, WeightedSum.UnshiftedAttachment 6 G g (WeightedSum.cycles 3 7) h := by
    apply (WeightedSum.exists_cycleLabelAt_iff_attachment (L := 7) (by decide) hG hg).mp
    rw [hn]
    -- The table takes zero-based offsets in cyclic order.
    let e := table (p := 3) (L := 7)
      #v[9, 15, 10, 19, 17, 16, 20,  5, 13, 12, 6, 18, 11, 14,
        0, 8, 3, 4, 7, 1, 2] (by decide)
    refine ⟨oneBased e, (cycleLabelAt_iff (s := 6) (by decide) 7 e).mpr
      ⟨by decide, ?_, by decide⟩⟩
    unfold Balanced
    decide
  constructor
  · intro V _ G g hG hg
    refine ⟨upper G g hG hg, ?_⟩
    rintro L ⟨hL, h, hh⟩
    have : NeZero L := ⟨by omega⟩
    obtain ⟨o, ho⟩ :=
      (WeightedSum.exists_cycleLabelAt_iff_attachment hL hG hg).mpr ⟨h, hh⟩
    obtain ⟨e, rfl⟩ := exists_oneBased ho.1
    obtain ⟨fits, bal, six⟩ := (cycleLabelAt_iff hL _ e).mp ho
    let w := rowWeight e
    have bounds : ∀ k ∈ magnitudes w, 0 < k ∧ k ≤ Fintype.card V := by
      intro k hk
      obtain ⟨v, _, rfl⟩ := mem_image.mp hk
      exact fits v
    have subset : magnitudes w ⊆ Icc 1 (Fintype.card V) :=
      fun k hk => mem_Icc.mpr (bounds k hk)
    have hn : 6 ≤ Fintype.card V := by
      simpa [w, six] using card_le_card subset
    refine ⟨hn, ?_⟩
    have sizes : ∀ k ∈ magnitudes w, 3 ≤ (group w k).card :=
      fun k hk => group_card_ge_three e w bal hk (bounds k hk).1
    have enough : 18 ≤ 3 * L := calc
      18 = ∑ k ∈ magnitudes w, 3 := by simp [w, six]
      _ ≤ ∑ k ∈ magnitudes w, (group w k).card := sum_le_sum sizes
      _ = 3 * L := card_groups e w
    by_contra! short
    have hcase : L = 6 := by omega
    subst L
    have even := even_label_sum_of_balanced e w (fun v => (fits v).1) bal
    change Even (18 * Fintype.card V + 171) at even
    obtain ⟨k, hk⟩ := even
    omega
  · let G : Digraph (Fin 7) := ⊥
    let g (i : Fin 7) : ℤ := i.val + 1
    have hG : Std.Asymm G.Adj := asymm_def.mpr (by simp [G])
    have hg : IsDDMLabeling G g := edgeless_ddm 7
    exact ⟨G, g, hG, hg, upper G g hG hg (by simp)⟩

end D5.S3.Combinatorics.EdgeLabeling.DDMOGSixNodeThreeCycles
