/- GID: D5/S3/Combinatorics/EdgeLabeling/DDMOGFiveNodeFourCycles
   generality: I
   mirror-B: D5/B/S3/Combinatorics/EdgeLabeling/DDMOGFiveNodeFourCycles
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Attained minimum common length for four directed cycles with five attachment nodes. -/

/-
fourCycles_fiveNode_minimum
  proof_shape: content
  escape_witness: square_sign_cards rules out balanced triples by pairing opposite positions.
  admission_basis: open-problem-resolution
  Direct frozen dependencies: D5/S3/Combinatorics/EdgeLabeling/DDMOGThreeNodeOrnaments.
-/

import D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.OrnamentBlocks

/-! The four-cycle, five-attachment case of Question 1.10 of arXiv:2611.10196v1. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset
open scoped BigOperators

namespace D5.S3.Combinatorics.EdgeLabeling.DDMOGFiveNodeFourCycles

open DDMOGThreeNodeOrnaments
open DDMOGThreeNodeOrnaments.OrnamentBlocks
open AceskaLortRippergerSparsest14

/-- In square rows, each weight `k` occurs as often as `-k`. -/
theorem square_sign_cards {p : ℕ} (e : Fin p × Fin 4 ≃ Fin (p * 4)) (k : ℕ) :
    (positive (rowWeight e) k).card = (negative (rowWeight e) k).card := by
  let opposite (v : Fin p × Fin 4) : Fin p × Fin 4 := (v.1, v.2 + 2)
  have twice : ∀ j : Fin 4, j + 2 + 2 = j := by decide
  have involution : Function.Involutive opposite := fun v => Prod.ext rfl (twice v.2)
  have neighbors : ∀ j : Fin 4,
      (finRotate 4).symm (j + 2) = finRotate 4 j ∧
      finRotate 4 (j + 2) = (finRotate 4).symm j := by decide
  have reverse (v : Fin p × Fin 4) : rowWeight e (opposite v) = -rowWeight e v := by
    rcases v with ⟨i, j⟩
    simp only [opposite, rowWeight, cycleWeight, (neighbors j).1, (neighbors j).2]
    omega
  apply card_bijective opposite involution.bijective
  intro v
  simp only [positive, negative, mem_filter, mem_univ, true_and, reverse]
  omega

/-- Four directed pentagons form a five-node ornament for every labeled finite
oriented DDM base of order at least five. Every feasible base has order at least
five and every feasible common length is at least five. The edgeless base of
order five attains the minimum. -/
theorem fourCycles_fiveNode_minimum :
    (∀ {V : Type} [Fintype V] (G : Digraph V) (g : V → ℤ),
      Std.Asymm G.Adj → IsDDMLabeling G g →
        (5 ≤ Fintype.card V →
          ∃ h, WeightedSum.UnshiftedAttachment 5 G g (WeightedSum.cycles 4 5) h) ∧
        (∀ L : ℕ, (∃ hL : 3 ≤ L, letI : NeZero L := ⟨by omega⟩
          ∃ h, WeightedSum.UnshiftedAttachment 5 G g (WeightedSum.cycles 4 L) h) →
          5 ≤ Fintype.card V ∧ 5 ≤ L)) ∧
    (let G : Digraph (Fin 5) := ⊥
     let g : Fin 5 → ℤ := fun i => i.val + 1
     Std.Asymm G.Adj ∧ IsDDMLabeling G g ∧
       ∃ h, WeightedSum.UnshiftedAttachment 5 G g (WeightedSum.cycles 4 5) h) := by
  have upper {V : Type} [Fintype V] (G : Digraph V) (g : V → ℤ)
      (hG : Std.Asymm G.Adj) (hg : IsDDMLabeling G g) (hn : 5 ≤ Fintype.card V) :
      ∃ h, WeightedSum.UnshiftedAttachment 5 G g (WeightedSum.cycles 4 5) h := by
    apply (WeightedSum.exists_cycleLabelAt_iff_attachment (L := 5) (by decide) hG hg).mp
    -- The table takes zero-based offsets in cyclic order.
    let e := table (p := 4) (L := 5)
      #v[0, 2, 1, 5, 3,  4, 9, 8, 7, 13,  6, 12, 11, 10, 15,  14, 18, 17, 19, 16]
      (by decide)
    refine ⟨oneBased e, (cycleLabelAt_iff (by decide) _ e).mpr ⟨?_, ?_, by decide⟩⟩
    · have fits : ∀ v, 0 < (rowWeight e v).natAbs ∧ (rowWeight e v).natAbs ≤ 5 :=
        by decide
      exact fun v => ⟨(fits v).1, (fits v).2.trans hn⟩
    · apply balanced_of_sign_counts
      · have counts : ∀ k ∈ magnitudes (rowWeight e),
            (positive (rowWeight e) k).card = 2 ∧ (negative (rowWeight e) k).card = 2 :=
          by decide
        exact fun k hk => (counts k hk).1.trans (counts k hk).2.symm
      · unfold Balanced
        decide
  constructor
  · intro V _ G g hG hg
    refine ⟨upper G g hG hg, ?_⟩
    rintro L ⟨hL, h, hh⟩
    have : NeZero L := ⟨by omega⟩
    obtain ⟨o, ho⟩ :=
      (WeightedSum.exists_cycleLabelAt_iff_attachment hL hG hg).mpr ⟨h, hh⟩
    obtain ⟨e, rfl⟩ := exists_oneBased ho.1
    obtain ⟨fits, bal, five⟩ := (cycleLabelAt_iff hL _ e).mp ho
    have bounds (k : ℕ) (hk : k ∈ magnitudes (rowWeight e)) :
        0 < k ∧ k ≤ Fintype.card V := by
      obtain ⟨v, _, rfl⟩ := mem_image.mp hk
      exact fits v
    have subset : magnitudes (rowWeight e) ⊆ Icc 1 (Fintype.card V) :=
      fun k hk => mem_Icc.mpr (bounds k hk)
    have hn : 5 ≤ Fintype.card V := by simpa [five] using card_le_card subset
    refine ⟨hn, ?_⟩
    have sizes (k : ℕ) (hk : k ∈ magnitudes (rowWeight e)) : 3 ≤ (group (rowWeight e) k).card :=
      group_card_ge_three e _ bal hk (bounds k hk).1
    have totalThree : 15 ≤ 4 * L := by
      calc
        15 = ∑ k ∈ magnitudes (rowWeight e), 3 := by simp [five]
        _ ≤ ∑ k ∈ magnitudes (rowWeight e), (group (rowWeight e) k).card := sum_le_sum sizes
        _ = 4 * L := card_groups e _
    by_contra! short
    obtain rfl : L = 4 := by omega
    have squareSizes (k : ℕ) (hk : k ∈ magnitudes (rowWeight e)) :
        4 ≤ (group (rowWeight e) k).card := by
      have three := sizes k hk
      have cards := card_group (rowWeight e) (bounds k hk).1
      have signs := square_sign_cards e k
      omega
    have totalFour : 20 ≤ 4 * 4 := by
      calc
        20 = ∑ k ∈ magnitudes (rowWeight e), 4 := by simp [five]
        _ ≤ ∑ k ∈ magnitudes (rowWeight e), (group (rowWeight e) k).card := sum_le_sum squareSizes
        _ = 4 * 4 := card_groups e _
    omega
  · let G : Digraph (Fin 5) := ⊥
    let g (i : Fin 5) : ℤ := i.val + 1
    have hG : Std.Asymm G.Adj := asymm_def.mpr (by simp [G])
    have hg : IsDDMLabeling G g := edgeless_ddm 5
    exact ⟨hG, hg, upper G g hG hg (by simp)⟩

end D5.S3.Combinatorics.EdgeLabeling.DDMOGFiveNodeFourCycles
