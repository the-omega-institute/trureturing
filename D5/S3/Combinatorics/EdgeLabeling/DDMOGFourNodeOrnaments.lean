/- GID: D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOrnaments
   generality: I
   mirror-B: D5/B/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOrnaments
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Minimum common length of two directed cycles attached at four base vertices. -/

import D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.Classification

/-! The two-cycle, four-attachment case of Question 1.10 of arXiv:2611.10196v1. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset
open scoped BigOperators

namespace D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOrnaments

open DDMOGThreeNodeOrnaments
open DDMOGThreeNodeOrnaments.OrnamentBlocks
open AceskaLortRippergerSparsest14

/-- Twelve consecutive ornament labels above a base of order at least four
cannot form four balanced positive magnitude groups of size at least three. -/
theorem twelve_impossible {α : Type*} [Fintype α] {n : ℕ}
    (e : α ≃ Fin 12) (w : α → ℤ) (hn : 4 ≤ n) (bal : Balanced n e w)
    (four : (magnitudes w).card = 4)
    (pos : ∀ k ∈ magnitudes w, 0 < k)
    (sizes : ∀ k ∈ magnitudes w, 3 ≤ (group w k).card) : False := by
  have cardThree {k : ℕ} (hk : k ∈ magnitudes w) : (group w k).card = 3 := by
    have rest : 3 * ((magnitudes w).erase k).card ≤
        ∑ j ∈ (magnitudes w).erase k, (group w j).card := by
      simpa [Nat.mul_comm] using
        (sum_le_sum (s := (magnitudes w).erase k) fun j hj =>
          sizes j (mem_of_mem_erase hj))
    rw [card_erase_of_mem hk, four] at rest
    have total := card_groups e w
    rw [← sum_erase_add _ _ hk] at total
    have lower := sizes k hk
    omega
  obtain ⟨i, j, k, l, hij, hik, hil, hjk, hjl, hkl, hm⟩ := card_eq_four.mp four
  have singleton {a : ℕ} (ha : a ∈ magnitudes w) :
      ∃ x ∈ group w a, (∑ v ∈ group w a, label n e v) = 2 * label n e x := by
    obtain ⟨_, _, x, _, _, hx, _, _, he⟩ := triple e w bal ha (pos a ha) (cardThree ha)
    exact ⟨x, hx, he⟩
  obtain ⟨a, ha, sa⟩ := singleton (show i ∈ magnitudes w by simp [hm])
  obtain ⟨b, hb, sb⟩ := singleton (show j ∈ magnitudes w by simp [hm])
  obtain ⟨c, hc, sc⟩ := singleton (show k ∈ magnitudes w by simp [hm])
  obtain ⟨d, hd, sd⟩ := singleton (show l ∈ magnitudes w by simp [hm])
  have total := sum_label n e
  have offsets : (∑ t : Fin 12, (t.val + 1)) = 78 := by decide
  rw [offsets, ← sum_groups w (label n e), hm] at total
  simp [hij, hik, hil, hjk, hjl, hkl, sa, sb, sc, sd] at total
  have distinct {q r : ℕ} {x y : α} (hqr : q ≠ r) (hx : x ∈ group w q)
      (hy : y ∈ group w r) : (e x).val ≠ (e y).val := by
    intro he
    have hxy := e.injective (Fin.ext he)
    exact hqr ((mem_filter.mp hx).2.symm.trans (hxy ▸ (mem_filter.mp hy).2))
  have dab := distinct hij ha hb
  have dac := distinct hik ha hc
  have dad := distinct hil ha hd
  have dbc := distinct hjk hb hc
  have dbd := distinct hjl hb hd
  have dcd := distinct hkl hc hd
  have ua := (e a).isLt
  have ub := (e b).isLt
  have uc := (e c).isLt
  have ud := (e d).isLt
  -- The four singleton labels sum to 6n + 39. Their individual bounds force
  -- n ≤ 4, but four distinct labels at n = 4 sum to at most 61.
  simp only [label] at total
  omega

/-- On each fixed finite oriented DDM base, two directed octagons can attach at
four vertices when the base has at least four vertices. Any two directed cycles
of a feasible common length require at least four base vertices and length eight. -/
theorem twoCycles_fourNode_minimum {V : Type} [Fintype V]
    {G : Digraph V} {g : V → ℤ} (hG : Std.Asymm G.Adj) (hg : IsDDMLabeling G g) :
    (4 ≤ Fintype.card V →
      ∃ h, WeightedSum.UnshiftedAttachment 4 G g (WeightedSum.cycles 2 8) h) ∧
    (∀ L : ℕ, (∃ hL : 3 ≤ L, letI : NeZero L := ⟨by omega⟩
      ∃ h, WeightedSum.UnshiftedAttachment 4 G g (WeightedSum.cycles 2 L) h) →
      4 ≤ Fintype.card V ∧ 8 ≤ L) := by
  constructor
  · intro hn
    apply (WeightedSum.exists_cycleLabelAt_iff_attachment (L := 8) (by decide) hG hg).mp
    -- The table takes zero-based offsets in cyclic order.
    let e := table (p := 2) (L := 8)
      #v[0, 7, 2, 5, 1, 6, 4, 3, 11, 12, 14, 9, 13, 10, 15, 8] (by decide)
    have support : magnitudes (rowWeight e) = {1, 2, 3, 4} := by decide
    refine ⟨oneBased e, (cycleLabelAt_iff (by decide) _ e).mpr ⟨?_, ?_, ?_⟩⟩
    · have bounds : ∀ v, 0 < (rowWeight e v).natAbs ∧ (rowWeight e v).natAbs ≤ 4 :=
        by decide
      exact fun v => ⟨(bounds v).1, (bounds v).2.trans hn⟩
    · apply balanced_of_sign_counts
      · have counts : ∀ k ∈ magnitudes (rowWeight e),
            (positive (rowWeight e) k).card = 2 ∧ (negative (rowWeight e) k).card = 2 :=
          by decide
        exact fun k hk => (counts k hk).1.trans (counts k hk).2.symm
      · unfold Balanced
        decide
    · rw [support]
      decide
  · rintro L ⟨hL, h, hh⟩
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
    have cases : L = 6 ∨ L = 7 := by omega
    rcases cases with rfl | rfl
    · exact twelve_impossible e w hn bal four (fun k hk => (bounds k hk).1) sizes
    · obtain ⟨t, ht⟩ := even_label_sum_of_balanced e w (fun v => (fits v).1) bal
      omega

end D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOrnaments
