/- GID: D5/S3/Combinatorics/EdgeLabeling/DDMOGFiveNodeFiveCycles
   generality: I
   mirror-B: D5/B/S3/Combinatorics/EdgeLabeling/DDMOGFiveNodeFiveCycles
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Attained minimum common length for five directed cycles with five attachment nodes. -/

/-
fiveCycles_fiveNode_minimum
  proof_shape: content
  escape_witness: fifteen_impossible excludes five balanced triples at base order at least five.
  admission_basis: open-problem-resolution
  Direct frozen dependencies: D5/S3/Combinatorics/EdgeLabeling/DDMOGThreeNodeOrnaments.
five_offsets_sum_le and fifteen_impossible are content helpers used in the length lower bound.
-/

import D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.OrnamentBlocks

/-! The five-cycle, five-attachment case of Question 1.10 of arXiv:2611.10196v1. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset
open scoped BigOperators

namespace D5.S3.Combinatorics.EdgeLabeling.DDMOGFiveNodeFiveCycles

open DDMOGThreeNodeOrnaments
open DDMOGThreeNodeOrnaments.OrnamentBlocks
open AceskaLortRippergerSparsest14

private theorem five_offsets_sum_le (s : Finset (Fin 15)) (hcard : s.card = 5) :
    (∑ i ∈ s, (i.val + 1)) ≤ 65 := by
  have excess : (∑ i : Fin 15, (i.val - 9)) = 15 := by decide
  have upper : (∑ i ∈ s, (i.val - 9)) ≤ 15 := calc
    (∑ i ∈ s, (i.val - 9)) ≤ ∑ i : Fin 15, (i.val - 9) :=
      sum_le_sum_of_subset (subset_univ s)
    _ = 15 := excess
  calc
    (∑ i ∈ s, (i.val + 1)) ≤ ∑ i ∈ s, (10 + (i.val - 9)) :=
      sum_le_sum (fun i _ => by omega)
    _ = 50 + ∑ i ∈ s, (i.val - 9) := by simp [sum_add_distrib, hcard]
    _ ≤ 65 := by omega

/-- At base order at least five, fifteen consecutive labels cannot balance
weights with exactly five magnitudes, all positive. -/
theorem fifteen_impossible {α : Type*} [Fintype α] {n : ℕ}
    (e : α ≃ Fin 15) (w : α → ℤ) (hn : 5 ≤ n) (bal : Balanced n e w)
    (five : (magnitudes w).card = 5) (pos : ∀ k ∈ magnitudes w, 0 < k) : False := by
  classical
  have sizes : ∀ k ∈ magnitudes w, 3 ≤ (group w k).card :=
    fun k hk => group_card_ge_three e w bal hk (pos k hk)
  have sumSizes : (∑ k ∈ magnitudes w, 3) = ∑ k ∈ magnitudes w, (group w k).card := by
    rw [card_groups e w]
    simp [five]
  have cardThree := (sum_eq_sum_iff_of_le sizes).mp sumSizes
  have singleton (k : ↥(magnitudes w)) :
      ∃ v ∈ group w k.val, (∑ x ∈ group w k.val, label n e x) = 2 * label n e v := by
    obtain ⟨_, _, v, _, _, hv, _, _, hsum⟩ :=
      triple e w bal k.property (pos _ k.property) (cardThree _ k.property).symm
    exact ⟨v, hv, hsum⟩
  choose vertex hmem hsum using singleton
  let offset : ↥(magnitudes w) ↪ Fin 15 :=
    ⟨fun k => e (vertex k), fun k l h => by
      have hvl : vertex k = vertex l := e.injective h
      have hk := (mem_filter.mp (hmem k)).2
      have hl := (mem_filter.mp (hmem l)).2
      rw [hvl] at hk
      exact Subtype.ext (hk.symm.trans hl)⟩
  let selected := (magnitudes w).attach.map offset
  have hcard : selected.card = 5 := by simp [selected, five]
  have total : 15 * n + 120 = 2 * (5 * n + ∑ i ∈ selected, (i.val + 1)) := by
    have allOffsets : (∑ i : Fin 15, (i.val + 1)) = 120 := by decide
    calc
      15 * n + 120 = ∑ x, label n e x := by rw [sum_label, allOffsets]
      _ = ∑ k ∈ magnitudes w, ∑ x ∈ group w k, label n e x :=
        (sum_groups w (label n e)).symm
      _ = ∑ k ∈ (magnitudes w).attach, ∑ x ∈ group w k.val, label n e x :=
        (sum_attach _ (fun k => ∑ x ∈ group w k, label n e x)).symm
      _ = ∑ k ∈ (magnitudes w).attach, 2 * (n + ((offset k).val + 1)) := by
        refine sum_congr rfl (fun k _ => ?_)
        change _ = 2 * (n + ((e (vertex k)).val + 1))
        simpa only [label, Nat.add_assoc] using hsum k
      _ = 2 * (5 * n + ∑ i ∈ selected, (i.val + 1)) := by
        have mapped := sum_map (magnitudes w).attach offset (fun i => n + (i.val + 1))
        change (∑ i ∈ selected, (n + (i.val + 1))) = _ at mapped
        rw [← mul_sum, ← mapped, sum_add_distrib]
        simp [hcard, Nat.mul_comm]
  have bound := five_offsets_sum_le selected hcard
  omega

/-- Every finite oriented DDM base with at least five vertices admits five directed
squares as a five-node ornament. Any feasible common length is at least four, and
the edgeless base of order five attains that length. -/
theorem fiveCycles_fiveNode_minimum :
    (∀ {V : Type} [Fintype V] (G : Digraph V) (g : V → ℤ),
      Std.Asymm G.Adj → IsDDMLabeling G g →
        (5 ≤ Fintype.card V →
          ∃ h, WeightedSum.UnshiftedAttachment 5 G g (WeightedSum.cycles 5 4) h) ∧
        (∀ L : ℕ, (∃ hL : 3 ≤ L, letI : NeZero L := ⟨by omega⟩
          ∃ h, WeightedSum.UnshiftedAttachment 5 G g (WeightedSum.cycles 5 L) h) →
          5 ≤ Fintype.card V ∧ 4 ≤ L)) ∧
    (let G : Digraph (Fin 5) := ⊥
     let g : Fin 5 → ℤ := fun i => i.val + 1
     Std.Asymm G.Adj ∧ IsDDMLabeling G g ∧
       ∃ h, WeightedSum.UnshiftedAttachment 5 G g (WeightedSum.cycles 5 4) h) := by
  have upper {V : Type} [Fintype V] (G : Digraph V) (g : V → ℤ)
      (hG : Std.Asymm G.Adj) (hg : IsDDMLabeling G g) (hn : 5 ≤ Fintype.card V) :
      ∃ h, WeightedSum.UnshiftedAttachment 5 G g (WeightedSum.cycles 5 4) h := by
    apply (WeightedSum.exists_cycleLabelAt_iff_attachment (L := 4) (by decide) hG hg).mp
    -- Each consecutive group of four gives one cycle in cyclic order.
    let e := table (p := 5) (L := 4)
      #v[0, 1, 4, 3, 2, 7, 6, 5, 8, 9, 13, 12, 10, 14, 15, 11, 16, 18, 17, 19] (by decide)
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
    by_contra! short
    obtain rfl : L = 3 := by omega
    exact fifteen_impossible e _ hn bal five (fun k hk => (bounds k hk).1)
  · let G : Digraph (Fin 5) := ⊥
    let g (i : Fin 5) : ℤ := i.val + 1
    have hG : Std.Asymm G.Adj := asymm_def.mpr (by simp [G])
    have hg : IsDDMLabeling G g := edgeless_ddm 5
    exact ⟨hG, hg, upper G g hG hg (by simp)⟩

end D5.S3.Combinatorics.EdgeLabeling.DDMOGFiveNodeFiveCycles
