/- GID: D5/S3/Combinatorics/EdgeLabeling/DDMOGSevenNodeThreeCycles
   generality: I
   mirror-B: D5/B/S3/Combinatorics/EdgeLabeling/DDMOGSevenNodeThreeCycles
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Attained minimum common length for three directed cycles with seven attachment nodes. -/

import D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.OrnamentBlocks
import Mathlib.Algebra.Order.Group.Int.Sum

/-! The three-cycle, seven-attachment case of Question 1.10 of arXiv:2611.10196v1. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset
open scoped BigOperators

namespace D5.S3.Combinatorics.EdgeLabeling.DDMOGSevenNodeThreeCycles

open DDMOGThreeNodeOrnaments
open DDMOGThreeNodeOrnaments.OrnamentBlocks
open AceskaLortRippergerSparsest14

private theorem seven_offsets_sum_le (s : Finset (Fin 21)) (hcard : s.card = 7) :
    (∑ i ∈ s, (i.val + 1)) ≤ 126 := by
  let offset : Fin 21 ↪ ℤ :=
    ⟨fun i => (i.val : ℤ) + 1, by
      intro i j h
      change (i.val : ℤ) + 1 = (j.val : ℤ) + 1 at h
      exact Fin.ext (by omega)⟩
  have upper (x : ℤ) (hx : x ∈ s.map offset) : x ≤ 21 := by
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    change (i.val : ℤ) + 1 ≤ 21
    have hi := i.isLt
    omega
  have bound := Finset.sum_le_sum_range upper
  have sumSeven : (∑ n ∈ range 7, (21 - (n : ℤ))) = 126 := by decide
  rw [card_map, hcard, sum_map, sumSeven] at bound
  exact_mod_cast (show (∑ i ∈ s, ((i.val : ℤ) + 1)) ≤ 126 from bound)

private theorem twenty_one_impossible {α : Type*} [Fintype α] {n : ℕ}
    (e : α ≃ Fin 21) (w : α → ℤ) (hn : 7 ≤ n) (bal : Balanced n e w)
    (seven : (magnitudes w).card = 7) (pos : ∀ k ∈ magnitudes w, 0 < k)
    (three : ∀ k ∈ magnitudes w, (group w k).card = 3) : False := by
  classical
  have singleton (k : ↥(magnitudes w)) :
      ∃ v ∈ group w k.val, (∑ x ∈ group w k.val, label n e x) = 2 * label n e v := by
    obtain ⟨_, _, v, _, _, hv, _, _, hsum⟩ :=
      triple e w bal k.property (pos _ k.property) (three _ k.property)
    exact ⟨v, hv, hsum⟩
  choose vertex hmem hsum using singleton
  let offset : ↥(magnitudes w) ↪ Fin 21 :=
    ⟨fun k => e (vertex k), fun k l h => by
      have hvl : vertex k = vertex l := e.injective h
      have hk := (mem_filter.mp (hmem k)).2
      have hl := (mem_filter.mp (hmem l)).2
      rw [hvl] at hk
      exact Subtype.ext (hk.symm.trans hl)⟩
  let selected := (magnitudes w).attach.map offset
  have hcard : selected.card = 7 := by simp [selected, seven]
  have total : 21 * n + 231 = 2 * (7 * n + ∑ i ∈ selected, (i.val + 1)) := by
    have allOffsets : (∑ i : Fin 21, (i.val + 1)) = 231 := by decide
    calc
      21 * n + 231 = ∑ x, label n e x := by rw [sum_label, allOffsets]
      _ = ∑ k ∈ magnitudes w, ∑ x ∈ group w k, label n e x :=
        (sum_groups w (label n e)).symm
      _ = ∑ k ∈ (magnitudes w).attach, ∑ x ∈ group w k.val, label n e x :=
        (sum_attach _ (fun k => ∑ x ∈ group w k, label n e x)).symm
      _ = ∑ k ∈ (magnitudes w).attach, 2 * (n + ((offset k).val + 1)) := by
        refine sum_congr rfl (fun k _ => ?_)
        change _ = 2 * (n + ((e (vertex k)).val + 1))
        simpa only [label, Nat.add_assoc] using hsum k
      _ = 2 * (7 * n + ∑ i ∈ selected, (i.val + 1)) := by
        have mapped := sum_map (magnitudes w).attach offset (fun i => n + (i.val + 1))
        change (∑ i ∈ selected, (n + (i.val + 1))) = _ at mapped
        rw [← mul_sum, ← mapped, sum_add_distrib]
        simp [hcard, Nat.mul_comm]
  have bound := seven_offsets_sum_le selected hcard
  omega

/-- Three directed octagons attach at exactly seven vertices of every labeled oriented DDM base
of order eight or nine. Every feasible base has order at least seven and every feasible common
length is at least eight. The minimum is attained at the edgeless base of order eight. -/
theorem threeCycles_sevenNode_minimum :
    (∀ {V : Type} [Fintype V] (G : Digraph V) (g : V → ℤ),
      Std.Asymm G.Adj → IsDDMLabeling G g →
        (Fintype.card V = 8 ∨ Fintype.card V = 9 →
          ∃ h, WeightedSum.UnshiftedAttachment 7 G g (WeightedSum.cycles 3 8) h) ∧
        (∀ L : ℕ, (∃ hL : 3 ≤ L, letI : NeZero L := ⟨by omega⟩
          ∃ h, WeightedSum.UnshiftedAttachment 7 G g (WeightedSum.cycles 3 L) h) →
          7 ≤ Fintype.card V ∧ 8 ≤ L)) ∧
    (∃ (G : Digraph (Fin 8)) (g : Fin 8 → ℤ),
      Std.Asymm G.Adj ∧ IsDDMLabeling G g ∧
        ∃ h, WeightedSum.UnshiftedAttachment 7 G g (WeightedSum.cycles 3 8) h) := by
  have upper {V : Type} [Fintype V] (G : Digraph V) (g : V → ℤ)
      (hG : Std.Asymm G.Adj) (hg : IsDDMLabeling G g)
      (hn : Fintype.card V = 8 ∨ Fintype.card V = 9) :
      ∃ h, WeightedSum.UnshiftedAttachment 7 G g (WeightedSum.cycles 3 8) h := by
    apply (WeightedSum.exists_cycleLabelAt_iff_attachment (L := 8) (by decide) hG hg).mp
    rcases hn with hn | hn
    · rw [hn]
      -- Subtract nine from the labels in each cyclic row.
      let e := table (p := 3) (L := 8)
        #v[0, 15, 4, 23, 9, 17, 2, 19,
           1, 20, 8, 22, 3, 16, 6, 12,
           5, 11, 10, 18, 7, 21, 13, 14] (by decide)
      refine ⟨oneBased e, (cycleLabelAt_iff (s := 7) (by decide) 8 e).mpr
        ⟨by decide, ?_, by decide⟩⟩
      unfold Balanced
      decide
    · rw [hn]
      -- Subtract ten from the labels in each cyclic row.
      let e := table (p := 3) (L := 8)
        #v[0, 1, 9, 10, 3, 5, 6, 8,
           2, 15, 7, 21, 4, 14, 11, 20,
           12, 18, 13, 22, 17, 23, 16, 19] (by decide)
      refine ⟨oneBased e, (cycleLabelAt_iff (s := 7) (by decide) 9 e).mpr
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
    obtain ⟨fits, bal, seven⟩ := (cycleLabelAt_iff hL _ e).mp ho
    let w := rowWeight e
    have bounds : ∀ k ∈ magnitudes w, 0 < k ∧ k ≤ Fintype.card V := by
      intro k hk
      obtain ⟨v, _, rfl⟩ := mem_image.mp hk
      exact fits v
    have subset : magnitudes w ⊆ Icc 1 (Fintype.card V) :=
      fun k hk => mem_Icc.mpr (bounds k hk)
    have hn : 7 ≤ Fintype.card V := by
      simpa [w, seven] using card_le_card subset
    refine ⟨hn, ?_⟩
    have sizes : ∀ k ∈ magnitudes w, 3 ≤ (group w k).card :=
      fun k hk => group_card_ge_three e w bal hk (bounds k hk).1
    have enough : 21 ≤ 3 * L := calc
      21 = ∑ k ∈ magnitudes w, 3 := by simp [w, seven]
      _ ≤ ∑ k ∈ magnitudes w, (group w k).card := sum_le_sum sizes
      _ = 3 * L := card_groups e w
    by_contra! short
    have hcase : L = 7 := by omega
    subst L
    have sumSizes : (∑ k ∈ magnitudes w, 3) = ∑ k ∈ magnitudes w, (group w k).card := by
      rw [card_groups e w]
      simp [w, seven]
    have three k hk := ((sum_eq_sum_iff_of_le sizes).mp sumSizes k hk).symm
    exact twenty_one_impossible e w hn bal seven (fun k hk => (bounds k hk).1) three
  · let G : Digraph (Fin 8) := ⊥
    let g (i : Fin 8) : ℤ := i.val + 1
    have hG : Std.Asymm G.Adj := asymm_def.mpr (by simp [G])
    have hg : IsDDMLabeling G g := edgeless_ddm 8
    exact ⟨G, g, hG, hg, upper G g hG hg (Or.inl (by simp))⟩

end D5.S3.Combinatorics.EdgeLabeling.DDMOGSevenNodeThreeCycles
