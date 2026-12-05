/- GID: D5/S3/Combinatorics/EdgeLabeling/DDMOGSquareDiagonal
   generality: I
   mirror-B: D5/B/S3/Combinatorics/EdgeLabeling/DDMOGSquareDiagonal
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Square ornaments and minimum common length on the equal-count diagonal. -/

import D5.S3.Combinatorics.EdgeLabeling.DDMOGFiveNodeFourCycles
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Group.Int.Sum
import Mathlib.Tactic.Linarith

/-! The length-four slice of Question 1.9 and the equal-count diagonal of Question 1.10
of arXiv:2611.10196v1. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset
open scoped BigOperators

namespace D5.S3.Combinatorics.EdgeLabeling.DDMOGSquareDiagonal

open DDMOGThreeNodeOrnaments
open DDMOGThreeNodeOrnaments.OrnamentBlocks
open DDMOGFiveNodeFourCycles (square_sign_cards)
open AceskaLortRippergerSparsest14

/-- The zero-based offsets in the four columns run through disjoint intervals.
The last two columns traverse their intervals in reverse order. -/
private def reflectedOffset {s : ℕ} (v : Fin s × Fin 4) : Fin (s * 4) :=
  ⟨![v.1.val, 2 * s + v.1.val, 2 * s - 1 - v.1.val, 4 * s - 1 - v.1.val] v.2,
    by obtain ⟨i, j⟩ := v
       have hi := i.isLt
       fin_cases j <;> simp <;> omega⟩

private noncomputable def reflectedRows (s : ℕ) : Fin s × Fin 4 ≃ Fin (s * 4) :=
  Equiv.ofBijective reflectedOffset
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
      rintro ⟨i, j⟩ ⟨i', j'⟩ h
      have hi := i.isLt
      have hi' := i'.isLt
      have hv :
          ![i.val, 2 * s + i.val, 2 * s - 1 - i.val, 4 * s - 1 - i.val] j =
          ![i'.val, 2 * s + i'.val, 2 * s - 1 - i'.val, 4 * s - 1 - i'.val] j' :=
        congrArg Fin.val h
      clear h
      have hcol : j = j' := by
        fin_cases j <;> fin_cases j' <;> simp [Matrix.cons_val] at hv <;>
          (first | rfl | exfalso; omega)
      subst j'
      refine Prod.ext (Fin.ext ?_) rfl
      change i.val = i'.val
      fin_cases j <;> simp [Matrix.cons_val] at hv <;> omega,
      by simp⟩)

private def oddMagnitudes (s : ℕ) : Finset ℕ :=
  (range s).image fun i => 2 * i + 1

private theorem reflected_weight {s : ℕ} (i : Fin s) (j : Fin 4) :
    rowWeight (reflectedRows s) (i, j) =
      ![(2 * s - 1 - 2 * i.val : ℤ), -(2 * s - 1 - 2 * i.val : ℤ),
        -(2 * s - 1 - 2 * i.val : ℤ), (2 * s - 1 - 2 * i.val : ℤ)] j := by
  have hi := i.isLt
  fin_cases j
  · change ((4 * s - 1 - i.val : ℕ) : ℤ) - (↑(2 * s + i.val) : ℤ) =
      2 * s - 1 - 2 * i.val
    omega
  · change (i.val : ℤ) - (↑(2 * s - 1 - i.val) : ℤ) = -(2 * s - 1 - 2 * i.val)
    omega
  · change (↑(2 * s + i.val) : ℤ) - (↑(4 * s - 1 - i.val) : ℤ) =
      -(2 * s - 1 - 2 * i.val)
    omega
  · change (↑(2 * s - 1 - i.val) : ℤ) - (i.val : ℤ) = 2 * s - 1 - 2 * i.val
    omega

private theorem reflected_magnitudes (s : ℕ) :
    magnitudes (rowWeight (reflectedRows s)) = oddMagnitudes s := by
  have magnitude (i : Fin s) (j : Fin 4) :
      (rowWeight (reflectedRows s) (i, j)).natAbs = 2 * (s - 1 - i.val) + 1 := by
    have hi := i.isLt
    rw [reflected_weight]
    fin_cases j <;> simp <;> omega
  ext k
  simp only [magnitudes, oddMagnitudes, mem_image, mem_range, mem_univ, true_and]
  constructor
  · rintro ⟨⟨i, j⟩, rfl⟩
    exact ⟨s - 1 - i.val, by have := i.isLt; omega, (magnitude i j).symm⟩
  · rintro ⟨i, hi, rfl⟩
    refine ⟨(⟨s - 1 - i, by omega⟩, 0), ?_⟩
    rw [magnitude]
    dsimp
    omega

private theorem reflected_balanced (n s : ℕ) :
    Balanced n (reflectedRows s) (rowWeight (reflectedRows s)) := by
  intro k _
  simp only [positive, negative, sum_filter, Fintype.sum_prod_type, reflected_weight]
  apply sum_congr rfl
  intro i _
  have hi := i.isLt
  have offset (j : Fin 4) :
      label n (reflectedRows s) (i, j) = n + (reflectedOffset (i, j)).val + 1 := rfl
  simp only [Fin.sum_univ_four, offset, reflectedOffset, Matrix.cons_val,
    Nat.succ_eq_add_one, Nat.reduceAdd, neg_sub]
  have hminus : (2 : ℤ) * i.val - (2 * s - 1) ≠ k := by omega
  have hplus : (2 : ℤ) * s - 1 - 2 * i.val ≠ -(k : ℤ) := by omega
  by_cases h : (2 : ℤ) * s - 1 - 2 * i.val = k
  · have hm : (2 : ℤ) * i.val - (2 * s - 1) = -(k : ℤ) := by omega
    have hk : (k : ℤ) ≠ -(k : ℤ) := by omega
    have hk' : -(k : ℤ) ≠ (k : ℤ) := Ne.symm hk
    simp [h, hm, hk, hk']
    omega
  · have hm : (2 : ℤ) * i.val - (2 * s - 1) ≠ -(k : ℤ) := by omega
    simp [h, hm, hminus, hplus]

private theorem reflected_valid (n s : ℕ) : HasMagnitudes n s 4 (oddMagnitudes s) :=
  ⟨reflectedRows s, reflected_balanced n s, reflected_magnitudes s⟩

private theorem square_labels {s p n : ℕ} (hs : 0 < s) (hp : s ≤ p)
    (hn : 2 * s - 1 ≤ n) : ∃ o, WeightedSum.CycleLabelAt (p := p) (L := 4) s n o := by
  have block (m : ℕ) : HasMagnitudes m 1 4 {1} := by
    simpa [oddMagnitudes] using reflected_valid m 1
  have subset : ({1} : Finset ℕ) ⊆ oddMagnitudes s := by
    rw [singleton_subset_iff]
    exact mem_image.mpr ⟨0, mem_range.mpr hs, rfl⟩
  -- A shifted copy of the one-row seed uses the next four consecutive offsets.
  have allRows := (reflected_valid n s).append_repeat block subset (p - s)
  rw [Nat.one_mul, Nat.add_sub_of_le hp] at allRows
  obtain ⟨e, bal, support⟩ := allRows
  refine ⟨oneBased e, (cycleLabelAt_iff (by decide) n e).mpr ⟨?_, bal, ?_⟩⟩
  · intro v
    have hv : (rowWeight e v).natAbs ∈ oddMagnitudes s := by
      rw [← support]
      exact mem_image.mpr ⟨v, mem_univ _, rfl⟩
    obtain ⟨i, hi, he⟩ := mem_image.mp hv
    have := mem_range.mp hi
    omega
  · have inj : Function.Injective (fun i : ℕ => 2 * i + 1) := by
      intro i j h
      change 2 * i + 1 = 2 * j + 1 at h
      omega
    rw [support, oddMagnitudes, card_image_of_injective _ inj, card_range]

private theorem square_count {s p n : ℕ} {o : Fin p × Fin 4 → ℤ}
    (ho : WeightedSum.CycleLabelAt s n o) : s ≤ p := by
  obtain ⟨e, rfl⟩ := exists_oneBased ho.1
  obtain ⟨fits, bal, count⟩ := (cycleLabelAt_iff (by decide) n e).mp ho
  let w := rowWeight e
  have sizes (k : ℕ) (hk : k ∈ magnitudes w) : 4 ≤ (group w k).card := by
    obtain ⟨v, _, hv⟩ := mem_image.mp hk
    have hpos : 0 < k := hv ▸ (fits v).1
    have three := group_card_ge_three e w bal hk hpos
    have parts := card_group w hpos
    have equal : (positive w k).card = (negative w k).card := square_sign_cards e k
    omega
  have total : 4 * s ≤ p * 4 := calc
    4 * s = ∑ k ∈ magnitudes w, 4 := by simp [w, count, Nat.mul_comm]
    _ ≤ ∑ k ∈ magnitudes w, (group w k).card := sum_le_sum sizes
    _ = p * 4 := card_groups e w
  omega

private theorem twice_sum_indices {m : ℕ} (hm : 1 ≤ m) :
    2 * (∑ i ∈ range m, (i : ℤ)) = (m : ℤ) * ((m : ℤ) - 1) := by
  have h := congrArg (fun x : ℕ => (x : ℤ)) (sum_range_id_mul_two m)
  push_cast [Nat.cast_sub hm] at h
  simpa only [mul_comm] using h

private theorem triangle_top_labels {s n : ℕ} (hs : 0 < s) (hn : s ≤ n)
    (selected : Finset (Fin (s * 3))) (hcard : selected.card = s)
    (total : s * 3 * n + (∑ i : Fin (s * 3), (i.val + 1)) =
      2 * (s * n + ∑ i ∈ selected, (i.val + 1))) : False := by
  let offset : Fin (s * 3) ↪ ℤ :=
    ⟨fun i => (i.val : ℤ) + 1, fun i j h => Fin.ext (by
      change (i.val : ℤ) + 1 = (j.val : ℤ) + 1 at h
      omega)⟩
  have upper (x : ℤ) (hx : x ∈ selected.map offset) : x ≤ (s : ℤ) * 3 := by
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    change (i.val : ℤ) + 1 ≤ (s : ℤ) * 3
    have := i.isLt
    omega
  have bound := Finset.sum_le_sum_range upper
  rw [card_map, hcard, sum_map, sum_sub_distrib, sum_const, card_range,
    nsmul_eq_mul] at bound
  change (∑ i ∈ selected, ((i.val : ℤ) + 1)) ≤
    (s : ℤ) * ((s : ℤ) * 3) - ∑ i ∈ range s, (i : ℤ) at bound
  have totalInt :
      (s : ℤ) * 3 * n + (∑ i : Fin (s * 3), ((i.val : ℤ) + 1)) =
        2 * ((s : ℤ) * n + ∑ i ∈ selected, ((i.val : ℤ) + 1)) := by
    exact_mod_cast total
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => (i : ℤ) + 1), sum_add_distrib,
    sum_const, card_range, nsmul_eq_mul, mul_one, Nat.cast_mul, Nat.cast_ofNat] at totalInt
  have allSum := twice_sum_indices (m := s * 3) (by omega)
  push_cast at allSum
  have topSum := twice_sum_indices (m := s) hs
  have hs' : 0 < (s : ℤ) := by exact_mod_cast hs
  have hn' : (s : ℤ) ≤ n := by exact_mod_cast hn
  have prod := mul_le_mul_of_nonneg_left hn' hs'.le
  nlinarith only [bound, totalInt, allSum, topSum, prod, hs']

private theorem triangles_impossible {s n : ℕ} (hs : 0 < s)
    {o : Fin s × Fin 3 → ℤ} (ho : WeightedSum.CycleLabelAt s n o) : False := by
  classical
  obtain ⟨e, rfl⟩ := exists_oneBased ho.1
  obtain ⟨fits, bal, count⟩ := (cycleLabelAt_iff (by decide) n e).mp ho
  let w := rowWeight e
  have bounds (k : ℕ) (hk : k ∈ magnitudes w) : 0 < k ∧ k ≤ n := by
    obtain ⟨v, _, rfl⟩ := mem_image.mp hk
    exact fits v
  have subset : magnitudes w ⊆ Icc 1 n := fun k hk => mem_Icc.mpr (bounds k hk)
  have hn : s ≤ n := by simpa [w, count] using card_le_card subset
  have sizes (k : ℕ) (hk : k ∈ magnitudes w) : 3 ≤ (group w k).card :=
    group_card_ge_three e w bal hk (bounds k hk).1
  have sumSizes : (∑ k ∈ magnitudes w, 3) = ∑ k ∈ magnitudes w, (group w k).card := by
    rw [card_groups e w]
    simp [w, count]
  have singleton (k : ↥(magnitudes w)) :
      ∃ v ∈ group w k.val, (∑ x ∈ group w k.val, label n e x) = 2 * label n e v := by
    have three := ((sum_eq_sum_iff_of_le sizes).mp sumSizes k k.property).symm
    obtain ⟨_, _, v, _, _, hv, _, _, hsum⟩ :=
      triple e w bal k.property (bounds k k.property).1 three
    exact ⟨v, hv, hsum⟩
  choose vertex hmem hsum using singleton
  let offset : ↥(magnitudes w) ↪ Fin (s * 3) :=
    ⟨fun k => e (vertex k), fun k l h => by
      have hvl : vertex k = vertex l := e.injective h
      have hk := (mem_filter.mp (hmem k)).2
      have hl := (mem_filter.mp (hmem l)).2
      rw [hvl] at hk
      exact Subtype.ext (hk.symm.trans hl)⟩
  let selected := (magnitudes w).attach.map offset
  have hcard : selected.card = s := by simp [selected, w, count]
  apply triangle_top_labels hs hn selected hcard
  calc
    s * 3 * n + (∑ i : Fin (s * 3), (i.val + 1)) = ∑ x, label n e x := (sum_label n e).symm
    _ = ∑ k ∈ magnitudes w, ∑ x ∈ group w k, label n e x :=
      (sum_groups w (label n e)).symm
    _ = ∑ k ∈ (magnitudes w).attach, ∑ x ∈ group w k.val, label n e x :=
      (sum_attach _ (fun k => ∑ x ∈ group w k, label n e x)).symm
    _ = ∑ k ∈ (magnitudes w).attach, 2 * (n + ((offset k).val + 1)) := by
      apply sum_congr rfl
      intro k _
      change _ = 2 * (n + ((e (vertex k)).val + 1))
      simpa only [label, Nat.add_assoc] using hsum k
    _ = 2 * (s * n + ∑ i ∈ selected, (i.val + 1)) := by
      have mapped := sum_map (magnitudes w).attach offset (fun i => n + (i.val + 1))
      change (∑ i ∈ selected, (n + (i.val + 1))) = _ at mapped
      rw [← mul_sum, ← mapped, sum_add_distrib]
      simp [hcard]

/-- For every positive attachment count, square ornaments exist exactly when there are at
least as many cycles as attachment vertices. The reflected rows followed by consecutive
blocks work on every oriented DDM base of order at least `2 * s - 1`. For exactly `s`
cycles the attained minimum common length is four. -/
theorem square_ornaments_and_diagonal :
    ∀ s : ℕ, 0 < s →
      (∀ p : ℕ,
        (∃ (V : Type) (_ : Fintype V) (G : Digraph V) (g : V → ℤ),
          Std.Asymm G.Adj ∧ IsDDMLabeling G g ∧
            ∃ h, WeightedSum.UnshiftedAttachment s G g (WeightedSum.cycles p 4) h) ↔ s ≤ p) ∧
      (∀ {V : Type} [Fintype V] (G : Digraph V) (g : V → ℤ),
        Std.Asymm G.Adj → IsDDMLabeling G g →
          (∀ p : ℕ, s ≤ p → 2 * s - 1 ≤ Fintype.card V →
            ∃ h, WeightedSum.UnshiftedAttachment s G g (WeightedSum.cycles p 4) h) ∧
          (∀ L : ℕ, (∃ hL : 3 ≤ L, letI : NeZero L := ⟨by omega⟩
            ∃ h, WeightedSum.UnshiftedAttachment s G g (WeightedSum.cycles s L) h) → 4 ≤ L)) := by
  intro s hs
  have upper {V : Type} [Fintype V] (G : Digraph V) (g : V → ℤ)
      (hG : Std.Asymm G.Adj) (hg : IsDDMLabeling G g) {p : ℕ}
      (hp : s ≤ p) (hn : 2 * s - 1 ≤ Fintype.card V) :
      ∃ h, WeightedSum.UnshiftedAttachment s G g (WeightedSum.cycles p 4) h :=
    (WeightedSum.exists_cycleLabelAt_iff_attachment (by decide) hG hg).mp (square_labels hs hp hn)
  constructor
  · intro p
    constructor
    · rintro ⟨V, inst, G, g, hG, hg, h, hh⟩
      let _ := inst
      obtain ⟨o, ho⟩ :=
        (WeightedSum.exists_cycleLabelAt_iff_attachment (by decide) hG hg).mpr ⟨h, hh⟩
      exact square_count ho
    · intro hp
      let n := 2 * s - 1
      let G : Digraph (Fin n) := ⊥
      let g (i : Fin n) : ℤ := i.val + 1
      have hG : Std.Asymm G.Adj := asymm_def.mpr (by simp [G])
      have hg : IsDDMLabeling G g := edgeless_ddm n
      exact ⟨Fin n, inferInstance, G, g, hG, hg, upper G g hG hg hp (by simp [n])⟩
  · intro V _ G g hG hg
    refine ⟨fun _ => upper G g hG hg, ?_⟩
    rintro L ⟨hL, h, hh⟩
    by_contra! short
    have : L = 3 := by omega
    subst L
    obtain ⟨o, ho⟩ :=
      (WeightedSum.exists_cycleLabelAt_iff_attachment (by decide) hG hg).mpr ⟨h, hh⟩
    exact triangles_impossible hs ho

end D5.S3.Combinatorics.EdgeLabeling.DDMOGSquareDiagonal
