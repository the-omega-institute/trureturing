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

/-- The third block starts at `2 * s` and has even length. -/
private def fourthStart (s : ℕ) : ℕ :=
  2 * s + 2 * ((s + 1) / 2)

/-- Even gaps come from the odd blocks and odd gaps from the even blocks.
The second copy of the largest gap always joins the two odd-block midpoints. -/
private def firstPairStart (s k : ℕ) : ℕ :=
  if k % 2 = 0 then s / 2 - k / 2 else 2 * s + (s + 1) / 2 - 1 - k / 2

private def secondPairStart (s k : ℕ) : ℕ :=
  if k = s then s / 2
  else if k % 2 = 0 then s + s / 2 - k / 2
  else fourthStart s + s / 2 - 1 - k / 2

private def squareRow (s k : ℕ) (j : Fin 4) : ℕ :=
  let a := firstPairStart s k
  let b := secondPairStart s k
  ![a, b, a + k, b + k] j

private theorem squareRow_lt {s k : ℕ} (hk : 0 < k) (hks : k ≤ s) (j : Fin 4) :
    squareRow s k j < s * 4 := by
  have hhalf : s / 2 + (s + 1) / 2 = s := by omega
  fin_cases j <;> simp only [squareRow, Matrix.cons_val_zero', Matrix.cons_val_succ',
    firstPairStart, secondPairStart, fourthStart] <;> split_ifs <;> omega

/-- An endpoint recovers its gap by reflection in its block, with the two
midpoints reserved for the gap `s`. -/
private def gapAt (s x : ℕ) : ℕ :=
  if x = s / 2 ∨ x = s + s / 2 then s
  else
    let reflectionSum :=
      if x ≤ 2 * (s / 2) then 2 * (s / 2)
      else if x < 2 * s then 2 * (s + s / 2)
      else if x < fourthStart s then 2 * s + fourthStart s - 1
      else fourthStart s + 4 * s - 1
    (2 * x - reflectionSum) + (reflectionSum - 2 * x)

private theorem gapAt_squareRow {s k : ℕ} (hk : 0 < k) (hks : k ≤ s) (j : Fin 4) :
    gapAt s (squareRow s k j) = k := by
  fin_cases j <;>
    simp only [gapAt, squareRow, Matrix.cons_val_zero', Matrix.cons_val_succ',
      firstPairStart, secondPairStart, fourthStart] <;>
    split_ifs <;> omega

private theorem squareRow_injective {s k : ℕ} (hk : 0 < k) (hks : k ≤ s) :
    Function.Injective (squareRow s k) := by
  let a := firstPairStart s k
  let b := secondPairStart s k
  have disjoint : a ≠ b ∧ a + k ≠ b ∧ a ≠ b + k := by
    dsimp [a, b, firstPairStart, secondPairStart, fourthStart]
    split_ifs <;> omega
  intro j j' h
  change ![a, b, a + k, b + k] j = ![a, b, a + k, b + k] j' at h
  apply Fin.ext
  fin_cases j <;> fin_cases j' <;>
    simp only [Matrix.cons_val_zero', Matrix.cons_val_succ'] at h <;> omega

private def squareOffset {s : ℕ} (v : Fin s × Fin 4) : Fin (s * 4) :=
  ⟨squareRow s (v.1.val + 1) v.2, squareRow_lt (by omega) v.1.isLt v.2⟩

private noncomputable def squareRows (s : ℕ) : Fin s × Fin 4 ≃ Fin (s * 4) :=
  Equiv.ofBijective squareOffset
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
      rintro ⟨i, j⟩ ⟨i', j'⟩ h
      have hv : squareRow s (i.val + 1) j = squareRow s (i'.val + 1) j' :=
        congrArg Fin.val h
      have hk := congrArg (gapAt s) hv
      rw [gapAt_squareRow (by omega) i.isLt, gapAt_squareRow (by omega) i'.isLt] at hk
      have hi : i = i' := Fin.ext (by omega)
      subst i'
      exact Prod.ext rfl (squareRow_injective (by omega) i.isLt hv),
      by simp⟩)

private theorem square_weight {s : ℕ} (i : Fin s) (j : Fin 4) :
    let k : ℤ := (i.val : ℤ) + 1
    rowWeight (squareRows s) (i, j) = ![k, -k, -k, k] j := by
  let a := firstPairStart s (i.val + 1)
  let b := secondPairStart s (i.val + 1)
  fin_cases j
  · change ((b + (i.val + 1) : ℕ) : ℤ) - (b : ℤ) = (i.val : ℤ) + 1
    omega
  · change (a : ℤ) - ((a + (i.val + 1) : ℕ) : ℤ) = -((i.val : ℤ) + 1)
    omega
  · change (b : ℤ) - ((b + (i.val + 1) : ℕ) : ℤ) = -((i.val : ℤ) + 1)
    omega
  · change ((a + (i.val + 1) : ℕ) : ℤ) - (a : ℤ) = (i.val : ℤ) + 1
    omega

private theorem square_magnitudes (s : ℕ) :
    magnitudes (rowWeight (squareRows s)) = Icc 1 s := by
  have magnitude (i : Fin s) (j : Fin 4) :
      (rowWeight (squareRows s) (i, j)).natAbs = i.val + 1 := by
    rw [square_weight]
    fin_cases j <;> simp <;> omega
  ext k
  simp only [magnitudes, mem_image, mem_univ, true_and, mem_Icc]
  constructor
  · rintro ⟨⟨i, j⟩, rfl⟩
    rw [magnitude]
    exact ⟨by omega, i.isLt⟩
  · rintro ⟨hk, hks⟩
    refine ⟨(⟨k - 1, by omega⟩, 0), ?_⟩
    rw [magnitude]
    dsimp
    omega

private theorem square_balanced (n s : ℕ) :
    Balanced n (squareRows s) (rowWeight (squareRows s)) := by
  intro k hk
  have hkpos : 0 < k := (mem_Icc.mp (square_magnitudes s ▸ hk)).1
  simp only [positive, negative, sum_filter, Fintype.sum_prod_type, square_weight]
  apply sum_congr rfl
  intro i _
  have offset (j : Fin 4) :
      label n (squareRows s) (i, j) = n + squareRow s (i.val + 1) j + 1 := rfl
  simp only [Fin.sum_univ_four, offset, squareRow, Matrix.cons_val]
  have hneg : -((i.val : ℤ) + 1) ≠ (k : ℤ) := by omega
  have hpos : (i.val : ℤ) + 1 ≠ -(k : ℤ) := by omega
  have heq : -((i.val : ℤ) + 1) = -(k : ℤ) ↔ (i.val : ℤ) + 1 = k := by omega
  have hkneg : (k : ℤ) ≠ -(k : ℤ) := by omega
  have hkneg' := Ne.symm hkneg
  by_cases h : (i.val : ℤ) + 1 = k <;>
    simp only [h, heq, hneg, hpos, hkneg, hkneg', ite_false, ite_true] <;> omega

private theorem square_labels {s p n : ℕ} (hs : 0 < s) (hp : s ≤ p) (hn : s ≤ n) :
    ∃ o, WeightedSum.CycleLabelAt (p := p) (L := 4) s n o := by
  have block (m : ℕ) : HasMagnitudes m 1 4 {1} :=
    ⟨squareRows 1, square_balanced m 1, by rw [square_magnitudes]; decide⟩
  have subset : ({1} : Finset ℕ) ⊆ Icc 1 s := by
    rw [singleton_subset_iff, mem_Icc]
    exact ⟨le_rfl, hs⟩
  have seed : HasMagnitudes n s 4 (Icc 1 s) :=
    ⟨squareRows s, square_balanced n s, square_magnitudes s⟩
  have allRows := seed.append_repeat block subset (p - s)
  rw [Nat.one_mul, Nat.add_sub_of_le hp] at allRows
  obtain ⟨e, bal, support⟩ := allRows
  refine ⟨oneBased e, (cycleLabelAt_iff (by decide) n e).mpr ⟨?_, bal, ?_⟩⟩
  · intro v
    have hv : (rowWeight e v).natAbs ∈ Icc 1 s := by
      rw [← support]
      exact mem_image.mpr ⟨v, mem_univ _, rfl⟩
    obtain ⟨hpos, hle⟩ := mem_Icc.mp hv
    exact ⟨hpos, hle.trans hn⟩
  · rw [support, Nat.card_Icc]
    omega

private theorem base_order {s p L n : ℕ} [NeZero L] (hL : 3 ≤ L)
    {o : Fin p × Fin L → ℤ} (ho : WeightedSum.CycleLabelAt s n o) : s ≤ n := by
  obtain ⟨e, rfl⟩ := exists_oneBased ho.1
  obtain ⟨fits, _, count⟩ := (cycleLabelAt_iff hL n e).mp ho
  have subset : magnitudes (rowWeight e) ⊆ Icc 1 n := by
    intro k hk
    obtain ⟨v, _, rfl⟩ := mem_image.mp hk
    exact mem_Icc.mpr (fits v)
  simpa [count] using card_le_card subset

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
  have hn := base_order (by decide) ho
  obtain ⟨e, rfl⟩ := exists_oneBased ho.1
  obtain ⟨fits, bal, count⟩ := (cycleLabelAt_iff (by decide) n e).mp ho
  let w := rowWeight e
  have bounds (k : ℕ) (hk : k ∈ magnitudes w) : 0 < k ∧ k ≤ n := by
    obtain ⟨v, _, rfl⟩ := mem_image.mp hk
    exact fits v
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

/-- For a positive attachment count `s`, square ornaments exist on a specified
oriented DDM base exactly when both the number of squares and the base order
are at least `s`. With exactly `s` cycles the least common length is four
on every base of order at least `s`. -/
theorem square_ornaments_and_diagonal :
    ∀ s : ℕ, 0 < s →
      (∀ p : ℕ,
        (∃ (V : Type) (_ : Fintype V) (G : Digraph V) (g : V → ℤ),
          Std.Asymm G.Adj ∧ IsDDMLabeling G g ∧
            ∃ h, WeightedSum.UnshiftedAttachment s G g (WeightedSum.cycles p 4) h) ↔ s ≤ p) ∧
      (∀ {V : Type} [Fintype V] (G : Digraph V) (g : V → ℤ),
        Std.Asymm G.Adj → IsDDMLabeling G g →
          (∀ p : ℕ, (∃ h, WeightedSum.UnshiftedAttachment s G g (WeightedSum.cycles p 4) h) ↔
            s ≤ p ∧ s ≤ Fintype.card V) ∧
          (∀ L : ℕ, (∃ hL : 3 ≤ L, letI : NeZero L := ⟨by omega⟩
            ∃ h, WeightedSum.UnshiftedAttachment s G g (WeightedSum.cycles s L) h) → 4 ≤ L)) := by
  intro s hs
  have fixedBase {V : Type} [Fintype V] (G : Digraph V) (g : V → ℤ)
      (hG : Std.Asymm G.Adj) (hg : IsDDMLabeling G g) (p : ℕ) :
      (∃ h, WeightedSum.UnshiftedAttachment s G g (WeightedSum.cycles p 4) h) ↔
        s ≤ p ∧ s ≤ Fintype.card V := by
    rw [← WeightedSum.exists_cycleLabelAt_iff_attachment (by decide) hG hg]
    constructor
    · rintro ⟨o, ho⟩
      exact ⟨square_count ho, base_order (by decide) ho⟩
    · rintro ⟨hp, hn⟩
      exact square_labels hs hp hn
  constructor
  · intro p
    constructor
    · rintro ⟨V, inst, G, g, hG, hg, h, hh⟩
      let _ := inst
      exact ((fixedBase G g hG hg p).mp ⟨h, hh⟩).1
    · intro hp
      let G : Digraph (Fin s) := ⊥
      let g (i : Fin s) : ℤ := i.val + 1
      have hG : Std.Asymm G.Adj := asymm_def.mpr (by simp [G])
      have hg : IsDDMLabeling G g := edgeless_ddm s
      exact ⟨Fin s, inferInstance, G, g, hG, hg, (fixedBase G g hG hg p).mpr ⟨hp, by simp⟩⟩
  · intro V _ G g hG hg
    refine ⟨fixedBase G g hG hg, ?_⟩
    rintro L ⟨hL, h, hh⟩
    by_contra! short
    have : L = 3 := by omega
    subst L
    obtain ⟨o, ho⟩ :=
      (WeightedSum.exists_cycleLabelAt_iff_attachment (by decide) hG hg).mpr ⟨h, hh⟩
    exact triangles_impossible hs ho

end D5.S3.Combinatorics.EdgeLabeling.DDMOGSquareDiagonal
