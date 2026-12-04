/- GID: D5/S3/Combinatorics/EdgeLabeling/DDMOGThreeNodeOrnaments/Classification
   generality: I
   mirror-B: D5/B/S3/Combinatorics/EdgeLabeling/DDMOGThreeNodeOrnaments/Classification
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Least common cycle lengths for at least four cycles and exactly three attachment nodes. -/

import D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.OrnamentBlocks
import D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.FiveTriangleExclusion
import Mathlib.Tactic.Ring

/-! The minimum common length for at least four directed cycles with exactly three
attachment nodes under the unshifted weighted sum. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset
open scoped BigOperators

namespace D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments

variable {α : Type*} [Fintype α]

/-- The signed balances partition the total label sum into twice one side from
each positive magnitude. -/
private theorem even_label_sum_of_balanced {m n : ℕ}
    (offset : α ≃ Fin m) (w : α → ℤ)
    (fits : ∀ v, 0 < (w v).natAbs) (bal : Balanced n offset w) :
    Even (m * n + m * (m + 1) / 2) := by
  have evenSum : Even (∑ v, label n offset v) := by
    rw [← sum_groups w (label n offset)]
    refine ⟨∑ k ∈ magnitudes w, ∑ v ∈ positive w k, label n offset v, ?_⟩
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    have hpos : 0 < k := by
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hk
      exact fits v
    rw [sum_label_group offset w bal hk hpos, two_mul]
  have hsum : ∑ i : Fin m, (i.val + 1) = m * (m + 1) / 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => i + 1), Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_id, mul_one]
    have h := Finset.sum_range_id_mul_two m
    have hs : m * (m - 1) + m * 2 = m * (m + 1) := by
      cases m with
      | zero => simp
      | succ j => simp only [Nat.add_sub_cancel]; ring
    omega
  rwa [sum_label n offset, hsum] at evenSum

private theorem no_triangles_of_mod_four_two {n p : ℕ}
    (offset : Fin p × Fin 3 ≃ Fin (p * 3))
    (fits : ∀ v, 0 < (rowWeight offset v).natAbs)
    (bal : Balanced n offset (rowWeight offset)) (hp : p % 4 = 2) : False := by
  have even := even_label_sum_of_balanced offset (rowWeight offset) fits bal
  rw [even_iff_two_dvd] at even
  have hq : p = 4 * (p / 4) + 2 := by omega
  rw [hq] at even
  have hm : (4 * (p / 4) + 2) * 3 = 4 * (3 * (p / 4) + 1) + 2 := by omega
  rw [hm] at even
  have hrearrange (t : ℕ) :
      ((4 * t + 2) * (4 * t + 2 + 1)) = 2 * (2 * (4 * t * t + 5 * t + 1) + 1) := by
    ring
  rw [hrearrange, Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at even
  apply Nat.not_even_iff_odd.mpr ?_ (even_iff_two_dvd.mpr even)
  have factor (t : ℕ) : (4 * t + 2) * n = 2 * ((2 * t + 1) * n) := by ring
  rw [factor]
  let t := 3 * (p / 4) + 1
  refine ⟨(2 * t + 1) * n + (4 * t * t + 5 * t + 1), ?_⟩
  change 2 * ((2 * t + 1) * n) + (2 * (4 * t * t + 5 * t + 1) + 1) = _
  ring

private theorem triangles_unavailable {p : ℕ} (hp : 4 ≤ p)
    (hcase : ¬ (4 ∣ p ∨ Odd p ∧ 7 ≤ p)) : 3 ∉ threeNodeLengths p := by
  intro h
  obtain ⟨n, _, offset, fits, balance, three⟩ := mem_threeNodeLengths_iff.mp h
  by_cases ht : p % 4 = 2
  · exact no_triangles_of_mod_four_two offset (fun v => (fits v).1) balance ht
  · have hnot4 : ¬ 4 ∣ p := fun h4 => hcase (Or.inl h4)
    have hodd : Odd p := ⟨p / 2, by omega⟩
    have hsmall : p < 7 := lt_of_not_ge (fun h7 => hcase (Or.inr ⟨hodd, h7⟩))
    have hp5 : p = 5 := by obtain ⟨k, hk⟩ := hodd; omega
    subst p
    apply FiveTriangles.no_five_triangle_ornament n offset ?_ three balance
    intro k hk
    obtain ⟨v, _, rfl⟩ := mem_image.mp hk
    exact (fits v).2

/-- For at least four cycles, the least common length is three for multiples
of four and odd counts at least seven, and four for all other counts. -/
theorem threeNode_minimum_lengths_ge_four {p : ℕ} (hp : 4 ≤ p) :
    IsLeast (threeNodeLengths p) (if 4 ∣ p ∨ Odd p ∧ 7 ≤ p then 3 else 4) := by
  have lower {L : ℕ} (hL : L ∈ threeNodeLengths p) : 3 ≤ L :=
    (mem_threeNodeLengths_iff.mp hL).elim (fun _ ho => ho.1)
  split
  · rename_i hcase
    obtain ⟨n, _, e, he⟩ := OrnamentBlocks.triangles_upper_family (by omega) hcase
    exact ⟨mem_threeNodeLengths_iff.mpr ⟨n, by decide, e, he⟩, fun _ hL => lower hL⟩
  · rename_i hcase
    have hp' : p = 5 ∨ 6 ≤ p := by
      have hp4 : p ≠ 4 := by
        rintro rfl
        exact hcase (Or.inl (dvd_refl 4))
      omega
    obtain ⟨e, he⟩ := OrnamentBlocks.quadrilaterals_upper_family (n := 3) (by decide) hp'
    refine ⟨mem_threeNodeLengths_iff.mpr ⟨3, by decide, e, he⟩, ?_⟩
    intro L hL
    have hmin := lower hL
    have hn : L ≠ 3 := fun he => triangles_unavailable hp hcase (he ▸ hL)
    omega

end D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments
