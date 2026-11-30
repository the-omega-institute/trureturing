/- GID: D5/S3/Combinatorics/Poset/AtlasThickness/FunctionalBound
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Poset/AtlasThickness/FunctionalBound
   mirror-E: none(waiver:symbolic-unbounded-atlas-thickness-proof)
   anchors: []
   utility: none
   digest: Finite word posets of dimension three have unbounded plane atlas thickness. -/

import D5.S3.Combinatorics.Poset.AtlasThickness.WordOrder
import D5.S3.Combinatorics.Poset.AtlasThickness.DimensionLower
import D5.S3.Combinatorics.Poset.AtlasThickness.ChartCounting

/-! # Dimension three and unbounded atlas thickness

This answers the dimension-to-atlas-thickness direction of Felsner, Hodor, Ortali
and Wolff, *Navigating Posets with Few Maps*, arXiv:2605.20877v3, §6 item 2.
Fishburn's *Thicknesses of Ordered Sets* (1990, DOI 10.1137/0403042) gives a
qualitative obstruction via partition thickness. The tight points in each
plane chart induce an order of dimension at most two, so a cover by charts
gives a partition into subposets of dimension at most two.

Here the posets are the lexicographic powers of the six-element standard
example. Their dimension is expressed using finite rank realizers as in
`HasRealizer`. Each chart is injective as a map into the plane, and tightness
uses weak inequalities in both coordinates.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Poset.AtlasThickness

private theorem card_word (m : ℕ) : Fintype.card (Word m) = 6 ^ m := by
  induction m with
  | zero => exact Fintype.card_unit
  | succ m ih =>
      calc
        Fintype.card (Word (m + 1)) = 6 * Fintype.card (Word m) := by
          change Fintype.card ((Fin 3 × Bool) × Word m) = _
          simp [Fintype.card_prod]
        _ = 6 ^ (m + 1) := by rw [ih, Nat.pow_succ, Nat.mul_comm]

/-- The length-`m` word poset has `6^m` elements and, for positive `m`, exact
order dimension three. Every plane atlas on this same poset with `k` charts
satisfies `3^m ≤ k * 2^m`. -/
theorem word_dimension_three_atlas_card_bound (m : ℕ) (hm : 0 < m) :
    Fintype.card (Word m) = 6 ^ m ∧
      HasRealizer m 3 ∧
      (∀ d < 3, ¬ HasRealizer m d) ∧
      ∀ (k : ℕ) (charts : Fin k → Word m → ℝ × ℝ),
        IsAtlas charts → 3 ^ m ≤ k * 2 ^ m :=
  ⟨card_word m, three_realizer m, fun _ hd => no_small_realizer hm hd,
    fun _ _ hAtlas => atlas_card_bound hAtlas⟩

private theorem exists_word_length (N : ℕ) : ∃ m : ℕ, 0 < m ∧ N * 2 ^ m < 3 ^ m := by
  refine ⟨2 * (N + 1), by omega, ?_⟩
  have hN : N < 2 ^ (N + 1) :=
    Nat.lt_trans (Nat.lt_succ_self N) Nat.lt_two_pow_self
  have hbase : (2 : ℕ) * 2 ^ 2 ≤ 3 ^ 2 := by decide
  calc
    N * 2 ^ (2 * (N + 1)) < 2 ^ (N + 1) * 2 ^ (2 * (N + 1)) :=
      Nat.mul_lt_mul_of_pos_right hN (Nat.pow_pos (by decide))
    _ = (2 * 2 ^ 2) ^ (N + 1) := by rw [Nat.pow_mul, Nat.mul_pow]
    _ ≤ 3 ^ (2 * (N + 1)) := by
      rw [Nat.pow_mul]
      exact Nat.pow_le_pow_left hbase _

/-- For every `N`, some finite word poset has exact order dimension three
and admits no plane atlas with at most `N` charts. -/
theorem dimension_three_unbounded_atlas_thickness (N : ℕ) :
    ∃ m : ℕ, 0 < m ∧ Fintype.card (Word m) = 6 ^ m ∧
      HasRealizer m 3 ∧
      (∀ d < 3, ¬ HasRealizer m d) ∧
      ∀ k ≤ N, ∀ charts : Fin k → Word m → ℝ × ℝ, ¬ IsAtlas charts := by
  obtain ⟨m, hm, hgrowth⟩ := exists_word_length N
  obtain ⟨hcard, hthree, hsmall, hbound⟩ := word_dimension_three_atlas_card_bound m hm
  refine ⟨m, hm, hcard, hthree, hsmall, ?_⟩
  intro k hk charts hAtlas
  exact (Nat.not_le_of_lt hgrowth) ((hbound k charts hAtlas).trans (Nat.mul_le_mul_right _ hk))

end D5.S3.Combinatorics.Poset.AtlasThickness
