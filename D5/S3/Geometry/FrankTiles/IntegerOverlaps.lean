/- GID: D5/S3/Geometry/FrankTiles/IntegerOverlaps
   generality: I
   mirror-B: D5/B/S3/Geometry/FrankTiles/IntegerOverlaps
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The real digit-series tile, integer translates, and the overlap recursion. -/

import D5.S3.Geometry.FrankTiles.ContactGraph
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Data.Int.Interval
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

/-! The real digit-series tile, integer translates, and the overlap recursion. -/

section

set_option autoImplicit false
open scoped BigOperators Topology
open Filter

namespace FrankContact

open FrankAbsorption

noncomputable section

private def weight (n : ℕ) : ℝ := (1 / 3 : ℝ) ^ (n + 1)

private theorem weight_nonneg (n : ℕ) : 0 ≤ weight n := by
  unfold weight
  positivity

private theorem weight_summable : Summable weight := by
  change Summable (fun n : ℕ => (1 / 3 : ℝ) ^ (n + 1))
  simp only [pow_succ']
  exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _

private theorem weight_tsum : (∑' n, weight n) = (1 / 2 : ℝ) := by
  simp only [weight, pow_succ', tsum_mul_left]
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

/-- The base-three digit series from the paper's definition of the tile. -/
def expansion (k : ℕ) (w : ℕ → Digit) : ℝ :=
  ∑' n, (digitValue k (w n) : ℝ) * weight n

def tile (k : ℕ) : Set ℝ := Set.range (expansion k)

/-- Points belonging to both the tile and its translate by the integer displacement. -/
def overlap (k : ℕ) (s : ℤ) : Set ℝ := {x | x ∈ tile k ∧ x - (s : ℝ) ∈ tile k}

/-- Sign folding translates the overlap by the negative displacement. -/
theorem overlap_neg_eq_image (k : ℕ) (s : ℤ) :
    overlap k (-s) = (fun x : ℝ => x - (s : ℝ)) '' overlap k s := by
  ext x
  change (x ∈ tile k ∧ x - ((-s : ℤ) : ℝ) ∈ tile k) ↔
    ∃ y : ℝ, (y ∈ tile k ∧ y - (s : ℝ) ∈ tile k) ∧ y - (s : ℝ) = x
  push_cast
  constructor
  · rintro ⟨hx, hy⟩
    have heq : x - -(s : ℝ) - (s : ℝ) = x := by ring
    exact ⟨x - -(s : ℝ), ⟨hy, heq.symm ▸ hx⟩, heq⟩
  · rintro ⟨y, ⟨hy, hx⟩, rfl⟩
    have heq : y - (s : ℝ) - -(s : ℝ) = y := by ring
    exact ⟨hx, heq.symm ▸ hy⟩

private theorem digit_bounds (k : ℕ) (d : Digit) :
    (-1 : ℝ) ≤ (digitValue k d : ℝ) ∧ (digitValue k d : ℝ) ≤ (modulus k : ℝ) := by
  obtain ⟨h₀, h₁, h₂⟩ := digitValue_alphabet k
  have hM : (0 : ℤ) ≤ modulus k := by unfold modulus; omega
  have hMreal : (0 : ℝ) ≤ (modulus k : ℝ) := by exact_mod_cast hM
  fin_cases d <;> simp [h₀, h₁, h₂] <;> linarith [hMreal]

private theorem expansion_summable (k : ℕ) (w : ℕ → Digit) :
    Summable (fun n => (digitValue k (w n) : ℝ) * weight n) := by
  apply (weight_summable.mul_left ((modulus k : ℝ) + 1)).of_norm_bounded
  intro n
  obtain ⟨hlo, hhi⟩ := digit_bounds k (w n)
  have hM : (0 : ℝ) ≤ (modulus k : ℝ) := by
    unfold modulus
    push_cast
    positivity
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (weight_nonneg n)]
  exact mul_le_mul_of_nonneg_right (abs_le.mpr (by constructor <;> linarith)) (weight_nonneg n)

private theorem expansion_head (k : ℕ) (w : ℕ → Digit) :
    expansion k w = ((digitValue k (w 0) : ℝ) + expansion k (fun n => w (n + 1))) / 3 := by
  unfold expansion
  rw [(expansion_summable k w).tsum_eq_zero_add]
  have htail (n : ℕ) :
      (digitValue k (w (n + 1)) : ℝ) * weight (n + 1) =
        ((digitValue k (w (n + 1)) : ℝ) * weight n) * (1 / 3) := by
    simp only [weight, pow_succ]
    ring
  simp_rw [htail]
  rw [tsum_mul_right]
  norm_num [weight]
  ring

private theorem mem_tile_iff (k : ℕ) (x : ℝ) :
    x ∈ tile k ↔ ∃ d : Digit, 3 * x - (digitValue k d : ℝ) ∈ tile k := by
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨w 0, fun n => w (n + 1), by linarith only [expansion_head k w]⟩
  · rintro ⟨d, w, hw⟩
    let v : ℕ → Digit := Nat.rec d (fun n _ => w n)
    refine ⟨v, ?_⟩
    have h := expansion_head k v
    change expansion k v = ((digitValue k d : ℝ) + expansion k w) / 3 at h
    linarith only [h, hw]

/-- The forward graph describes the exact first-digit decomposition of the overlaps.
The digit `e` belongs to `x`, and `d` belongs to `x - s`. -/
theorem mem_overlap_iff_forward (k : ℕ) (s : ℤ) (x : ℝ) :
    x ∈ overlap k s ↔ ∃ d e : Digit,
      3 * x - (digitValue k e : ℝ) ∈ overlap k (forwardDisplacement k s d e) := by
  change (x ∈ tile k ∧ x - (s : ℝ) ∈ tile k) ↔ ∃ d e : Digit,
    (3 * x - (digitValue k e : ℝ)) ∈ tile k ∧
      (3 * x - (digitValue k e : ℝ)) - (forwardDisplacement k s d e : ℝ) ∈ tile k
  have heq (d e : Digit) :
      3 * x - (digitValue k e : ℝ) - (forwardDisplacement k s d e : ℝ) =
        3 * (x - (s : ℝ)) - (digitValue k d : ℝ) := by
    unfold forwardDisplacement
    push_cast
    ring
  simp only [heq]
  constructor
  · rintro ⟨hx, hy⟩
    obtain ⟨e, he⟩ := (mem_tile_iff k x).mp hx
    obtain ⟨d, hd⟩ := (mem_tile_iff k (x - (s : ℝ))).mp hy
    exact ⟨d, e, he, hd⟩
  · rintro ⟨d, e, he, hd⟩
    exact ⟨(mem_tile_iff k x).mpr ⟨e, he⟩, (mem_tile_iff k _).mpr ⟨d, hd⟩⟩

/-- Pick a forward edge by placing the next signed displacement in the same interval. -/
private def forwardDigits (k : ℕ) (s : ℤ) : Digit × Digit :=
  if modulus k / 2 < 3 * s then (0, 1)
  else if 3 * s < -(modulus k / 2) then (1, 0)
  else (0, 0)

private def forwardStep (k : ℕ) (s : ℤ) : ℤ :=
  forwardDisplacement k s (forwardDigits k s).1 (forwardDigits k s).2

private theorem forwardStep_bounds (k : ℕ) (s : ℤ)
    (hlo : -(modulus k / 2) ≤ s) (hhi : s ≤ modulus k / 2) :
    -(modulus k / 2) ≤ forwardStep k s ∧ forwardStep k s ≤ modulus k / 2 := by
  have hM : 0 ≤ modulus k := by unfold modulus; omega
  obtain ⟨h₀, h₁, _⟩ := digitValue_alphabet k
  unfold forwardStep forwardDisplacement forwardDigits
  split_ifs <;> simp only [h₀, h₁] <;> omega

private def path (k : ℕ) (s : ℤ) : ℕ → ℤ
  | 0 => s
  | n + 1 => forwardStep k (path k s n)

private theorem path_bounds (k : ℕ) (s : ℤ)
    (hlo : -(modulus k / 2) ≤ s) (hhi : s ≤ modulus k / 2) (n : ℕ) :
    -(modulus k / 2) ≤ path k s n ∧ path k s n ≤ modulus k / 2 := by
  induction n with
  | zero => exact ⟨hlo, hhi⟩
  | succ n ih => exact forwardStep_bounds k _ ih.1 ih.2

private def leftWord (k : ℕ) (s : ℤ) (n : ℕ) : Digit :=
  (forwardDigits k (path k s n)).1

private def rightWord (k : ℕ) (s : ℤ) (n : ℕ) : Digit :=
  (forwardDigits k (path k s n)).2

private theorem path_telescope (k : ℕ) (s : ℤ) (n : ℕ) :
    ∑ j ∈ Finset.range n,
      ((digitValue k (rightWord k s j) : ℝ) - (digitValue k (leftWord k s j) : ℝ)) * weight j =
      (s : ℝ) - (path k s n : ℝ) * (1 / 3 : ℝ) ^ n := by
  induction n with
  | zero => simp [path]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have hreal : (path k s (n + 1) : ℝ) =
        3 * (path k s n : ℝ) + (digitValue k (leftWord k s n) : ℝ) -
          (digitValue k (rightWord k s n) : ℝ) := by
      change ((forwardStep k (path k s n) : ℤ) : ℝ) = _
      unfold forwardStep forwardDisplacement leftWord rightWord
      push_cast
      rfl
    unfold weight
    rw [pow_succ, hreal]
    ring

private theorem path_error_tendsto_zero (k : ℕ) (s : ℤ)
    (hlo : -(modulus k / 2) ≤ s) (hhi : s ≤ modulus k / 2) :
    Tendsto (fun n : ℕ => (path k s n : ℝ) * (1 / 3 : ℝ) ^ n) atTop (𝓝 0) := by
  let R : ℝ := (↑(modulus k / 2) : ℝ)
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1)
  have hupper : Tendsto (fun n : ℕ => R * (1 / 3 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa using hpow.const_mul R
  have hlower : Tendsto (fun n : ℕ => -R * (1 / 3 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa using hpow.const_mul (-R)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlower hupper
  · intro n
    have hs : -R ≤ (path k s n : ℝ) := by
      dsimp [R]
      exact_mod_cast (path_bounds k s hlo hhi n).1
    exact mul_le_mul_of_nonneg_right hs (by positivity)
  · intro n
    have hs : (path k s n : ℝ) ≤ R := by
      dsimp [R]
      exact_mod_cast (path_bounds k s hlo hhi n).2
    exact mul_le_mul_of_nonneg_right hs (by positivity)

private theorem expansions_difference (k : ℕ) (s : ℤ)
    (hlo : -(modulus k / 2) ≤ s) (hhi : s ≤ modulus k / 2) :
    expansion k (rightWord k s) - expansion k (leftWord k s) = (s : ℝ) := by
  unfold expansion
  rw [← (expansion_summable k (rightWord k s)).tsum_sub (expansion_summable k (leftWord k s))]
  simp_rw [← sub_mul]
  have hsum := ((expansion_summable k (rightWord k s)).sub
    (expansion_summable k (leftWord k s))).hasSum.tendsto_sum_nat
  simp_rw [← sub_mul] at hsum
  apply tendsto_nhds_unique hsum
  have h : Tendsto (fun n : ℕ => (s : ℝ) - (path k s n : ℝ) * (1 / 3 : ℝ) ^ n)
      atTop (𝓝 (s : ℝ)) := by
    simpa using tendsto_const_nhds.sub (path_error_tendsto_zero k s hlo hhi)
  exact h.congr fun n => (path_telescope k s n).symm

/-- Every signed displacement in the chain represents an actual overlap of the digit tile. -/
theorem overlap_nonempty_of_bounded (k : ℕ) (s : ℤ)
    (hlo : -(modulus k / 2) ≤ s) (hhi : s ≤ modulus k / 2) : (overlap k s).Nonempty := by
  use expansion k (rightWord k s)
  change expansion k (rightWord k s) ∈ tile k ∧
    expansion k (rightWord k s) - (s : ℝ) ∈ tile k
  refine ⟨⟨_, rfl⟩, ⟨leftWord k s, ?_⟩⟩
  linarith only [expansions_difference k s hlo hhi]

theorem tile_bounds (k : ℕ) {x : ℝ} (hx : x ∈ tile k) :
    -(1 / 2 : ℝ) ≤ x ∧ x ≤ (modulus k : ℝ) / 2 := by
  rcases hx with ⟨w, rfl⟩
  unfold expansion
  constructor
  · calc
      -(1 / 2 : ℝ) = ∑' n, (-1 : ℝ) * weight n := by rw [tsum_mul_left, weight_tsum]; ring
      _ ≤ _ := (weight_summable.mul_left _).tsum_le_tsum (fun n =>
        mul_le_mul_of_nonneg_right (digit_bounds k (w n)).1 (weight_nonneg n))
        (expansion_summable k w)
  · calc
      _ ≤ ∑' n, (modulus k : ℝ) * weight n := (expansion_summable k w).tsum_le_tsum
        (fun n => mul_le_mul_of_nonneg_right (digit_bounds k (w n)).2 (weight_nonneg n))
        (weight_summable.mul_left _)
      _ = _ := by rw [tsum_mul_left, weight_tsum]; ring

theorem overlap_displacement_bound (k : ℕ) {s : ℤ} (hs : (overlap k s).Nonempty) :
    s.natAbs ≤ ((modulus k + 1) / 2).toNat := by
  rcases hs with ⟨x, hx, hy⟩
  have hleft := tile_bounds k hx
  have hright := tile_bounds k hy
  have hreal₁ : 2 * (s : ℝ) ≤ (modulus k : ℝ) + 1 := by linarith
  have hreal₂ : -(modulus k : ℝ) - 1 ≤ 2 * (s : ℝ) := by linarith
  have h₁ : 2 * s ≤ modulus k + 1 := by exact_mod_cast hreal₁
  have h₂ : -modulus k - 1 ≤ 2 * s := by exact_mod_cast hreal₂
  omega

private theorem expansion_const (k : ℕ) (d : Digit) :
    expansion k (fun _ => d) = (digitValue k d : ℝ) / 2 := by
  rw [expansion, tsum_mul_left, weight_tsum]
  ring

private theorem endpoints_mem_tile (k : ℕ) :
    -(1 / 2 : ℝ) ∈ tile k ∧ (modulus k : ℝ) / 2 ∈ tile k := by
  constructor
  · exact ⟨fun _ => 2, by rw [expansion_const, (digitValue_alphabet k).2.2]; norm_num⟩
  · exact ⟨fun _ => 1, by rw [expansion_const, (digitValue_alphabet k).2.1]⟩

/-- For odd modulus the two possible displacements beyond the chain give singleton overlaps. -/
theorem odd_extreme_overlaps (k : ℕ) (s : ℤ) (hs : 2 * s = modulus k + 1) :
    overlap k s = {(modulus k : ℝ) / 2} ∧ overlap k (-s) = {-(1 / 2 : ℝ)} := by
  have hreal : (s : ℝ) * 2 = (modulus k : ℝ) + 1 := by
    exact_mod_cast (mul_comm s 2).trans hs
  obtain ⟨hmin, hmax⟩ := endpoints_mem_tile k
  constructor
  · ext x
    change (x ∈ tile k ∧ x - (s : ℝ) ∈ tile k) ↔ x = (modulus k : ℝ) / 2
    constructor
    · rintro ⟨hx, hy⟩
      have hleft := tile_bounds k hx
      have hright := tile_bounds k hy
      linarith
    · rintro rfl
      have heq : (modulus k : ℝ) / 2 - (s : ℝ) = -(1 / 2 : ℝ) := by linarith
      exact ⟨hmax, heq.symm ▸ hmin⟩
  · ext x
    change (x ∈ tile k ∧ x - ((-s : ℤ) : ℝ) ∈ tile k) ↔ x = -(1 / 2 : ℝ)
    push_cast
    constructor
    · rintro ⟨hx, hy⟩
      have hleft := tile_bounds k hx
      have hright := tile_bounds k hy
      linarith
    · rintro rfl
      have heq : -(1 / 2 : ℝ) - -(s : ℝ) = (modulus k : ℝ) / 2 := by linarith
      exact ⟨hmin, heq.symm ▸ hmax⟩

/-- The complete displacement range, including the two singleton overlaps when the
modulus is odd. -/
theorem overlap_nonempty_iff (k : ℕ) (s : ℤ) :
    (overlap k s).Nonempty ↔ s.natAbs ≤ ((modulus k + 1) / 2).toNat := by
  refine ⟨overlap_displacement_bound k, fun h => ?_⟩
  by_cases hb : -(modulus k / 2) ≤ s ∧ s ≤ modulus k / 2
  · exact overlap_nonempty_of_bounded k s hb.1 hb.2
  · have hm : 0 ≤ modulus k := by unfold modulus; omega
    have hs : 2 * s = modulus k + 1 ∨ 2 * (-s) = modulus k + 1 := by omega
    rcases hs with hp | hn
    · rw [(odd_extreme_overlaps k s hp).1]
      exact Set.singleton_nonempty _
    · have he := (odd_extreme_overlaps k (-s) hn).2
      rw [neg_neg] at he
      rw [he]
      exact Set.singleton_nonempty _

/-- An extra positive endpoint has exactly one forward edge among actual overlaps,
using the two extreme digits and returning to that endpoint. -/
theorem positive_extreme_forward (k : ℕ) (s : ℤ) (hs : 2 * s = modulus k + 1)
    (d e : Digit) :
    (overlap k (forwardDisplacement k s d e)).Nonempty ↔ d = 2 ∧ e = 1 := by
  rw [overlap_nonempty_iff]
  obtain ⟨h₀, h₁, h₂⟩ := digitValue_alphabet k
  have hM : 1 ≤ modulus k := by unfold modulus; omega
  fin_cases d <;> fin_cases e <;>
    simp [forwardDisplacement, h₀, h₁, h₂] <;> omega

/-- The negative endpoint has the analogous unique forward edge, with digits swapped. -/
theorem negative_extreme_forward (k : ℕ) (s : ℤ) (hs : 2 * s = modulus k + 1)
    (d e : Digit) :
    (overlap k (forwardDisplacement k (-s) d e)).Nonempty ↔ d = 1 ∧ e = 2 := by
  have hneg : forwardDisplacement k (-s) d e = -(forwardDisplacement k s e d) := by
    unfold forwardDisplacement
    omega
  rw [overlap_nonempty_iff, hneg, Int.natAbs_neg, ← overlap_nonempty_iff,
    positive_extreme_forward k s hs, and_comm]

end

end FrankContact

end

section

set_option autoImplicit false
open Set Filter
open scoped BigOperators Pointwise Topology

namespace FrankContact

open FrankAbsorption

noncomputable section

private theorem digit_term_bound (k : ℕ) (d : Digit) (n : ℕ) :
    ‖(digitValue k d : ℝ) * (1 / 3 : ℝ) ^ (n + 1)‖ ≤
      ((modulus k : ℝ) + 1) * (1 / 3 : ℝ) ^ (n + 1) := by
  have hM : (0 : ℝ) ≤ (modulus k : ℝ) := by
    unfold modulus
    push_cast
    positivity
  have hMint : (0 : ℤ) ≤ modulus k := by exact_mod_cast hM
  obtain ⟨h₀, h₁, h₂⟩ := digitValue_alphabet k
  have hpow : 0 ≤ (1 / 3 : ℝ) ^ (n + 1) := by positivity
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hpow]
  apply mul_le_mul_of_nonneg_right _ hpow
  fin_cases d <;> simp [h₀, h₁, h₂, abs_of_nonneg hM] <;> linarith

private theorem digit_bound_summable (k : ℕ) :
    Summable (fun n : ℕ => ((modulus k : ℝ) + 1) * (1 / 3 : ℝ) ^ (n + 1)) := by
  simp only [pow_succ', ← mul_assoc]
  exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _

theorem continuous_expansion (k : ℕ) : Continuous (expansion k) := by
  change Continuous (fun w : ℕ → Digit =>
    ∑' n : ℕ, (digitValue k (w n) : ℝ) * (1 / 3 : ℝ) ^ (n + 1))
  refine continuous_tsum (fun n => ?_) (digit_bound_summable k)
    (fun n w => digit_term_bound k (w n) n)
  exact (continuous_of_discreteTopology (f := fun d : Digit => (digitValue k d : ℝ))).comp
    (continuous_apply n) |>.mul continuous_const

theorem tile_isCompact (k : ℕ) : IsCompact (tile k) :=
  isCompact_range (continuous_expansion k)

private theorem tile_isClosed (k : ℕ) : IsClosed (tile k) :=
  (tile_isCompact k).isClosed

private theorem expansion_cons_digit (k : ℕ) (w : ℕ → Digit) :
    expansion k w = ((digitValue k (w 0) : ℝ) + expansion k (fun j => w (j + 1))) / 3 := by
  let f := fun n : ℕ => (digitValue k (w n) : ℝ) * (1 / 3 : ℝ) ^ (n + 1)
  have hf : Summable f := (digit_bound_summable k).of_norm_bounded
    (fun n => digit_term_bound k (w n) n)
  change (∑' n, f n) = _
  rw [hf.tsum_eq_zero_add]
  have htail (n : ℕ) : f (n + 1) =
      ((digitValue k (w (n + 1)) : ℝ) * (1 / 3 : ℝ) ^ (n + 1)) * (1 / 3) := by
    simp only [f, pow_succ (1 / 3 : ℝ) (n + 1)]
    ring
  simp_rw [htail]
  rw [tsum_mul_right]
  change f 0 + expansion k (fun n => w (n + 1)) * (1 / 3) = _
  norm_num [f]
  ring

private theorem digit_image_subset_tile (k : ℕ) (d : Digit) :
    (fun y : ℝ => ((digitValue k d : ℝ) + y) / 3) '' tile k ⊆ tile k := by
  rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
  let v : ℕ → Digit := fun n => Nat.casesOn n d w
  exact ⟨v, expansion_cons_digit k v⟩

/-- A word in least-significant-first order supplies an affine copy of the tile. -/
def wordHomeomorph (k : ℕ) {n : ℕ} (w : Word n) : ℝ ≃ₜ ℝ where
  toFun y := ((wordValue k w : ℝ) + y) / (3 : ℝ) ^ n
  invFun x := x * (3 : ℝ) ^ n - (wordValue k w : ℝ)
  left_inv y := by
    have hn : (3 : ℝ) ^ n ≠ 0 := by positivity
    field_simp [hn]
    ring
  right_inv x := by
    have hn : (3 : ℝ) ^ n ≠ 0 := by positivity
    field_simp [hn]
    ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

@[simp] theorem wordHomeomorph_apply (k : ℕ) {n : ℕ} (w : Word n) (y : ℝ) :
    wordHomeomorph k w y = ((wordValue k w : ℝ) + y) / (3 : ℝ) ^ n := rfl

private theorem wordValue_last (k : ℕ) {n : ℕ} (w : Word (n + 1)) :
    wordValue k w = wordValue k (Fin.init w) + (3 : ℤ) ^ n * digitValue k (w (Fin.last n)) := by
  simp only [wordValue, ternaryValue]
  rw [Fin.sum_univ_castSucc]
  rfl

private theorem wordHomeomorph_last (k : ℕ) {n : ℕ} (w : Word (n + 1)) (y : ℝ) :
    wordHomeomorph k w y =
      ((digitValue k (w (Fin.last n)) : ℝ) + wordHomeomorph k (Fin.init w) y) / 3 := by
  simp only [wordHomeomorph_apply, wordValue_last, Int.cast_add, Int.cast_mul, Int.cast_pow,
    Int.cast_ofNat, pow_succ]
  have hn : (3 : ℝ) ^ n ≠ 0 := by positivity
  field_simp [hn]
  ring

theorem word_image_subset_tile (k : ℕ) {n : ℕ} (w : Word n) :
    wordHomeomorph k w '' tile k ⊆ tile k := by
  induction n with
  | zero =>
    rintro _ ⟨y, hy, rfl⟩
    simpa [wordValue, ternaryValue] using hy
  | succ n ih =>
    rintro _ ⟨y, hy, rfl⟩
    rw [wordHomeomorph_last]
    exact digit_image_subset_tile k _ ⟨_, ih (Fin.init w) ⟨y, hy, rfl⟩, rfl⟩

/-- Every residue modulo `3^n` has exactly one finite word. -/
private theorem wordValue_zmod_bijective (k n : ℕ) :
    Function.Bijective (fun w : Word n => (wordValue k w : ZMod (3 ^ n))) := by
  let : NeZero (3 ^ n : ℕ) := ⟨by positivity⟩
  apply (Fintype.bijective_iff_injective_and_card _).2
  constructor
  · intro a b h
    apply wordValue_mod_injective k n
    have hmod := (ZMod.intCast_eq_intCast_iff (wordValue k a) (wordValue k b) (3 ^ n)).1 h
    simpa only [Int.ModEq, Nat.cast_pow, Nat.cast_ofNat] using hmod
  · rw [ZMod.card, Fintype.card_fun]
    simp

/-- The translate by the integer `s`, with the same sign convention as `overlap`. -/
def integerTranslate (k : ℕ) (s : ℤ) : Set ℝ :=
  Homeomorph.subRight (s : ℝ) ⁻¹' tile k

private theorem integerTranslate_isClosed (k : ℕ) (s : ℤ) : IsClosed (integerTranslate k s) :=
  (tile_isClosed k).preimage (Homeomorph.subRight (s : ℝ)).continuous

/-- Each real point has a neighborhood meeting only a bounded interval of integer translates. -/
private theorem integerTranslate_locallyFinite (k : ℕ) : LocallyFinite (integerTranslate k) := by
  intro x
  refine ⟨Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith), ?_⟩
  refine (Set.finite_Icc ⌊x - 1 - (modulus k : ℝ) / 2⌋ ⌈x + 2⌉).subset ?_
  rintro s ⟨y, hy, hxy⟩
  change y - (s : ℝ) ∈ tile k at hy
  obtain ⟨hlo, hhi⟩ := tile_bounds k hy
  have hleft : x - 1 < y := hxy.1
  have hright : y < x + 1 := hxy.2
  constructor
  · have hfloor := Int.floor_le (x - 1 - (modulus k : ℝ) / 2)
    exact_mod_cast (show (⌊x - 1 - (modulus k : ℝ) / 2⌋ : ℝ) ≤ (s : ℝ) by linarith)
  · have hceil := Int.le_ceil (x + 2)
    exact_mod_cast (show (s : ℝ) ≤ (⌈x + 2⌉ : ℝ) by linarith)

private theorem zero_mem_tile (k : ℕ) : (0 : ℝ) ∈ tile k := by
  refine ⟨fun _ => 0, ?_⟩
  simp [expansion, (digitValue_alphabet k).1]

private theorem integer_grid_mem_translate (k n : ℕ) (z : ℤ) :
    (z : ℝ) / (3 : ℝ) ^ n ∈ ⋃ s : ℤ, integerTranslate k s := by
  obtain ⟨w, hw⟩ := (wordValue_zmod_bijective k n).2 (z : ZMod (3 ^ n))
  have hm := (ZMod.intCast_eq_intCast_iff (wordValue k w) z (3 ^ n)).1 hw
  obtain ⟨s, hs⟩ := Int.modEq_iff_dvd.mp hm
  have hs' : (z : ℝ) - (wordValue k w : ℝ) = (3 : ℝ) ^ n * (s : ℝ) := by
    exact_mod_cast hs
  have hq : (3 : ℝ) ^ n ≠ 0 := by positivity
  have heq : (z : ℝ) / (3 : ℝ) ^ n - (s : ℝ) = wordHomeomorph k w 0 := by
    rw [wordHomeomorph_apply, add_zero]
    apply (eq_div_iff hq).2
    rw [sub_mul, div_mul_cancel₀ _ hq, mul_comm (s : ℝ)]
    linarith only [hs']
  apply mem_iUnion.mpr
  refine ⟨s, ?_⟩
  change (z : ℝ) / (3 : ℝ) ^ n - (s : ℝ) ∈ tile k
  rw [heq]
  exact word_image_subset_tile k w ⟨0, zero_mem_tile k, rfl⟩

private theorem floor_grid_tendsto (x : ℝ) :
    Tendsto (fun n : ℕ => (⌊(3 : ℝ) ^ n * x⌋ : ℝ) / (3 : ℝ) ^ n) atTop (𝓝 x) := by
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1)
  have hl : Tendsto (fun n : ℕ => x - (1 / 3 : ℝ) ^ n) atTop (𝓝 x) := by
    simpa using tendsto_const_nhds.sub hp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
  · intro n
    have hq : 0 < (3 : ℝ) ^ n := by positivity
    apply (le_div_iff₀ hq).2
    change (x - (1 / 3 : ℝ) ^ n) * (3 : ℝ) ^ n ≤ (⌊(3 : ℝ) ^ n * x⌋ : ℝ)
    rw [div_pow, one_pow, sub_mul, div_mul_cancel₀ _ hq.ne']
    linarith only [Int.lt_floor_add_one ((3 : ℝ) ^ n * x)]
  · intro n
    have hq : 0 < (3 : ℝ) ^ n := by positivity
    apply (div_le_iff₀ hq).2
    rw [mul_comm x]
    exact Int.floor_le _

/-- The integer translates of the digit-series tile cover the real line. -/
theorem integerTranslate_iUnion_eq_univ (k : ℕ) :
    (⋃ s : ℤ, integerTranslate k s) = univ := by
  apply eq_univ_of_forall
  intro x
  have hclosed := (integerTranslate_locallyFinite k).isClosed_iUnion (integerTranslate_isClosed k)
  exact hclosed.mem_of_tendsto (floor_grid_tendsto x) (Eventually.of_forall fun n =>
      integer_grid_mem_translate k n ⌊(3 : ℝ) ^ n * x⌋)

private theorem tile_interior_nonempty (k : ℕ) : (interior (tile k)).Nonempty := by
  obtain ⟨s, y, hy⟩ := nonempty_interior_of_iUnion_of_closed
    (integerTranslate_isClosed k) (integerTranslate_iUnion_eq_univ k)
  change y ∈ interior ((Homeomorph.subRight (s : ℝ)) ⁻¹' tile k) at hy
  rw [← Homeomorph.preimage_interior] at hy
  exact ⟨y - (s : ℝ), hy⟩

/-- The first `n` stream digits in the least-significant-first convention of `wordValue`. -/
private def streamPrefix : (n : ℕ) → (ℕ → Digit) → Word n
  | 0, _ => Fin.elim0
  | n + 1, w => Fin.snoc (streamPrefix n (fun j => w (j + 1))) (w 0)

private theorem expansion_prefix (k : ℕ) (n : ℕ) (w : ℕ → Digit) :
    expansion k w =
      wordHomeomorph k (streamPrefix n w) (expansion k (fun j => w (j + n))) := by
  induction n generalizing w with
  | zero => simp [wordValue, ternaryValue]
  | succ n ih =>
    rw [wordHomeomorph_last]
    simp only [streamPrefix, Fin.snoc_last, Fin.init_snoc]
    rw [expansion_cons_digit k w, ih (fun j => w (j + 1))]
    simp only [Nat.add_assoc]

private theorem interior_approximates_expansion (k : ℕ) (w : ℕ → Digit)
    {p : ℝ} (hp : p ∈ interior (tile k)) :
    expansion k w ∈ closure (interior (tile k)) := by
  let a : ℕ → ℝ := fun n => wordHomeomorph k (streamPrefix n w) p
  let C : ℝ := (modulus k : ℝ) / 2 + 1
  have hp_bounds := tile_bounds k (interior_subset hp)
  have hdiff (n : ℕ) : a n - expansion k w =
      (p - expansion k (fun j => w (j + n))) * (1 / 3 : ℝ) ^ n := by
    rw [expansion_prefix k n w]
    dsimp only [a]
    rw [wordHomeomorph_apply, wordHomeomorph_apply, ← sub_div, div_pow, one_pow]
    ring
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1)
  have hlow : Tendsto (fun n : ℕ => expansion k w - C * (1 / 3 : ℝ) ^ n)
      atTop (𝓝 (expansion k w)) := by
    simpa using tendsto_const_nhds.sub (hpow.const_mul C)
  have hupp : Tendsto (fun n : ℕ => expansion k w + C * (1 / 3 : ℝ) ^ n)
      atTop (𝓝 (expansion k w)) := by
    simpa using tendsto_const_nhds.add (hpow.const_mul C)
  have ht : Tendsto a atTop (𝓝 (expansion k w)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hupp
    · intro n
      have hb := tile_bounds k (x := expansion k (fun j => w (j + n))) ⟨_, rfl⟩
      have hd : -C ≤ p - expansion k (fun j => w (j + n)) := by dsimp [C]; linarith
      have h := mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ (1 / 3 : ℝ) ^ n)
      rw [← hdiff n] at h
      dsimp only
      linarith
    · intro n
      have hb := tile_bounds k (x := expansion k (fun j => w (j + n))) ⟨_, rfl⟩
      have hd : p - expansion k (fun j => w (j + n)) ≤ C := by dsimp [C]; linarith
      have h := mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ (1 / 3 : ℝ) ^ n)
      rw [← hdiff n] at h
      dsimp only
      linarith
  refine isClosed_closure.mem_of_tendsto ht (Eventually.of_forall fun n => subset_closure ?_)
  apply interior_mono (word_image_subset_tile k (streamPrefix n w))
  rw [← Homeomorph.image_interior]
  exact ⟨p, hp, rfl⟩

/-- Every point of the tile is a limit of interior points. -/
theorem closure_interior_tile (k : ℕ) : closure (interior (tile k)) = tile k := by
  refine Subset.antisymm (closure_minimal interior_subset (tile_isClosed k)) ?_
  obtain ⟨p, hp⟩ := tile_interior_nonempty k
  rintro _ ⟨w, rfl⟩
  exact interior_approximates_expansion k w hp

private theorem closure_interior_integerTranslate (k : ℕ) (s : ℤ) :
    closure (interior (integerTranslate k s)) = integerTranslate k s := by
  unfold integerTranslate
  rw [← Homeomorph.preimage_interior, ← Homeomorph.preimage_closure, closure_interior_tile]

@[simp] private theorem integerTranslate_zero (k : ℕ) : integerTranslate k 0 = tile k := by
  ext x
  change (x - ((0 : ℤ) : ℝ) ∈ tile k) ↔ x ∈ tile k
  simp

/-- The finite set of nonzero integers whose translates meet the tile. -/
def nonzeroOverlapIndices (k : ℕ) : Finset ℤ :=
  (Finset.Icc (-((modulus k + 1) / 2)) ((modulus k + 1) / 2)).erase 0

theorem mem_nonzeroOverlapIndices (k : ℕ) (s : ℤ) :
    s ∈ nonzeroOverlapIndices k ↔ s ≠ 0 ∧ (overlap k s).Nonempty := by
  rw [nonzeroOverlapIndices, Finset.mem_erase, Finset.mem_Icc, overlap_nonempty_iff]
  have hM : (0 : ℤ) ≤ modulus k := by unfold modulus; omega
  omega

/-- Every boundary point belongs to an overlap with a nonzero integer translate. -/
theorem frontier_tile_subset_overlaps (k : ℕ) :
    frontier (tile k) ⊆ ⋃ s ∈ nonzeroOverlapIndices k, overlap k s := by
  let U := ⋃ s : {s : ℤ // s ≠ 0}, integerTranslate k s
  have hU : IsClosed U :=
    ((integerTranslate_locallyFinite k).comp_injective Subtype.val_injective).isClosed_iUnion
      (fun s => integerTranslate_isClosed k s)
  intro x hx
  change x ∈ closure (tile k) \ interior (tile k) at hx
  rw [(tile_isClosed k).closure_eq] at hx
  have hxU : x ∈ U := by
    by_contra h
    apply hx.2
    refine interior_maximal ?_ hU.isOpen_compl h
    intro y hy
    have hyCover : y ∈ ⋃ s : ℤ, integerTranslate k s := by
      rw [integerTranslate_iUnion_eq_univ]
      exact mem_univ _
    obtain ⟨s, hs⟩ := mem_iUnion.mp hyCover
    by_cases hs0 : s = 0
    · simpa [hs0] using hs
    · exact (hy (mem_iUnion.mpr ⟨⟨s, hs0⟩, hs⟩)).elim
  obtain ⟨s, hs⟩ := mem_iUnion.mp hxU
  have hov : x ∈ overlap k s := ⟨hx.1, hs⟩
  exact mem_iUnion₂.mpr ⟨s, (mem_nonzeroOverlapIndices k s).mpr ⟨s.property, ⟨x, hov⟩⟩, hov⟩

/-- The geometric hypothesis furnished by bounds on covers of the nonzero overlaps. -/
def NonzeroIntegerOverlapsHaveEmptyInterior (k : ℕ) : Prop :=
  ∀ s : ℤ, s ≠ 0 → interior (overlap k s) = ∅

private theorem overlap_subset_frontier (k : ℕ) (s : ℤ)
    (h : interior (overlap k s) = ∅) : overlap k s ⊆ frontier (tile k) := by
  rintro x ⟨hx, hs⟩
  change x ∈ integerTranslate k s at hs
  refine ⟨subset_closure hx, fun hi => ?_⟩
  rw [← closure_interior_integerTranslate] at hs
  obtain ⟨y, hy, hys⟩ := mem_closure_iff.mp hs (interior (tile k)) isOpen_interior hi
  have hyOverlap : y ∈ interior (overlap k s) := by
    change y ∈ interior (tile k ∩ integerTranslate k s)
    rw [interior_inter]
    exact ⟨hy, hys⟩
  rw [h] at hyOverlap
  exact hyOverlap

/-- The topological boundary is exactly the finite union of nonzero integer overlaps,
provided each of those overlaps has empty interior. -/
theorem frontier_tile_eq_finite_union_overlaps (k : ℕ)
    (h : NonzeroIntegerOverlapsHaveEmptyInterior k) :
    frontier (tile k) = ⋃ s ∈ nonzeroOverlapIndices k, overlap k s := by
  refine Subset.antisymm (frontier_tile_subset_overlaps k) ?_
  intro x hx
  obtain ⟨s, hs, hx⟩ := mem_iUnion₂.mp hx
  exact overlap_subset_frontier k s (h s ((mem_nonzeroOverlapIndices k s).mp hs).1) hx

end

end FrankContact

end
