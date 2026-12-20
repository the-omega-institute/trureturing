/- GID: D5/S3/Combinatorics/HexagonalCirclePacking/LatticeDisks
   generality: I
   mirror-B: D5/B/S3/Combinatorics/HexagonalCirclePacking/LatticeDisks
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Radius-two disk intersections in the hexagonal packing are the six midpoint tangencies.
-/

import D5.S3.Combinatorics.HexagonalCirclePacking.ArcWalk
import Mathlib.Analysis.Real.Sqrt

/-! Radius-two disk intersections in the hexagonal packing are the six midpoint tangencies. -/

set_option autoImplicit false
set_option warningAsError true

namespace D5.S3.Combinatorics.HexagonalCirclePacking

open D5.S3.Combinatorics.VincularStack.SchroderPathEnumeration
open DyckStep

abbrev Plane := ℝ × ℝ

noncomputable def locate (p : PackingPoint) : Plane :=
  (p.1, Real.sqrt 3 * p.2)

def distSq (p q : Plane) : ℝ := (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

theorem sqrtThree_sq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
theorem sqrtThree_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)

theorem lattice_distance_formula (m k m' k' : Int) :
    distSq (locate (2 + 4 * m + 2 * k, 2 * k)) (locate (2 + 4 * m'+2 * k', 2 * k')) =
      16 * (((m - m' : Int) : ℝ) ^ 2 + ((m - m' : Int) : ℝ) * (k - k' : Int) +
        ((k - k' : Int) : ℝ) ^ 2) := by
  simp only [locate, distSq, Int.cast_add, Int.cast_mul,
    Int.cast_sub, Int.cast_ofNat]
  linear_combination 4 * ((k : ℝ) - (k' : ℝ)) ^ 2 * sqrtThree_sq

private def form (m k : Int) : Int := m * m + m * k + k * k

private theorem form_small (m k : Int) (h : form m k ≤ 1) :
    (m = 0 ∧ k = 0) ∨ (m = -1 ∧ k = 0) ∨ (m = 1 ∧ k = 0) ∨
    (m = -1 ∧ k = 1) ∨ (m = 0 ∧ k = 1) ∨ (m = 0 ∧ k = -1) ∨
    (m = 1 ∧ k = -1) := by
  unfold form at h
  have kb : ∀ a b : Int, a * a + a * b + b * b ≤ 1 → -1 ≤ b ∧ b ≤ 1 := by
    intro a b hb
    have hs : 3 * b * b ≤ 4 := by nlinarith [sq_nonneg (2 * a + b)]
    constructor
    · by_contra! hn
      have hn' : 0 ≤ -b - 2 := by omega
      nlinarith [sq_nonneg (b + 2)]
    · by_contra! hn
      have hn' : 0 ≤ b - 2 := by omega
      nlinarith [sq_nonneg (b - 2)]
  obtain ⟨_, _⟩ := kb m k h
  obtain ⟨_, _⟩ := kb k m (by linarith only [h, mul_comm m k])
  interval_cases m <;> interval_cases k <;> (first | decide | norm_num at h)

/-- The six ordered displacements between tangent lattice centers. -/
def Neighbors (c d : PackingPoint) : Prop :=
  (d.1 - c.1 = -4 ∧ d.2 - c.2 = 0) ∨ (d.1 - c.1 = 4 ∧ d.2 - c.2 = 0) ∨
  (d.1 - c.1 = -2 ∧ d.2 - c.2 = 2) ∨ (d.1 - c.1 = 2 ∧ d.2 - c.2 = 2) ∨
  (d.1 - c.1 = -2 ∧ d.2 - c.2 = -2) ∨ (d.1 - c.1 = 2 ∧ d.2 - c.2 = -2)

theorem lattice_separation {c d : PackingPoint} (hc : PaperCenter c) (hd : PaperCenter d)
    (hne : c ≠ d) : 16 ≤ distSq (locate c) (locate d) := by
  obtain ⟨m, k, rfl⟩ := (paperCenter_iff c).1 hc
  obtain ⟨m', k', rfl⟩ := (paperCenter_iff d).1 hd
  have h : 1 ≤ form (m - m') (k - k') := by
    by_contra! hn
    have hs := form_small _ _ (by omega : form (m - m') (k - k') ≤ 1)
    rcases hs with h0 | h0 | h0 | h0 | h0 | h0 | h0
    · obtain ⟨hm, hk⟩ := h0
      have em : m = m' := by omega
      have ek : k = k' := by omega
      exact hne (by rw [em, ek])
    all_goals
      obtain ⟨hm, hk⟩ := h0
      unfold form at hn
      rw [hm, hk] at hn
      norm_num at hn
  rw [lattice_distance_formula]
  have hh : (1 : ℝ) ≤ (form (m - m') (k - k') : ℝ) := by exact_mod_cast h
  push_cast [form] at hh ⊢
  nlinarith

theorem lattice_tangent_iff {c d : PackingPoint} (hc : PaperCenter c) (hd : PaperCenter d) :
    distSq (locate c) (locate d) = 16 ↔ Neighbors c d := by
  constructor
  · obtain ⟨m, k, rfl⟩ := (paperCenter_iff c).1 hc
    obtain ⟨m', k', rfl⟩ := (paperCenter_iff d).1 hd
    rw [lattice_distance_formula]
    intro h
    have hi : form (m - m') (k - k') = 1 := by
      have hh : (form (m - m') (k - k') : ℝ) = 1 := by
        push_cast [form] at h ⊢
        nlinarith
      exact_mod_cast hh
    have hs := form_small _ _ hi.le
    rcases hs with h0 | h0 | h0 | h0 | h0 | h0 | h0
    · obtain ⟨hm, hk⟩ := h0
      unfold form at hi
      rw [hm, hk] at hi
      norm_num at hi
    all_goals
      simp only [Neighbors]
      omega
  · intro h
    have hx : (d.1 : ℝ) - c.1 = ((d.1 - c.1 : Int) : ℝ) := by push_cast; rfl
    have hy : Real.sqrt 3 * (d.2 : ℝ) - Real.sqrt 3 * (c.2 : ℝ) =
        Real.sqrt 3 * ((d.2 - c.2 : Int) : ℝ) := by push_cast; ring
    have hreverse : distSq (locate c) (locate d) = distSq (locate d) (locate c) := by
      unfold distSq
      ring
    rw [hreverse]
    change ((d.1 : ℝ) - c.1) ^ 2 + (Real.sqrt 3 * (d.2 : ℝ) - Real.sqrt 3 * (c.2 : ℝ)) ^ 2 = _
    rw [hx, hy]
    rcases h with ⟨hx', hy'⟩ | ⟨hx', hy'⟩ | ⟨hx', hy'⟩ | ⟨hx', hy'⟩ | ⟨hx', hy'⟩ | ⟨hx', hy'⟩ <;>
      rw [hx', hy'] <;> push_cast <;> nlinarith [sqrtThree_sq]

noncomputable def midpoint (p q : Plane) : Plane := ((p.1 + q.1)/2, (p.2 + q.2)/2)

/-- A distinct lattice disk cannot cut into another disk. Any intersection
    of the two closed disks is their common tangency, at the midpoint. -/
theorem lattice_disks_intersection {c d : PackingPoint} {p : Plane}
    (hc : PaperCenter c) (hd : PaperCenter d) (hne : c ≠ d)
    (hp : distSq p (locate c) ≤ 4) (hq : distSq p (locate d) ≤ 4) :
    Neighbors c d ∧ p = midpoint (locate c) (locate d) ∧
      distSq p (locate c) = 4 ∧ distSq p (locate d) = 4 := by
  have hs := lattice_separation hc hd hne
  have hpar :
      4 * distSq p (midpoint (locate c) (locate d)) +
        distSq (locate c) (locate d) = 2 * distSq p (locate c) + 2 * distSq p (locate d) := by
    simp only [distSq, midpoint]
    ring
  have hnon : 0 ≤ distSq p (midpoint (locate c) (locate d)) := by
    unfold distSq
    positivity
  have hzero : distSq p (midpoint (locate c) (locate d)) = 0 := by linarith
  refine ⟨(lattice_tangent_iff hc hd).1 (by linarith), ?_, by linarith, by linarith⟩
  unfold distSq at hzero
  apply Prod.ext
  · nlinarith [sq_nonneg (p.2 - (midpoint (locate c) (locate d)).2)]
  · nlinarith [sq_nonneg (p.1 - (midpoint (locate c) (locate d)).1)]

/-- The closed disks of distinct lattice centers meet exactly at the
    midpoint of a neighboring pair. -/
theorem lattice_disks_intersection_iff {c d : PackingPoint} {p : Plane}
    (hc : PaperCenter c) (hd : PaperCenter d) (hne : c ≠ d) :
    (distSq p (locate c) ≤ 4 ∧ distSq p (locate d) ≤ 4) ↔
      Neighbors c d ∧ p = midpoint (locate c) (locate d) := by
  constructor
  · rintro ⟨hp, hq⟩
    obtain ⟨hn, hm, _, _⟩ := lattice_disks_intersection hc hd hne hp hq
    exact ⟨hn, hm⟩
  · rintro ⟨hn, rfl⟩
    have he := (lattice_tangent_iff hc hd).2 hn
    constructor <;> apply le_of_eq <;> simp only [distSq, midpoint] at he ⊢ <;>
      linear_combination he / 4

end D5.S3.Combinatorics.HexagonalCirclePacking
