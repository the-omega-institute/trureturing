/- GID: D5/S3/Combinatorics/Graph/Distances/TransmissionArithmetic
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Distances/TransmissionArithmetic
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Quadratic prefix sums and support bounds for tree transmission. -/

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-! # Quadratic prefix sums and support bounds for tree transmission. -/

open scoped BigOperators
open Finset

namespace D5.S3.Combinatorics.Graph.Distances.Transmission

def q (ep i : ℚ) : ℚ := i * (i + ep - 1)

def prefixSquare (ep i : ℚ) : ℚ := i * (i + 1) * (2 * i + 3 * ep - 2) / 6

theorem sum_q (ep : ℚ) (i : ℕ) :
    (∑ j ∈ range i, q ep ((j : ℚ) + 1)) = prefixSquare ep i := by
  induction i with
  | zero => simp [prefixSquare]
  | succ i ih =>
      rw [sum_range_succ, ih, Nat.cast_succ]
      unfold prefixSquare q
      ring

private theorem cutoffCost (ep kap r M x y : ℚ) :
    prefixSquare ep (r + x) - prefixSquare ep r - x * (r * (r + kap)) +
      (prefixSquare ep (M + y) - prefixSquare ep M - y * (M * (M + ep - kap))) -
      prefixSquare ep (x + y) =
      x * (x + ep - kap) * (r - y) + y * (y + kap) * (M - x) := by
  unfold prefixSquare
  ring

private theorem prefix_tangent (ep : ℚ) (d v : ℕ) (hep : 0 ≤ ep) :
    prefixSquare ep d - prefixSquare ep v - ((d : ℚ) - v) * q ep d ≤ 0 := by
  have hid :
      6 * (prefixSquare ep d - prefixSquare ep v - ((d : ℚ) - v) * q ep d) =
        -(((d : ℚ) - v) * ((d : ℚ) - v - 1) *
          (4 * (d : ℚ) + 2 * v + 3 * ep - 2)) := by
    unfold prefixSquare q
    ring
  by_cases hdv : d = v
  · subst v
    simp
  by_cases h01 : d = 0 ∧ v = 1
  · obtain ⟨rfl, rfl⟩ := h01
    simp [prefixSquare, q]
    linarith
  have hc : (0 : ℚ) ≤ 4 * d + 2 * v + 3 * ep - 2 := by
    by_cases hd : d = 0
    · have hv : (2 : ℚ) ≤ v := by exact_mod_cast (show 2 ≤ v by omega)
      linarith
    · have hd' : (1 : ℚ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
      have hv : (0 : ℚ) ≤ v := Nat.cast_nonneg _
      linarith
  have hab : 0 ≤ ((d : ℚ) - v) * ((d : ℚ) - v - 1) := by
    rcases lt_or_gt_of_ne hdv with h | h
    · have hh : (d : ℚ) < v := by exact_mod_cast h
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · have hh : (v : ℚ) + 1 ≤ d := by exact_mod_cast (show v + 1 ≤ d by omega)
      exact mul_nonneg (by linarith) (by linarith)
  have := mul_nonneg hab hc
  linarith

theorem rootSupport (ep kap : ℚ) (r M d x y : ℕ)
    (hep : 0 ≤ ep) (hkap0 : 0 ≤ kap) (hkap1 : kap ≤ 1)
    (hx : x ≤ M) (hy : y ≤ r) :
    prefixSquare ep d -
      (prefixSquare ep ((r : ℚ) + x) - prefixSquare ep r - x * (r * (r + kap)) +
        (prefixSquare ep ((M : ℚ) + y) - prefixSquare ep M - y * (M * (M + ep - kap)))) -
      ((d : ℚ) - (x + y : ℕ)) * q ep d ≤ 0 := by
  have hx0 : 0 ≤ (x : ℚ) * (x + ep - kap) := by
    by_cases h : x = 0
    · subst x
      simp
    · have h1 : (1 : ℚ) ≤ x := by exact_mod_cast (show 1 ≤ x by omega)
      exact mul_nonneg (by linarith) (by linarith)
  have hy0 : 0 ≤ (y : ℚ) * (y + kap) :=
    mul_nonneg (Nat.cast_nonneg _) (add_nonneg (Nat.cast_nonneg _) hkap0)
  have hxr : (x : ℚ) ≤ M := by exact_mod_cast hx
  have hyr : (y : ℚ) ≤ r := by exact_mod_cast hy
  have hcost := cutoffCost ep kap r M x y
  have htangent := prefix_tangent ep d (x + y) hep
  push_cast at htangent ⊢
  have h1 := mul_nonneg hx0 (sub_nonneg.mpr hyr)
  have h2 := mul_nonneg hy0 (sub_nonneg.mpr hxr)
  linarith

private def weightedGain (a n delta b u : ℚ) : ℚ :=
  u * (6 * (a + 1) * delta - (u + 1) * (3 * n - 4 * u - 2)) +
    b * (b + 1) * (6 * a - 3 * delta - 4 * b + 4)

private theorem weightedGain_factor (ep b ell t z : ℚ) :
    weightedGain (2 * b + ell + z) (2 * (2 * b + ell + z) + 2 + (2 * (ell + t) + ep))
      (2 * (ell + t) + ep) b (b + ell) =
    2 * ell * (ell - 1) * (6 * b + 2 * ell + 3 * z + 2) +
      3 * (2 * t + ep) * (2 * b ^ 2 + 4 * b * ell + 2 * b * z +
        ell ^ 2 + 2 * ell * z + ell) := by
  unfold weightedGain
  ring

private theorem weightedGain_nonneg (ep b ell t z : ℚ) (hep : 0 ≤ ep) (hb : 0 ≤ b)
    (hell : 1 ≤ ell) (ht : 0 ≤ t) (hz : 0 ≤ z) :
    0 ≤ weightedGain (2 * b + ell + z) (2 * (2 * b + ell + z) + 2 + (2 * (ell + t) + ep))
      (2 * (ell + t) + ep) b (b + ell) := by
  rw [weightedGain_factor]
  have hell0 : 0 ≤ ell := by linarith
  positivity

def g (n s : ℚ) : ℚ := s * (n - s - 1)

def topPrefix (n u : ℚ) : ℚ := u * (u - 1) * (3 * n - 2 * u - 2) / 6

def bottomPrefix (n a b : ℚ) : ℚ := b * (b + 1) * (3 * n - 6 * a + 2 * b - 2) / 6

theorem sum_g (n : ℚ) (u : ℕ) : (∑ j ∈ range u, g n j) = topPrefix n u := by
  induction u with
  | zero => simp [topPrefix]
  | succ u ih =>
      rw [sum_range_succ, ih, Nat.cast_succ]
      unfold topPrefix g
      ring

theorem sum_bottom (n a : ℚ) (b : ℕ) :
    (∑ j ∈ range b, ((j : ℚ) + 1) * (n - 2 * a + j)) = bottomPrefix n a b := by
  induction b with
  | zero => simp [bottomPrefix]
  | succ b ih =>
      rw [sum_range_succ, ih, Nat.cast_succ]
      unfold bottomPrefix
      ring

def support (n al be a H b u : ℚ) : ℚ :=
  u * (H + g n a - be) - topPrefix n u +
    b * (al - H) - bottomPrefix n a b - a * al

theorem affine_support (n al be a H b u : ℚ) :
    support n al be a H b u = support n al be a 0 b u + (u - b) * H := by
  unfold support
  ring

private theorem rescaled_support (n al be a H b u : ℚ) :
    6 * ((a - b - u) * support n al be (a + 1) H b u +
      b * support n al be (a + 1) H (b + 1) u +
      u * support n al be (a + 1) H b (u + 1) -
      (a + 1) * support n al be a H b u) =
      weightedGain a n (n - 2 * a - 2) b u := by
  unfold support g topPrefix bottomPrefix weightedGain
  ring

theorem adjacent_strict (al be H ep b ell t z E : ℚ)
    (hep : 0 ≤ ep) (hb : 0 ≤ b) (hell : 1 ≤ ell) (ht : 0 ≤ t) (hz : 0 ≤ z)
    (a : ℚ) (ha : a = 2 * b + ell + z)
    (n : ℚ) (hn : n = 2 * a + 2 + (2 * (ell + t) + ep))
    (h0 : support n al be (a + 1) H b (b + ell) ≤ E)
    (h1 : support n al be (a + 1) H (b + 1) (b + ell) ≤ E)
    (h2 : support n al be (a + 1) H b (b + ell + 1) ≤ E) :
    (a + 1) * support n al be a H b (b + ell) ≤ a * E := by
  have hδ : n - 2 * a - 2 = 2 * (ell + t) + ep := by linarith
  have hgain := rescaled_support n al be a H b (b + ell)
  rw [hδ] at hgain
  have hnpos : 0 ≤ weightedGain a n (2 * (ell + t) + ep) b (b + ell) := by
    rw [hn, ha]
    exact weightedGain_nonneg ep b ell t z hep hb hell ht hz
  have hcoef : 0 ≤ a - b - (b + ell) := by linarith
  have hu : 0 ≤ (b + ell) := by linarith
  have p0 := mul_le_mul_of_nonneg_left h0 hcoef
  have p1 := mul_le_mul_of_nonneg_left h1 hb
  have p2 := mul_le_mul_of_nonneg_left h2 hu
  linarith

private theorem extra_bottom (n al be a H b u : ℚ) :
    support n al be (a + 1) H (b + 1) u - support n al be a H b u =
      (n - 2 * a - 2) * (u - b - 1) - H := by
  unfold support g topPrefix bottomPrefix
  ring

theorem adjacent_boundary (ep d a n al be H b u E : ℚ)
    (_hep0 : 0 ≤ ep) (hep1 : ep ≤ 1)
    (hd : 1 ≤ d) (hda : d ≤ a) (hH : H ≤ q ep (d - 1))
    (hn : n = 2 * a + 2 * d + ep) (hbalance : u - b = d)
    (hzero : support n al be a 0 b u ≤ 0)
    (hbound : support n al be (a + 1) H (b + 1) u ≤ E) :
    (a + 1) * support n al be a H b u ≤ a * E := by
  have hdelta : n - 2 * a - 2 = 2 * d + ep - 2 := by linarith
  have hshift := extra_bottom n al be a H b u
  rw [hdelta, hbalance] at hshift
  unfold q at hH
  have hmove : d * (d - 1) ≤
      support n al be (a + 1) H (b + 1) u - support n al be a H b u := by
    linarith
  have hsize : 0 ≤ d * (d - 1) := mul_nonneg (by linarith) (by linarith)
  have hcap : H ≤ d * (d - 1) := by
    have hm := mul_nonneg (show 0 ≤ d - 1 by linarith) (show 0 ≤ 2 - ep by linarith)
    linarith
  have hd0 : 0 ≤ d := by linarith
  have ha0 : 0 ≤ a := by linarith
  have he := affine_support n al be a H b u
  rw [hbalance] at he
  have hm := mul_le_mul_of_nonneg_left hcap hd0
  have hp := mul_le_mul_of_nonneg_right hda hsize
  have hq := mul_le_mul_of_nonneg_left hmove ha0
  have hr := mul_le_mul_of_nonneg_left hbound ha0
  linarith

theorem support_reindex (ep kap r M a d b u H x y : ℚ)
    (ha : a = r + M - d) (hx : x = d + b - r) (hy : y = r - u) :
    support (2 * (r + M) + ep) (r * (r + kap)) (M * (M + ep - kap)) a H b u =
      prefixSquare ep d -
        (prefixSquare ep (r + x) - prefixSquare ep r - x * (r * (r + kap)) +
          (prefixSquare ep (M + y) - prefixSquare ep M - y * (M * (M + ep - kap)))) -
        (d - (x + y)) * (q ep d - H) := by
  rw [ha, hx, hy]
  unfold support g topPrefix bottomPrefix prefixSquare q
  ring

end D5.S3.Combinatorics.Graph.Distances.Transmission
