/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/CubicQuarticJung/OrderedPairWitness
   generality: G
   mirror-B: none(waiver:covered-by-cubic-and-quartic-schatten-exact-separation-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Ordered-pair sites have exact powered norms and distances with coordinatewise balance. -/

import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.CubicQuarticJung.CoordinatePowers
import Mathlib.Analysis.Convex.Mul
import Mathlib.Data.Fintype.EquivFin

/-! # Ordered-pair witnesses for real coordinate Jung bounds -/

namespace SimpleGraph.CubicQuarticJung

open LpHullGap (CoordinateSpace)
open scoped BigOperators

noncomputable section

private def spike {k : ℕ} (i j : Fin k) : ℝ := if j = i then 1 else 0

private abbrev OrderedPairs (k : ℕ) :=
  (Finset.univ : Finset (Fin k)).offDiag

private def orderedPairIndex (k : ℕ) : Fin (k * (k - 1)) ≃ ↥(OrderedPairs k) :=
  (Finset.equivFinOfCardEq (s := OrderedPairs k) (by
    simp [OrderedPairs, Finset.offDiag_card, Nat.mul_sub_one])).symm

/-- The coordinate indexed by `(j, l)` is the indicator of `i = j` minus that of `i = l`. -/
def orderedPairWitness (p k : ℕ) (i : Fin k) : CoordinateSpace p (k * (k - 1)) :=
  WithLp.toLp _ fun t =>
    spike i (orderedPairIndex k t).val.1 - spike i (orderedPairIndex k t).val.2

private theorem sum_one_spike {k : ℕ} (i : Fin k) (f : ℝ → ℝ) :
    (∑ t, f (spike i t)) = ((k : ℝ) - 1) * f 0 + f 1 := by
  classical
  have hk : 1 ≤ k := by have := i.isLt; omega
  calc
    (∑ t, f (spike i t)) = (∑ t ∈ Finset.univ.erase i, f (spike i t)) + f 1 := by
      simp [spike]
    _ = _ := by
      have h (t) (ht : t ∈ Finset.univ.erase i) : f (spike i t) = f 0 := by
        simp [spike, (Finset.mem_erase.mp ht).1]
      rw [Finset.sum_congr rfl h]
      simp [Finset.card_erase_of_mem, Nat.cast_sub hk, nsmul_eq_mul]

private theorem sum_two_spikes {k : ℕ} {i j : Fin k} (hij : i ≠ j) (f : ℝ → ℝ) :
    (∑ t, f (spike i t - spike j t)) = ((k : ℝ) - 2) * f 0 + f 1 + f (-1) := by
  classical
  have hmem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ _⟩
  have hk : 2 ≤ k := by
    have hcard := Finset.card_le_card (Finset.subset_univ ({i, j} : Finset (Fin k)))
    simpa [hij] using hcard
  calc
    (∑ t, f (spike i t - spike j t)) =
        ((∑ t ∈ (Finset.univ.erase j).erase i, f (spike i t - spike j t)) + f 1) +
          f (-1) := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j), ← Finset.sum_erase_add _ _ hmem]
      simp [spike, hij, hij.symm]
    _ = _ := by
      have h (t) (ht : t ∈ (Finset.univ.erase j).erase i) :
          f (spike i t - spike j t) = f 0 := by
        simp [spike, (Finset.mem_erase.mp ht).1,
          (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1]
      rw [Finset.sum_congr rfl h]
      rw [Finset.sum_const, Finset.card_erase_of_mem hmem,
        Finset.card_erase_of_mem (Finset.mem_univ j)]
      simp only [Finset.card_univ, Fintype.card_fin, tsub_tsub, nsmul_eq_mul]
      rw [show k - (1 + 1) = k - 2 from rfl, Nat.cast_sub hk, Nat.cast_ofNat]

private theorem sum_pair_coordinates {k : ℕ} (g : Fin k → ℝ) (f : ℝ → ℝ) (hf : f 0 = 0) :
    (∑ t, f (g (orderedPairIndex k t).val.1 - g (orderedPairIndex k t).val.2)) =
      ∑ a, ∑ b, f (g a - g b) := by
  classical
  let term (u : Fin k × Fin k) := f (g u.1 - g u.2)
  change (∑ t, term (orderedPairIndex k t).val) = _
  rw [(orderedPairIndex k).sum_comp (fun u => term u.val)]
  rw [← Finset.sum_subtype (OrderedPairs k) (fun _ => Iff.rfl) term]
  rw [← Fintype.sum_prod_type' (fun a b => f (g a - g b))]
  change (∑ u ∈ OrderedPairs k, term u) = ∑ u, term u
  apply Finset.sum_subset (Finset.subset_univ _)
  intro u _ hu
  have heq : u.1 = u.2 := by simpa [OrderedPairs, Finset.mem_offDiag] using hu
  simp [term, heq, hf]

/-- There are `2(k-1)` unit-magnitude coordinates at each site. -/
theorem orderedPairWitness_norm_pow {p k : ℕ} [Fact (1 ≤ ENNReal.ofReal (p : ℝ))]
    (hp : 0 < p) (i : Fin k) : ‖orderedPairWitness p k i‖ ^ p = 2 * ((k : ℝ) - 1) := by
  rw [← sub_zero (orderedPairWitness p k i), ← coordinateDistPow_eq_norm_pow hp]
  change (∑ t, |spike i (orderedPairIndex k t).val.1 -
    spike i (orderedPairIndex k t).val.2 - 0| ^ p) = _
  simp only [sub_zero]
  rw [sum_pair_coordinates (spike i) (fun x => |x| ^ p) (by simp [hp.ne'])]
  have hrow (a : Fin k) :
      (∑ b, |spike i a - spike i b| ^ p) =
        ((k : ℝ) - 1) * |spike i a - 0| ^ p + |spike i a - 1| ^ p :=
    sum_one_spike i (fun x => |spike i a - x| ^ p)
  simp_rw [hrow]
  let row (x : ℝ) := ((k : ℝ) - 1) * |x - 0| ^ p + |x - 1| ^ p
  change (∑ a, row (spike i a)) = _
  rw [sum_one_spike i row]
  norm_num [row, hp.ne']
  ring

/-- Distinct sites differ by magnitude two on two coordinates and by magnitude one on
`4(k-2)` coordinates. -/
theorem orderedPairWitness_pair_pow {p k : ℕ} [Fact (1 ≤ ENNReal.ofReal (p : ℝ))]
    (hp : 0 < p) {i j : Fin k} (hij : i ≠ j) :
    ‖orderedPairWitness p k i - orderedPairWitness p k j‖ ^ p =
      2 * (2 : ℝ) ^ p + 4 * ((k : ℝ) - 2) := by
  rw [← coordinateDistPow_eq_norm_pow hp]
  let g (t : Fin k) := spike i t - spike j t
  have heq (t : Fin (k * (k - 1))) :
      orderedPairWitness p k i t - orderedPairWitness p k j t =
        g (orderedPairIndex k t).val.1 - g (orderedPairIndex k t).val.2 := by
    unfold orderedPairWitness g
    ring
  simp_rw [heq]
  rw [sum_pair_coordinates g (fun x => |x| ^ p) (by simp [hp.ne'])]
  have hrow (a : Fin k) :
      (∑ b, |g a - g b| ^ p) =
        ((k : ℝ) - 2) * |g a - 0| ^ p + |g a - 1| ^ p + |g a - (-1)| ^ p :=
    sum_two_spikes hij (fun x => |g a - x| ^ p)
  simp_rw [hrow]
  let row (x : ℝ) := ((k : ℝ) - 2) * |x - 0| ^ p + |x - 1| ^ p + |x - (-1)| ^ p
  change (∑ a, row (spike i a - spike j a)) = _
  rw [sum_two_spikes hij row]
  norm_num [row, hp.ne']
  ring

/-- Each coordinate has one positive unit entry, one negative unit entry and zeros elsewhere. -/
theorem orderedPairWitness_sum_apply (p k : ℕ) (t : Fin (k * (k - 1))) (f : ℝ → ℝ)
    (h0 : f 0 = 0) : ∑ i, f (orderedPairWitness p k i t) = f 1 + f (-1) := by
  let u := orderedPairIndex k t
  have hne : u.val.1 ≠ u.val.2 := (Finset.mem_offDiag.mp u.property).2.2
  have heq (i : Fin k) : orderedPairWitness p k i t = spike u.val.1 i - spike u.val.2 i := by
    change spike i u.val.1 - spike i u.val.2 = _
    simp [spike, eq_comm]
  simp_rw [heq]
  rw [sum_two_spikes hne, h0, mul_zero, zero_add]

/-- Every center incurs total powered cost at least twice the number of coordinates. -/
theorem orderedPairWitness_total_lower {p k : ℕ} [Fact (1 ≤ ENNReal.ofReal (p : ℝ))]
    (hp : 0 < p) (hk : 2 ≤ k) (z : CoordinateSpace p (k * (k - 1))) :
    2 * (k : ℝ) * ((k : ℝ) - 1) ≤ ∑ i, ‖orderedPairWitness p k i - z‖ ^ p := by
  classical
  simp_rw [← coordinateDistPow_eq_norm_pow hp]
  rw [Finset.sum_comm]
  have hcoordinate (t : Fin (k * (k - 1))) :
      2 ≤ ∑ i, |orderedPairWitness p k i t - z t| ^ p := by
    let u := orderedPairIndex k t
    have hne : u.val.1 ≠ u.val.2 := (Finset.mem_offDiag.mp u.property).2.2
    have hpos : orderedPairWitness p k u.val.1 t = 1 := by
      change spike u.val.1 u.val.1 - spike u.val.1 u.val.2 = 1
      simp [spike, hne.symm]
    have hneg : orderedPairWitness p k u.val.2 t = -1 := by
      change spike u.val.2 u.val.1 - spike u.val.2 u.val.2 = -1
      simp [spike, hne]
    have hsum : 2 ≤ |1 - z t| + |-1 - z t| := by
      have h := abs_sub_le (1 - z t) 0 (-1 - z t)
      rw [show (1 : ℝ) - z t - (-1 - z t) = 2 by ring, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        sub_zero, zero_sub, abs_neg] at h
      exact h
    have hj := (convexOn_pow p).2
      (show |1 - z t| ∈ Set.Ici 0 from abs_nonneg (1 - z t))
      (show |-1 - z t| ∈ Set.Ici 0 from abs_nonneg (-1 - z t))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    have hm : 1 ≤ (1 / 2 : ℝ) * |1 - z t| + 1 / 2 * |-1 - z t| := by linarith
    have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hm p
    rw [one_pow] at hpow
    simp only [smul_eq_mul] at hj
    calc
      2 ≤ |1 - z t| ^ p + |-1 - z t| ^ p := by linarith
      _ = ∑ i ∈ ({u.val.1, u.val.2} : Finset (Fin k)),
          |orderedPairWitness p k i t - z t| ^ p := by
        rw [Finset.sum_pair hne, hpos, hneg]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => by positivity)
  calc
    2 * (k : ℝ) * ((k : ℝ) - 1) =
        ∑ _t : Fin (k * (k - 1)), (2 : ℝ) := by
      simp [Nat.cast_sub (by omega : 1 ≤ k), nsmul_eq_mul]
      ring
    _ ≤ _ := Finset.sum_le_sum fun t _ => hcoordinate t

end

end SimpleGraph.CubicQuarticJung
