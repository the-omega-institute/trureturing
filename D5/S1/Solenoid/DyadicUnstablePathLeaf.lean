/- GID: D5/S1/Solenoid/DyadicUnstablePathLeaf
   generality: I
   mirror-B: D5/B/S1/Solenoid/DyadicUnstablePathLeaf
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Zero integer carries identify dyadic path leaves with backward asymptotic pairs. -/

import D5.S1.Solenoid.DyadicPathComponent
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.Convex.PathConnected

/-! Integer-carry rigidity reconstructs arbitrary convergent coherent roots. -/

noncomputable section

namespace D5.S1.Solenoid.DyadicSolenoid

open Filter Topology

/-- Coordinate shift, the inverse of coordinatewise doubling by coherence. -/
def sigma : DyadicSolenoid →+ DyadicSolenoid where
  toFun x := ⟨fun j => x.1 (j + 1), fun j => x.2 (j + 1)⟩
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem iterate_coordinates (x : DyadicSolenoid) (n j : ℕ) :
    ((sigma^[n]) x).1 j = x.1 (j + n) := by
  induction n generalizing j with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change ((sigma^[n]) x).1 (j + 1) = _
    rw [ih, show j + 1 + n = j + (n + 1) by omega]

private theorem iterate_sub (x y : DyadicSolenoid) (n : ℕ) :
    (sigma^[n]) (y - x) = (sigma^[n]) y - (sigma^[n]) x := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_sub]

private theorem reconstruct_real_parameter (d : DyadicSolenoid)
    (hd : Tendsto (fun n : ℕ => d.1 n) atTop (nhds 0)) :
    ∃ t : ℝ, d = realFlow t := by
  let b : ℕ → ℝ := fun n => (AddCircle.equivIco (1 : ℝ) (-1 / 2) (d.1 n)).val
  have hb (n : ℕ) : ((b n : ℝ) : AddCircle (1 : ℝ)) = d.1 n :=
    AddCircle.coe_equivIco
  have hb_norm (n : ℕ) : ‖d.1 n‖ = |b n| := by
    rw [← hb n]
    apply (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) (by norm_num)).2
    have h := (AddCircle.equivIco (1 : ℝ) (-1 / 2) (d.1 n)).property
    change -1 / 2 ≤ b n ∧ b n < -1 / 2 + 1 at h
    norm_num only [abs_one]
    exact abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩
  have hsmall : ∀ᶠ n in atTop, |b n| < (1 / 4 : ℝ) := by
    have hnorm : Tendsto (fun n : ℕ => ‖d.1 n‖) atTop (nhds (0 : ℝ)) := by
      simpa only [norm_zero] using hd.norm
    filter_upwards [hnorm.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))]
      with n hn
    rwa [hb_norm n] at hn
  obtain ⟨N, hN⟩ := eventually_atTop.1 hsmall
  have carry_zero (n : ℕ) (hn : N ≤ n) : 2 * b (n + 1) = b n := by
    have hc : (((2 : ℕ) • b (n + 1) - b n : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      rw [AddCircle.coe_sub, AddCircle.coe_nsmul, hb, hb, d.2 n, sub_self]
    obtain ⟨z, hz⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hc
    have hzreal : (z : ℝ) = 2 * b (n + 1) - b n := by
      simpa only [zsmul_eq_mul, mul_one, nsmul_eq_mul, Nat.cast_ofNat] using hz
    have hn0 := abs_lt.mp (hN n hn)
    have hn1 := abs_lt.mp (hN (n + 1) (by omega))
    have hzabs : |(z : ℝ)| < (3 / 4 : ℝ) := by
      rw [hzreal]
      exact abs_lt.mpr ⟨by linarith [hn0.2, hn1.1], by linarith [hn0.1, hn1.2]⟩
    have hz0 : z = 0 := by
      apply Int.abs_lt_one_iff.mp
      exact_mod_cast (lt_trans hzabs (by norm_num : (3 / 4 : ℝ) < 1))
    rw [hz0, Int.cast_zero] at hzreal
    linarith
  have tail_halves (k : ℕ) : b (N + k) = b N / (2 : ℝ)^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hc := carry_zero (N + k) (by omega)
      have hs : b (N + (k + 1)) = b (N + k) / 2 := by
        rw [show N + (k + 1) = (N + k) + 1 by omega]
        linarith
      rw [hs, ih, pow_succ, div_div]
  let t : ℝ := (2 : ℝ)^N * b N
  have tail_coordinates (k : ℕ) : d.1 (N + k) = (realFlow t).1 (N + k) := by
    rw [← hb, tail_halves]
    change (((b N / (2 : ℝ)^k : ℝ) : AddCircle (1 : ℝ))) =
      (((2 : ℝ)^N * b N / (2 : ℝ)^(N + k) : ℝ) : AddCircle (1 : ℝ))
    congr 1
    rw [pow_add]
    field_simp
  refine ⟨t, ?_⟩
  ext j
  calc
    d.1 j = (2 ^ N : ℕ) • d.1 (j + N) := (coordinates d j N).symm
    _ = (2 ^ N : ℕ) • (realFlow t).1 (j + N) := by
      congr 1
      simpa only [Nat.add_comm] using tail_coordinates j
    _ = (realFlow t).1 j := coordinates (realFlow t) j N

private theorem iterate_realFlow (t : ℝ) (n : ℕ) :
    (sigma^[n]) (realFlow t) = realFlow (t / (2 : ℝ)^n) := by
  ext j
  rw [iterate_coordinates]
  change ((t / (2 : ℝ)^(j + n) : ℝ) : AddCircle (1 : ℝ)) =
    ((t / (2 : ℝ)^n / (2 : ℝ)^j : ℝ) : AddCircle (1 : ℝ))
  rw [div_div, pow_add, mul_comm ((2 : ℝ)^j)]

/-- For every pair in the actual inverse-limit topology, the path relation is
exactly backward asymptotic convergence for doubling. -/
theorem dyadic_unstable_path_leaf (x y : DyadicSolenoid) :
    Joined x y ↔ Tendsto (fun n : ℕ => (sigma^[n]) y - (sigma^[n]) x)
      atTop (nhds 0) := by
  constructor
  · intro hxy
    obtain ⟨t, ht, _⟩ := (dyadic_path_orbit_classification x y).mp hxy
    have hd : y - x = realFlow t := (sub_eq_iff_eq_add).2 ht
    have hseq : (fun n : ℕ => (sigma^[n]) y - (sigma^[n]) x) =
        fun n : ℕ => realFlow (t / (2 : ℝ)^n) := by
      funext n
      rw [← iterate_sub, hd, iterate_realFlow]
    rw [hseq]
    have hp : Tendsto (fun n : ℕ => t / (2 : ℝ)^n) atTop (nhds (0 : ℝ)) := by
      simpa only [one_div, one_mul, inv_pow, mul_zero, div_eq_mul_inv] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul t
    simpa only [Function.comp_def, map_zero] using
      (dyadic_time_separation.2.2.1.tendsto 0).comp hp
  · intro hxy
    have hd : Tendsto (fun n : ℕ => (sigma^[n]) (y - x)) atTop (nhds 0) := by
      simpa only [iterate_sub] using hxy
    have heval := ((continuous_apply 0).comp continuous_subtype_val).tendsto
      (0 : DyadicSolenoid)
    have hcoordinates : Tendsto (fun n : ℕ => (y - x).1 n) atTop (nhds 0) := by
      simpa only [Function.comp_def, iterate_coordinates, zero_add,
        AddSubgroup.coe_zero, Pi.zero_apply] using heval.comp hd
    obtain ⟨t, ht⟩ := reconstruct_real_parameter (y - x) hcoordinates
    have hj := (PathConnectedSpace.joined (0 : ℝ) t).map dyadic_time_separation.2.2.1
    have he : y = realFlow t + x := (sub_eq_iff_eq_add).1 ht
    simpa only [map_zero, zero_add, ← he] using hj.add (Joined.refl x)

end D5.S1.Solenoid.DyadicSolenoid
