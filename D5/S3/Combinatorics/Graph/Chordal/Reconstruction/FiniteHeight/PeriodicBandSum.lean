/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/FiniteHeight/PeriodicBandSum
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Telescoping periodic-band inequalities with lighter initial rows. -/

import D5.S3.Combinatorics.Graph.Chordal.PeriodicBandCochains
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Weighted periodic-band lane sums -/

namespace SimpleGraph.FiniteHeightBanach

open Omega.PeriodicBandCochains (band)
open scoped BigOperators

private theorem band_forward_formula {w u v : ℕ} (r : Fin w) (huv : u < v) :
    band r u v = ((if v % w = r.val then 1 else 0) - 1 / (w : ℝ)) +
      (if v - u = w then (if u % w = r.val then 1 else 0) - 1 / (w : ℝ) else 0) := by
  unfold band
  exact ite_eq_left huv

private theorem band_full_jump {w : ℕ} (r : Fin w) {u : ℕ} (hu : u % w = r.val) :
    band r u (u + w) = 2 - 2 / (w : ℝ) := by
  have hw := Nat.zero_lt_of_lt r.isLt
  have hv : (u + w) % w = r.val := by simpa using hu
  rw [band_forward_formula r (by omega : u < u + w)]
  simp only [hv, hu, Nat.add_sub_cancel_left, ite_true]
  ring

/-- Summing the residue lanes cancels their endpoints and gives the trace and
total mass of the periodic band with initial short rows of mass `1 / w`. -/
theorem weighted_periodic_band_sum {w q : ℕ} (hw : 0 < w)
    (H : Fin w → ℕ → ℝ) (hH : ∀ t, ∑ r, H r t = 0) (R : ℝ)
    (regular : ∀ (r : Fin w) (u v : ℕ), u < v → v ≤ u + w → v ≤ w * (q + 1) →
      2 + band r u v + H r u - H r v ≤ R)
    (initial : ∀ r, 0 < r.val →
      band r 0 r.val + H r 0 - H r r.val ≤ R / (w : ℝ)) :
    (4 * (w : ℝ) - 2) * q + 3 * w - 1 ≤ ((w : ℝ) * ((q : ℝ) + 1) + 1 - 1 / w) * R := by
  classical
  let finish := w * (q + 1)
  let zero : Fin w := ⟨0, hw⟩
  have hfinish : finish = q * w + w := by
    simp only [finish, Nat.mul_succ, Nat.mul_comm w q]
  have hmod_finish : finish % w = 0 := by simp [finish]
  have lane (r : Fin w) :
      (q : ℝ) * (4 - 2 / (w : ℝ)) + 3 - 2 / (w : ℝ) +
        (if r = zero then 1 else 0) + H r 0 - H r finish ≤
      ((q : ℝ) + 1 + 1 / (w : ℝ)) * R - (if r = zero then R / (w : ℝ) else 0) := by
    let start := if r = zero then w else r.val
    have hstartw : start ≤ w := by
      by_cases hr : r = zero <;> simp [start, hr, r.isLt.le]
    have hstart_mod : start % w = r.val := by
      by_cases hr : r = zero
      · subst r
        simp [start, zero]
      · simp [start, hr, Nat.mod_eq_of_lt r.isLt]
    have hlast : start + q * w ≤ finish := by omega
    have steps (j : ℕ) (hj : j ≤ q) :
        (j : ℝ) * (4 - 2 / (w : ℝ)) + H r start - H r (start + j * w) ≤ (j : ℝ) * R := by
      induction j with
      | zero => simp
      | succ j ih =>
        have hnext : start + (j + 1) * w ≤ finish :=
          (Nat.add_le_add_left (Nat.mul_le_mul_right w hj) start).trans hlast
        have hoffset : start + (j + 1) * w = start + j * w + w := by
          rw [Nat.succ_mul, Nat.add_assoc]
        have hjump := regular r (start + j * w) (start + (j + 1) * w)
          (by rw [hoffset]; omega) (by rw [hoffset])
          (by simpa only [finish] using hnext)
        have hres : (start + j * w) % w = r.val := by simpa using hstart_mod
        rw [hoffset, band_full_jump r hres] at hjump
        rw [hoffset, Nat.cast_succ]
        nlinarith [ih (Nat.le_of_succ_le hj)]
    have hsteps := steps q le_rfl
    by_cases hr : r = zero
    · have hstart : start = w := ite_eq_left hr
      have hmod : (0 : ℕ) % w = r.val := by simp [hr, zero]
      have happend : start + q * w = finish := by omega
      have hfirst := regular r 0 w hw (by omega) (by change w ≤ finish; omega)
      have hfirst_value : band r 0 w = 2 - 2 / (w : ℝ) := by
        simpa only [Nat.zero_add] using band_full_jump r hmod
      rw [hfirst_value] at hfirst
      rw [happend, hstart] at hsteps
      rw [ite_eq_left hr, ite_eq_left hr]
      simp only [div_eq_mul_inv] at *
      nlinarith
    · have hstart : start = r.val := ite_eq_right hr
      have hrpos : 0 < r.val := Nat.pos_of_ne_zero (fun h => hr (Fin.ext h))
      have hin := initial r hrpos
      have hin_value : band r 0 r.val = 1 - 1 / (w : ℝ) := by
        rw [band_forward_formula r hrpos, Nat.mod_eq_of_lt r.isLt]
        simp [r.isLt.ne]
      rw [hin_value] at hin
      have hlt : start + q * w < finish := by omega
      have hout := regular r (start + q * w) finish hlt (by omega) le_rfl
      have hout_value : band r (start + q * w) finish = -(1 / (w : ℝ)) := by
        rw [band_forward_formula r hlt, hmod_finish, ite_eq_right hrpos.ne,
          ite_eq_right (show finish - (start + q * w) ≠ w by omega)]
        ring
      rw [hout_value] at hout
      rw [hstart] at hsteps hout
      rw [ite_eq_right hr, ite_eq_right hr]
      simp only [div_eq_mul_inv] at *
      nlinarith
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin w))) fun r _ => lane r
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Fintype.sum_ite_eq',
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hH, add_zero,
    sub_zero] at hsum
  have hw0 : (w : ℝ) ≠ 0 := by positivity
  convert hsum using 1
  all_goals field_simp <;> ring

end SimpleGraph.FiniteHeightBanach
