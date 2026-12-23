/- GID: D5/S3/Analytic/Asymptotics/SpectralWindowMinimax
   generality: G
   mirror-B: D5/B/S3/Analytic/Asymptotics/SpectralWindowMinimax
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Ordered cosine defects in a short phase window admit a sharp edge-mixture minimax certificate. -/

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Spectral minimax certificate on a short phase window

The ratio of a finite normalized cosine loss to its band-edge loss increases
with time while the full band phase is at most π. This order supplies a
minimax certificate when one edge-mixture candidate has alternating errors
at two prescribed times.
-/

open Set
open scoped BigOperators

namespace SpectralWindowMinimax

private theorem sine_cross_nonneg (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (t : ℝ) (ht0 : 0 ≤ t) (htpi : t ≤ Real.pi / 2) :
    0 ≤ r * Real.cos (r * t) * Real.sin t - Real.cos t * Real.sin (r * t) := by
  let W := fun s : ℝ => r * Real.cos (r * s) * Real.sin s - Real.cos s * Real.sin (r * s)
  have hW (s : ℝ) : HasDerivAt W ((1 - r ^ 2) * Real.sin (r * s) * Real.sin s) s := by
    have hc := (Real.hasDerivAt_cos (r * s)).comp s ((hasDerivAt_id s).const_mul r)
    have hs := (Real.hasDerivAt_sin (r * s)).comp s ((hasDerivAt_id s).const_mul r)
    have h := ((hc.const_mul r).mul (Real.hasDerivAt_sin s)).sub
      ((Real.hasDerivAt_cos s).mul hs)
    convert h using 1
    · rfl
    · simp only [Function.comp_apply, mul_one]
      ring
  have hmono : MonotoneOn W (Icc 0 (Real.pi / 2)) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    · intro s _
      exact (hW s).continuousAt.continuousWithinAt
    · exact fun s _ => (hW s).hasDerivWithinAt
    · intro s hs
      have hs' := interior_subset hs
      have h0 : 0 ≤ s := hs'.1
      have hpi : s ≤ Real.pi / 2 := hs'.2
      have hmul0 : 0 ≤ r * s := mul_nonneg hr0 h0
      have hmulpi : r * s ≤ Real.pi := by
        have h := mul_le_of_le_one_left h0 hr1
        linarith [Real.pi_pos]
      have hr2 : 0 ≤ 1 - r ^ 2 := by nlinarith [mul_nonneg hr0 (sub_nonneg.mpr hr1)]
      exact mul_nonneg (mul_nonneg hr2
        (Real.sin_nonneg_of_nonneg_of_le_pi hmul0 hmulpi))
        (Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos]))
  have h := hmono (show (0 : ℝ) ∈ Icc 0 (Real.pi / 2) by
    exact ⟨le_rfl, by positivity⟩) (show t ∈ Icc 0 (Real.pi / 2) from ⟨ht0, htpi⟩) ht0
  simpa [W] using h

private theorem sine_ratio_monotone (r x y : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ Real.pi / 2) :
    Real.sin (r*x) / Real.sin x ≤ Real.sin (r*y) / Real.sin y := by
  let f := fun t : ℝ => Real.sin (r*t) / Real.sin t
  have hsin (t : ℝ) (ht : t ∈ Icc x y) : 0 < Real.sin t :=
    Real.sin_pos_of_pos_of_lt_pi (hx.trans_le ht.1) (by linarith [ht.2, Real.pi_pos, hy])
  have hderiv (t : ℝ) (ht : t ∈ Icc x y) :
      HasDerivAt f
        ((r * Real.cos (r*t) * Real.sin t - Real.cos t * Real.sin (r*t)) / Real.sin t ^ 2) t := by
    have h := ((Real.hasDerivAt_sin (r * t)).comp t ((hasDerivAt_id t).const_mul r)).div
      (Real.hasDerivAt_sin t) (hsin t ht).ne'
    convert h using 1
    · rfl
    · simp only [Function.comp_apply, mul_one]
      ring
  have hmono : MonotoneOn f (Icc x y) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    · intro t ht
      exact (hderiv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hderiv t (interior_subset ht)).hasDerivWithinAt
    · intro t ht
      have ht' := interior_subset ht
      exact div_nonneg (sine_cross_nonneg r hr0 hr1 t
        (hx.le.trans ht'.1) (ht'.2.trans hy)) (sq_nonneg _)
  exact hmono ⟨le_rfl,hxy⟩ ⟨hxy,le_rfl⟩ hxy

private theorem defect_half_angle (z : ℝ) : 1 - Real.cos z = 2 * Real.sin (z / 2) ^ 2 := by
  have h := Real.cos_two_mul_eq_one_sub (z / 2)
  rw [show 2 * (z / 2) = z by ring] at h
  rw [h]
  ring

private theorem phase_band_ratio (x y u : ℝ) (hx : 0 < x) (hxy : x ≤ y)
    (hy : y ≤ Real.pi) (hu : |u| ≤ 1) :
    (1 - Real.cos (x*u)) * (1 - Real.cos y) ≤
      (1 - Real.cos (y*u)) * (1 - Real.cos x) := by
  let r := |u|
  have hr0 : 0 ≤ r := abs_nonneg _
  have hcos (t : ℝ) (ht : 0 ≤ t) : Real.cos (t * u) = Real.cos (r * t) := by
    rw [← Real.cos_abs (t*u), abs_mul, abs_of_nonneg ht]
    congr 1
    exact mul_comm _ _
  rw [hcos x hx.le, hcos y (hx.le.trans hxy)]
  simp only [defect_half_angle]
  have hsinx : 0 < Real.sin (x / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hsiny : 0 < Real.sin (y / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hratio := sine_ratio_monotone r (x/2) (y/2) hr0 hu
    (by linarith) (by linarith) (by linarith)
  have hprod := (div_le_div_iff₀ hsinx hsiny).mp hratio
  rw [show r * (x/2) = r*x/2 by ring, show r*(y/2) = r*y/2 by ring] at hprod
  have hsinr (t : ℝ) (ht0 : 0 ≤ t) (htpi : t ≤ Real.pi) :
      0 ≤ Real.sin (r*t/2) := by
    have hrt := mul_le_of_le_one_left ht0 hu
    exact Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
  have hnonneg : 0 ≤ Real.sin (r*x/2) * Real.sin (y/2) :=
    mul_nonneg (hsinr x hx.le (hxy.trans hy)) hsiny.le
  have hsq := pow_le_pow_left₀ hnonneg hprod 2
  calc
    2 * Real.sin (r*x/2)^2 * (2 * Real.sin (y/2)^2) =
        4 * (Real.sin (r*x/2) * Real.sin (y/2))^2 := by ring
    _ ≤ 4 * (Real.sin (r*y/2) * Real.sin (x/2))^2 :=
      mul_le_mul_of_nonneg_left hsq (by norm_num)
    _ = 2 * Real.sin (r*y/2)^2 * (2 * Real.sin (x/2)^2) := by ring

/-- On the phase window [0, π], a normalized finite cosine loss is bounded
by the band-edge loss, and the ratio of these two losses is nondecreasing.
Every constant fraction of the edge loss is realized by a two-atom spectrum.
An edge fraction with alternating signed target errors at two ordered times
therefore certifies the exact minimax error on these times. -/
theorem spectral_window_minimax {ι : Type*} [Fintype ι]
    (w u : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hu : ∀ i, |u i| ≤ 1) :
    let D := fun r : ℝ => 1 - Real.cos r
    let L := fun r : ℝ => ∑ i, w i * (1 - Real.cos (r * u i))
    (∀ r, 0 ≤ r → r ≤ Real.pi → 0 ≤ L r ∧ L r ≤ D r) ∧
    (∀ s t, 0 < s → s ≤ t → t ≤ Real.pi → L s * D t ≤ L t * D s) ∧
    (∀ p : ℝ, 0 ≤ p → p ≤ 1 →
      ∃ wEdge uEdge : Fin 2 → ℝ, (∀ i, 0 ≤ wEdge i) ∧
        (∑ i, wEdge i = 1) ∧ (∀ i, |uEdge i| ≤ 1) ∧
        (∀ r : ℝ, (∑ i, wEdge i * (1 - Real.cos (r * uEdge i))) = p * D r)) ∧
    (∀ (A : ℝ → ℝ) (s t p e : ℝ),
      0 < s → s ≤ t → t ≤ Real.pi → 0 ≤ p → p ≤ 1 → 0 ≤ e →
      A s - p * D s = e → A t - p * D t = -e →
      e ≤ max |L s - A s| |L t - A t| ∧
        max |p * D s - A s| |p * D t - A t| = e) := by
  let D := fun r : ℝ => 1 - Real.cos r
  let L := fun r : ℝ => ∑ i, w i * (1 - Real.cos (r * u i))
  have hbounds (r : ℝ) (hr0 : 0 ≤ r) (hrpi : r ≤ Real.pi) :
      0 ≤ L r ∧ L r ≤ D r := by
    constructor
    · exact Finset.sum_nonneg fun i _ =>
        mul_nonneg (hw i) (sub_nonneg.mpr (Real.cos_le_one _))
    · calc
        L r ≤ ∑ i, w i * D r := by
          apply Finset.sum_le_sum
          intro i _
          have hphase : |r * u i| ≤ r := by
            rw [abs_mul, abs_of_nonneg hr0]
            exact mul_le_of_le_one_right hr0 (hu i)
          have hcos : Real.cos r ≤ Real.cos (r * u i) := by
            rw [← Real.cos_abs (r * u i)]
            exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hrpi hphase
          exact mul_le_mul_of_nonneg_left (sub_le_sub_left hcos 1) (hw i)
        _ = D r := by rw [← Finset.sum_mul, hw1, one_mul]
  have horder (s t : ℝ) (hs : 0 < s) (hst : s ≤ t) (ht : t ≤ Real.pi) :
      L s * D t ≤ L t * D s := by
    calc
      L s * D t = ∑ i, w i * ((1 - Real.cos (s * u i)) * D t) := by
        simp only [L, Finset.sum_mul, mul_assoc]
      _ ≤ ∑ i, w i * ((1 - Real.cos (t * u i)) * D s) :=
        Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (phase_band_ratio s t (u i) hs hst ht (hu i)) (hw i)
      _ = L t * D s := by simp only [L, Finset.sum_mul, mul_assoc]
  refine ⟨hbounds, horder, ?_, ?_⟩
  · intro p hp0 hp1
    let wEdge := fun i : Fin 2 => if i = 0 then 1 - p else p
    let uEdge := fun i : Fin 2 => if i = 0 then (0 : ℝ) else 1
    refine ⟨wEdge, uEdge, ?_, ?_, ?_, ?_⟩
    · intro i
      dsimp only [wEdge]
      split_ifs <;> linarith
    · rw [Fin.sum_univ_two]
      simp [wEdge]
    · intro i
      dsimp only [uEdge]
      split_ifs <;> norm_num
    · intro r
      rw [Fin.sum_univ_two]
      simp [wEdge, uEdge]
  · intro A s t p e hs hst ht hp0 hp1 he hleft hright
    have hDpos (r : ℝ) (hr0 : 0 < r) (hrpi : r ≤ Real.pi) : 0 < D r := by
      have h := Real.cos_lt_cos_of_nonneg_of_le_pi
        (show 0 ≤ (0 : ℝ) by norm_num) hrpi hr0
      rw [Real.cos_zero] at h
      exact sub_pos.mpr h
    have hsD := hDpos s hs (hst.trans ht)
    have htD := hDpos t (hs.trans_le hst) ht
    constructor
    · by_contra! hsmall
      have hsErr := (neg_le_abs (L s - A s)).trans (le_max_left |L s - A s| |L t - A t|)
      have htErr := (le_abs_self (L t - A t)).trans (le_max_right |L s - A s| |L t - A t|)
      have hs' : p * D s < L s := by linarith
      have ht' : L t < p * D t := by linarith
      have hcontr : p * D s * D t < p * D s * D t := calc
        p * D s * D t < L s * D t := mul_lt_mul_of_pos_right hs' htD
        _ ≤ L t * D s := horder s t hs hst ht
        _ < p * D t * D s := mul_lt_mul_of_pos_right ht' hsD
        _ = p * D s * D t := by ring
      exact (lt_irrefl _ hcontr)
    · have hleft' : p * D s - A s = -e := by linarith
      have hright' : p * D t - A t = e := by linarith
      rw [hleft', hright', abs_neg, abs_of_nonneg he, max_self]

end SpectralWindowMinimax
