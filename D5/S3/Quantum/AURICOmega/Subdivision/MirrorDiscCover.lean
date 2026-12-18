/- GID: D5/S3/Quantum/AURICOmega/Subdivision/MirrorDiscCover
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/Subdivision/MirrorDiscCover
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: For a real multiplier lam and an embedding sigma of Q(lam) into C, the rational starts that reach 1 or 2 on the mirror line are exactly those of the trivial list when a family of cells covers 1 and 2, each cell being the set of field elements that satisfy a side condition and whose sigma-images lie in a family of closed discs, s -> s / sigma(lam) + 2 and s -> 2 / (s + 1) send each point of a cell into some cell under explicit inequalities in the centres and radii, and the rational points of the ray lam x avoid every cell; the inequalities are exact disc containments, because inversion maps a closed disc not containing 0 onto a closed disc, and an open ray misses a closed disc exactly under an explicit condition. -/

import D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
The ray criterion `mirrorStep_hits_iff_of_ray` of `MirrorConjugateDisc` decides the rational
starts of `mirrorStep lam` from a set `U` that contains `1` and `2`, is mapped into itself by
`h s = (σ lam)⁻¹ * s + 2` and by `c s = 2 / (s + 1)`, and misses the points `σ lam * x` for
rational `x > 0`. This module gives `U` a shape in which the three requirements become explicit
inequalities in centres and radii.

`image_inv_closedBall`: for `|ϱ| < ‖w‖`, inversion `u ↦ u⁻¹` maps `closedBall w ϱ` onto the closed
disc about `conj w / N` of radius `ϱ / N`, `N = ‖w‖ ^ 2 - ϱ ^ 2`. The inclusion is the identity
`ϱ² ‖u‖² - ‖ϱ² + conj w * d‖² = (ϱ² - ‖d‖²) (‖w‖² - ϱ²)` with `d = u - w`; surjectivity follows
because the data `(conj w / N, ϱ / N)` are mapped back to `(w, ϱ)` by the same formula.

`two_div_add_one_closedBall_subset_iff`: for `0 ≤ ϱ < ‖z + 1‖`, the map `c` sends `closedBall z ϱ`
into `closedBall m R` exactly when one explicit inequality holds; the converse direction uses the
point of the image disc farthest from `m`.

`forall_pos_lt_norm_mul_sub_iff`: for `y ≠ 0`, the open ray `y * x`, `x > 0`, misses
`closedBall z ϱ` exactly when `Re (conj y * z) ≤ 0` and `ϱ ≤ ‖z‖`, or
`ϱ * ‖y‖ < |Im (conj y * z)|`; the converse direction uses the foot point
`x = Re (conj y * z) / ‖y‖ ^ 2`.

`mirrorStep_hits_iff_of_discCover`: cells are indexed by `a : α`; cell `a` is the set of
`t ∈ ℚ⟮lam⟯` with `t ∈ J a` and `‖σ t - z a i‖ ≤ ϱ a i` for every `i : ι`. If `1` and `2` lie in
cells, every point of a cell is sent by `h` and by `c` into some cell, disc by disc through the
inequality of the affine map and that of `two_div_add_one_closedBall_subset_iff`, and no rational
point `lam * x`, `x > 0`, lies in a cell, then the union of the cells is an invariant set of the
frozen ray criterion for the identity embedding of `ℚ⟮lam⟯`. No sign condition on `lam` is
needed.
-/

namespace D5.S3.Quantum.AURICOmega.Subdivision.MirrorDiscCover

open IntermediateField Complex Metric
open D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress
open D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc

/-- Real core of the inversion bound. -/
private theorem inv_real (p q x y r : ℝ) (h : (x - p) ^ 2 + (y - q) ^ 2 ≤ r ^ 2)
    (hN : 0 ≤ p ^ 2 + q ^ 2 - r ^ 2) :
    ((p ^ 2 + q ^ 2 - r ^ 2) - (p * x + q * y)) ^ 2 + (p * y - q * x) ^ 2
      ≤ (r * Real.sqrt (x ^ 2 + y ^ 2)) ^ 2 := by
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.mpr h) hN]

/-- **P, pointwise inversion bound.** If `ϱ < ‖w‖` and `‖u - w‖ ≤ ϱ`, then `u⁻¹` lies in the
closed disc about `conj w / N` of radius `ϱ / N`, `N = ‖w‖ ^ 2 - ϱ ^ 2`. -/
private theorem inv_bound {w u : ℂ} {ϱ : ℝ} (hϱ : ϱ < ‖w‖) (hu : ‖u - w‖ ≤ ϱ) :
    ‖u⁻¹ - (starRingEnd ℂ) w / ((‖w‖ ^ 2 - ϱ ^ 2 : ℝ) : ℂ)‖ ≤ ϱ / (‖w‖ ^ 2 - ϱ ^ 2) := by
  have h0 : 0 ≤ ϱ := (norm_nonneg _).trans hu
  have hN : 0 < ‖w‖ ^ 2 - ϱ ^ 2 := by nlinarith
  have hu0 : 0 < ‖u‖ := by
    have := norm_sub_norm_le w u
    rw [norm_sub_rev] at this
    linarith
  have hune : u ≠ 0 := norm_pos_iff.mp hu0
  have hw : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hNc : ((‖w‖ ^ 2 - ϱ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have e : u⁻¹ - (starRingEnd ℂ) w / ((‖w‖ ^ 2 - ϱ ^ 2 : ℝ) : ℂ)
      = (((‖w‖ ^ 2 - ϱ ^ 2 : ℝ) : ℂ) - (starRingEnd ℂ) w * u)
        / (((‖w‖ ^ 2 - ϱ ^ 2 : ℝ) : ℂ) * u) := by
    field_simp
  have key : ‖((‖w‖ ^ 2 - ϱ ^ 2 : ℝ) : ℂ) - (starRingEnd ℂ) w * u‖ ≤ ϱ * ‖u‖ := by
    have hsq : ‖((‖w‖ ^ 2 - ϱ ^ 2 : ℝ) : ℂ) - (starRingEnd ℂ) w * u‖ ^ 2
        = ((w.re ^ 2 + w.im ^ 2 - ϱ ^ 2) - (w.re * u.re + w.im * u.im)) ^ 2
          + (w.re * u.im - w.im * u.re) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
      rw [hw]; ring
    have hun : ‖u‖ = Real.sqrt (u.re ^ 2 + u.im ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg u), Complex.sq_norm, Complex.normSq_apply]
      congr 1; ring
    have hd : (u.re - w.re) ^ 2 + (u.im - w.im) ^ 2 ≤ ϱ ^ 2 := by
      have h2 : ‖u - w‖ ^ 2 ≤ ϱ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hu 2
      rw [Complex.sq_norm, Complex.normSq_apply] at h2
      simp at h2; nlinarith
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
    rw [hsq, hun]
    exact inv_real w.re w.im u.re u.im ϱ hd (by rw [← hw]; exact hN.le)
  rw [e, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hN,
    div_le_div_iff₀ (by positivity) hN]
  nlinarith

/-- **Involution.** Inversion maps the disc about `conj w / N` of radius `ϱ / N` back into
`closedBall w ϱ`. -/
private theorem inv_bound_rev {w v : ℂ} {ϱ : ℝ} (hϱ : ϱ < ‖w‖) (h0 : 0 ≤ ϱ)
    (hv : ‖v - (starRingEnd ℂ) w / ((‖w‖ ^ 2 - ϱ ^ 2 : ℝ) : ℂ)‖ ≤ ϱ / (‖w‖ ^ 2 - ϱ ^ 2)) :
    ‖v⁻¹ - w‖ ≤ ϱ := by
  have hN : 0 < ‖w‖ ^ 2 - ϱ ^ 2 := by nlinarith
  have hw' : ‖(starRingEnd ℂ) w / ((‖w‖ ^ 2 - ϱ ^ 2 : ℝ) : ℂ)‖ = ‖w‖ / (‖w‖ ^ 2 - ϱ ^ 2) := by
    rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hN]
  have hlt : ϱ / (‖w‖ ^ 2 - ϱ ^ 2) < ‖(starRingEnd ℂ) w / ((‖w‖ ^ 2 - ϱ ^ 2 : ℝ) : ℂ)‖ := by
    rw [hw']; exact div_lt_div_of_pos_right hϱ hN
  have H := inv_bound hlt hv
  have hN' : ‖(starRingEnd ℂ) w / ((‖w‖ ^ 2 - ϱ ^ 2 : ℝ) : ℂ)‖ ^ 2
      - (ϱ / (‖w‖ ^ 2 - ϱ ^ 2)) ^ 2 = 1 / (‖w‖ ^ 2 - ϱ ^ 2) := by
    rw [hw']; field_simp
  have hNc : ((‖w‖ ^ 2 - ϱ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have e1 : (starRingEnd ℂ) ((starRingEnd ℂ) w / ((‖w‖ ^ 2 - ϱ ^ 2 : ℝ) : ℂ))
      / ((1 / (‖w‖ ^ 2 - ϱ ^ 2) : ℝ) : ℂ) = w := by
    rw [map_div₀, Complex.conj_conj, Complex.conj_ofReal]
    push_cast at hNc ⊢
    field_simp
  have e2 : ϱ / (‖w‖ ^ 2 - ϱ ^ 2) / (1 / (‖w‖ ^ 2 - ϱ ^ 2)) = ϱ := by
    field_simp
  rw [hN', e1, e2] at H
  exact H

/-- **Inversion of a closed disc.** For `|ϱ| < ‖w‖`, inversion `u ↦ u⁻¹` maps `closedBall w ϱ`
onto the closed disc about `conj w / (‖w‖ ^ 2 - ϱ ^ 2)` of radius `ϱ / (‖w‖ ^ 2 - ϱ ^ 2)`. -/
theorem image_inv_closedBall {w : ℂ} {ϱ : ℝ} (hϱ : |ϱ| < ‖w‖) :
    (fun u : ℂ => u⁻¹) '' closedBall w ϱ =
      closedBall ((starRingEnd ℂ) w / ((‖w‖ ^ 2 - ϱ ^ 2 : ℝ) : ℂ)) (ϱ / (‖w‖ ^ 2 - ϱ ^ 2)) := by
  have hlt : ϱ < ‖w‖ := lt_of_le_of_lt (le_abs_self ϱ) hϱ
  have hN : 0 < ‖w‖ ^ 2 - ϱ ^ 2 := by
    have := pow_lt_pow_left₀ hϱ (abs_nonneg ϱ) two_ne_zero
    rw [sq_abs] at this
    linarith
  ext v
  simp only [Set.mem_image, mem_closedBall, dist_eq_norm]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact inv_bound hlt hu
  · intro hv
    have h0 : 0 ≤ ϱ := by
      have : 0 ≤ ϱ / (‖w‖ ^ 2 - ϱ ^ 2) := (norm_nonneg _).trans hv
      by_contra hneg
      push Not at hneg
      have : ϱ / (‖w‖ ^ 2 - ϱ ^ 2) < 0 := div_neg_of_neg_of_pos hneg hN
      linarith
    exact ⟨v⁻¹, inv_bound_rev hlt h0 hv, inv_inv v⟩

/-- **Containment criterion for `s ↦ 2 / (s + 1)`.** For `0 ≤ ϱ < ‖z + 1‖`, the map
`s ↦ 2 / (s + 1)` sends `closedBall z ϱ` into `closedBall m R` exactly when
`‖2 * conj (z + 1) - m * N‖ + 2 * ϱ ≤ R * N`, `N = ‖z + 1‖ ^ 2 - ϱ ^ 2`. -/
theorem two_div_add_one_closedBall_subset_iff {z m : ℂ} {ϱ R : ℝ} (h0 : 0 ≤ ϱ)
    (hϱ : ϱ < ‖z + 1‖) :
    (∀ s : ℂ, ‖s - z‖ ≤ ϱ → ‖2 / (s + 1) - m‖ ≤ R) ↔
      ‖2 * (starRingEnd ℂ) (z + 1) - m * ((‖z + 1‖ ^ 2 - ϱ ^ 2 : ℝ) : ℂ)‖ + 2 * ϱ
        ≤ R * (‖z + 1‖ ^ 2 - ϱ ^ 2) := by
  have himg := image_inv_closedBall (w := z + 1) (by rwa [abs_of_nonneg h0])
  set w := z + 1 with hwdef
  set N := ‖w‖ ^ 2 - ϱ ^ 2 with hNdef
  have hN : 0 < N := by nlinarith
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  set c0 : ℂ := 2 * (starRingEnd ℂ) w / (N : ℂ) with hc0
  have hR : ‖2 * (starRingEnd ℂ) w - m * (N : ℂ)‖ + 2 * ϱ ≤ R * N ↔
      ‖c0 - m‖ + 2 * ϱ / N ≤ R := by
    have e : 2 * (starRingEnd ℂ) w - m * (N : ℂ) = (N : ℂ) * (c0 - m) := by
      rw [hc0]; field_simp
    rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hN]
    have e2 : R * N - (N * ‖c0 - m‖ + 2 * ϱ) = N * (R - (‖c0 - m‖ + 2 * ϱ / N)) := by
      field_simp
    constructor
    · intro h
      have : 0 ≤ N * (R - (‖c0 - m‖ + 2 * ϱ / N)) := by rw [← e2]; linarith
      have := (mul_nonneg_iff_of_pos_left hN).mp this
      linarith
    · intro h
      have : 0 ≤ N * (R - (‖c0 - m‖ + 2 * ϱ / N)) := mul_nonneg hN.le (by linarith)
      rw [← e2] at this
      linarith
  rw [hR]
  constructor
  · intro H
    obtain ⟨e, he1, hce⟩ : ∃ e : ℂ, ‖e‖ = 1 ∧ c0 - m = (‖c0 - m‖ : ℂ) * e := by
      by_cases hcm : c0 - m = 0
      · exact ⟨1, norm_one, by rw [hcm]; simp⟩
      · have hn : (‖c0 - m‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hcm
        refine ⟨(c0 - m) / (‖c0 - m‖ : ℂ), ?_, ?_⟩
        · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm,
            div_self (norm_ne_zero_iff.mpr hcm)]
        · field_simp
    set v : ℂ := c0 + ((2 * ϱ / N : ℝ) : ℂ) * e with hv
    have hvm : ‖v - m‖ = ‖c0 - m‖ + 2 * ϱ / N := by
      have : v - m = ((‖c0 - m‖ + 2 * ϱ / N : ℝ) : ℂ) * e := by
        rw [hv]; push_cast; linear_combination hce
      rw [this, norm_mul, he1, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity)]
    have hv2 : ‖v / 2 - (starRingEnd ℂ) w / ((‖w‖ ^ 2 - ϱ ^ 2 : ℝ) : ℂ)‖
        ≤ ϱ / (‖w‖ ^ 2 - ϱ ^ 2) := by
      have : v / 2 - (starRingEnd ℂ) w / ((‖w‖ ^ 2 - ϱ ^ 2 : ℝ) : ℂ)
          = ((ϱ / N : ℝ) : ℂ) * e := by
        rw [hv, hc0, ← hNdef]; push_cast; ring
      rw [this, norm_mul, he1, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity)]
    have hmem : v / 2 ∈ closedBall ((starRingEnd ℂ) w / ((‖w‖ ^ 2 - ϱ ^ 2 : ℝ) : ℂ))
        (ϱ / (‖w‖ ^ 2 - ϱ ^ 2)) := by
      rw [mem_closedBall, dist_eq_norm]; exact hv2
    rw [← himg] at hmem
    obtain ⟨u, hu, hu'⟩ := hmem
    rw [mem_closedBall, dist_eq_norm] at hu
    have hs : ‖(u - 1) - z‖ ≤ ϱ := by
      rw [show u - 1 - z = u - w by rw [hwdef]; ring]; exact hu
    have := H _ hs
    rw [show u - 1 + 1 = u by ring, div_eq_mul_inv,
      show u⁻¹ = v / 2 from hu', show 2 * (v / 2) = v by ring] at this
    linarith
  · intro hineq s hs
    have hu : ‖(s + 1) - w‖ ≤ ϱ := by
      rw [show s + 1 - w = s - z by rw [hwdef]; ring]; exact hs
    have hP : (s + 1)⁻¹ ∈ closedBall ((starRingEnd ℂ) w / ((‖w‖ ^ 2 - ϱ ^ 2 : ℝ) : ℂ))
        (ϱ / (‖w‖ ^ 2 - ϱ ^ 2)) := by
      rw [← himg]; exact ⟨s + 1, by rw [mem_closedBall, dist_eq_norm]; exact hu, rfl⟩
    rw [mem_closedBall, dist_eq_norm, ← hNdef] at hP
    have e : 2 / (s + 1) - m
        = 2 * ((s + 1)⁻¹ - (starRingEnd ℂ) w / (N : ℂ)) + (c0 - m) := by
      rw [hc0]; ring
    rw [e]
    calc ‖2 * ((s + 1)⁻¹ - (starRingEnd ℂ) w / (N : ℂ)) + (c0 - m)‖
        ≤ ‖2 * ((s + 1)⁻¹ - (starRingEnd ℂ) w / (N : ℂ))‖ + ‖c0 - m‖ := norm_add_le _ _
      _ = 2 * ‖(s + 1)⁻¹ - (starRingEnd ℂ) w / (N : ℂ)‖ + ‖c0 - m‖ := by
        rw [norm_mul]; norm_num
      _ ≤ 2 * (ϱ / N) + ‖c0 - m‖ := by linarith
      _ ≤ R := by linarith [show 2 * (ϱ / N) = 2 * ϱ / N by ring]

/-- **Ray criterion for a disc.** For `y ≠ 0`, the open ray `y * x`, `x > 0` real, misses
`closedBall z ϱ` exactly when `Re (conj y * z) ≤ 0` and `ϱ ≤ ‖z‖`, or
`ϱ * ‖y‖ < |Im (conj y * z)|`. -/
theorem forall_pos_lt_norm_mul_sub_iff {y : ℂ} (hy : y ≠ 0) (z : ℂ) (ϱ : ℝ) :
    (∀ x : ℝ, 0 < x → ϱ < ‖y * (x : ℂ) - z‖) ↔
      (((starRingEnd ℂ) y * z).re ≤ 0 ∧ ϱ ≤ ‖z‖) ∨
        ϱ * ‖y‖ < |((starRingEnd ℂ) y * z).im| := by
  set P := (starRingEnd ℂ) y * z with hP
  have hy0 : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have key : ∀ x : ℝ, ‖y‖ * ‖y * (x : ℂ) - z‖ = ‖((‖y‖ ^ 2 * x : ℝ) : ℂ) - P‖ := by
    intro x
    calc ‖y‖ * ‖y * (x : ℂ) - z‖ = ‖(starRingEnd ℂ) y * (y * (x : ℂ) - z)‖ := by
          rw [norm_mul, Complex.norm_conj]
      _ = ‖((‖y‖ ^ 2 * x : ℝ) : ℂ) - P‖ := by
          congr 1
          rw [hP]
          apply Complex.ext <;> simp [Complex.sq_norm, Complex.normSq_apply] <;> ring
  have imP : ∀ x : ℝ, |P.im| ≤ ‖((‖y‖ ^ 2 * x : ℝ) : ℂ) - P‖ := by
    intro x
    have := Complex.abs_im_le_norm (((‖y‖ ^ 2 * x : ℝ) : ℂ) - P)
    simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg] at this
    exact this
  constructor
  · intro H
    by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2⟩ := hcon
    have hre : P.re ≤ 0 := by
      by_contra hpos
      push Not at hpos
      have hx : 0 < P.re / ‖y‖ ^ 2 := by positivity
      have hlt := H _ hx
      have k := key (P.re / ‖y‖ ^ 2)
      have e1 : ‖y‖ ^ 2 * (P.re / ‖y‖ ^ 2) = P.re := by field_simp
      have e2 : ‖((P.re : ℝ) : ℂ) - P‖ = |P.im| := by
        rw [show ((P.re : ℝ) : ℂ) - P = ((-P.im : ℝ) : ℂ) * Complex.I by
          apply Complex.ext <;> simp]
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_neg]
      rw [e1, e2] at k
      nlinarith
    have hz := h1 hre
    have hx : 0 < (ϱ - ‖z‖) / ‖y‖ := div_pos (by linarith) hy0
    have hlt := H _ hx
    have hle : ‖y * (((ϱ - ‖z‖) / ‖y‖ : ℝ) : ℂ) - z‖ ≤ ϱ := by
      calc ‖y * (((ϱ - ‖z‖) / ‖y‖ : ℝ) : ℂ) - z‖
          ≤ ‖y * (((ϱ - ‖z‖) / ‖y‖ : ℝ) : ℂ)‖ + ‖z‖ := norm_sub_le _ _
        _ = ϱ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx]
          field_simp; ring
    linarith
  · rintro (⟨hre, hz⟩ | him) x hx
    · have h1 : ‖y * (x : ℂ) - z‖ ^ 2 = (y.re * x - z.re) ^ 2 + (y.im * x - z.im) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
      have h2 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      have h3 : P.re = y.re * z.re + y.im * z.im := by rw [hP]; simp
      have hyn : 0 < y.re ^ 2 + y.im ^ 2 := by
        have : 0 < ‖y‖ ^ 2 := by positivity
        rw [Complex.sq_norm, Complex.normSq_apply] at this; nlinarith
      have hsq : ‖z‖ ^ 2 < ‖y * (x : ℂ) - z‖ ^ 2 := by
        rw [h1, h2]
        nlinarith [mul_pos (mul_pos hx hx) hyn, mul_nonneg hx.le (neg_nonneg.mpr hre)]
      have := lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq
      linarith
    · have k := key x
      have i := imP x
      have : ‖y‖ * ϱ < ‖y‖ * ‖y * (x : ℂ) - z‖ := by linarith
      exact lt_of_mul_lt_mul_left this hy0.le

/-- **Disc-cover criterion.** Let cell `a` be the set of `t ∈ ℚ⟮lam⟯` with `t ∈ J a` and
`‖σ t - z a i‖ ≤ ϱ a i` for every `i`. Suppose `1` and `2` lie in cells; every point `t` of a cell
`a` has a cell `b` with `(lam)⁻¹ * t + 2 ∈ J b` and, for every `i`, a disc `j` of cell `a` whose
image under `s ↦ (σ lam)⁻¹ * s + 2` lies in disc `i` of cell `b`; likewise for `2 / (t + 1)` with
the inequality of `two_div_add_one_closedBall_subset_iff`; and no point `lam * x`, `x > 0`
rational, lies in a cell. Then a rational `q` reaches `1` or `2` under `mirrorStep lam` exactly
when `q = 1` or `4 * (-2) ^ k * (q - 1) = q + 2` for some `k`. -/
theorem mirrorStep_hits_iff_of_discCover {lam : ℝ} (σ : ℚ⟮lam⟯ →+* ℂ) {α ι : Type*}
    (J : α → Set ℚ⟮lam⟯) (z : α → ι → ℂ) (ϱ : α → ι → ℝ)
    (h1 : ∃ a, (1 : ℚ⟮lam⟯) ∈ J a ∧ ∀ i, ‖1 - z a i‖ ≤ ϱ a i)
    (h2 : ∃ a, (2 : ℚ⟮lam⟯) ∈ J a ∧ ∀ i, ‖2 - z a i‖ ≤ ϱ a i)
    (hh : ∀ a, ∀ t ∈ J a, (∀ i, ‖σ t - z a i‖ ≤ ϱ a i) →
      ∃ b, (AdjoinSimple.gen ℚ lam)⁻¹ * t + 2 ∈ J b ∧ ∀ i, ∃ j,
        ‖(σ (AdjoinSimple.gen ℚ lam))⁻¹ * z a j + 2 - z b i‖
          + ‖(σ (AdjoinSimple.gen ℚ lam))⁻¹‖ * ϱ a j ≤ ϱ b i)
    (hc : ∀ a, ∀ t ∈ J a, (∀ i, ‖σ t - z a i‖ ≤ ϱ a i) →
      ∃ b, 2 / (t + 1) ∈ J b ∧ ∀ i, ∃ j, ϱ a j < ‖z a j + 1‖ ∧
        ‖2 * (starRingEnd ℂ) (z a j + 1)
            - z b i * ((‖z a j + 1‖ ^ 2 - ϱ a j ^ 2 : ℝ) : ℂ)‖ + 2 * ϱ a j
          ≤ ϱ b i * (‖z a j + 1‖ ^ 2 - ϱ a j ^ 2))
    (hray : ∀ a, ∀ x : ℚ, 0 < x → AdjoinSimple.gen ℚ lam * (x : ℚ⟮lam⟯) ∈ J a →
      ∃ j, ϱ a j < ‖σ (AdjoinSimple.gen ℚ lam) * (x : ℂ) - z a j‖)
    (q : ℚ) :
    (∃ n : ℕ, (mirrorStep lam)^[n] (q : ℝ) = 1 ∨ (mirrorStep lam)^[n] (q : ℝ) = 2) ↔
      q = 1 ∨ ∃ k : ℕ, 4 * (-2) ^ k * (q - 1) = q + 2 := by
  let U' : Set ℚ⟮lam⟯ := {t | ∃ a, t ∈ J a ∧ ∀ i, ‖σ t - z a i‖ ≤ ϱ a i}
  refine mirrorStep_hits_iff_of_ray (RingHom.id ℚ⟮lam⟯) (U := U') ?_ ?_ ?_ ?_ ?_ q
  · obtain ⟨a, ha, hs⟩ := h1
    exact ⟨a, ha, by rw [map_one]; exact hs⟩
  · obtain ⟨a, ha, hs⟩ := h2
    exact ⟨a, ha, by rw [map_ofNat]; exact hs⟩
  · rintro t ⟨a, ha, hs⟩
    obtain ⟨b, hb, hb'⟩ := hh a t ha hs
    refine ⟨b, hb, fun i => ?_⟩
    obtain ⟨j, hj⟩ := hb' i
    set y := σ (AdjoinSimple.gen ℚ lam)
    rw [RingHom.id_apply, map_add, map_mul, map_inv₀, map_ofNat]
    have e : y⁻¹ * σ t + 2 - z b i = y⁻¹ * (σ t - z a j) + (y⁻¹ * z a j + 2 - z b i) := by
      ring
    rw [e]
    calc ‖y⁻¹ * (σ t - z a j) + (y⁻¹ * z a j + 2 - z b i)‖
        ≤ ‖y⁻¹‖ * ‖σ t - z a j‖ + ‖y⁻¹ * z a j + 2 - z b i‖ := by
          rw [← norm_mul]; exact norm_add_le _ _
      _ ≤ ‖y⁻¹‖ * ϱ a j + ‖y⁻¹ * z a j + 2 - z b i‖ := by
          gcongr; exact hs j
      _ ≤ ϱ b i := by linarith
  · rintro t ⟨a, ha, hs⟩
    obtain ⟨b, hb, hb'⟩ := hc a t ha hs
    refine ⟨b, hb, fun i => ?_⟩
    obtain ⟨j, hlt, hj⟩ := hb' i
    have h0 : 0 ≤ ϱ a j := (norm_nonneg _).trans (hs j)
    rw [map_div₀, map_add, map_one, map_ofNat]
    exact (two_div_add_one_closedBall_subset_iff h0 hlt).mpr hj (σ t) (hs j)
  · rintro x hx ⟨a, ha, hs⟩
    obtain ⟨j, hj⟩ := hray a x hx ha
    have := hs j
    rw [RingHom.id_apply, map_mul, map_ratCast] at this
    linarith

end D5.S3.Quantum.AURICOmega.Subdivision.MirrorDiscCover
