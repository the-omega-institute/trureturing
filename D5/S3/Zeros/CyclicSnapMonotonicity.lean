/- GID: D5/S3/Zeros/CyclicSnapMonotonicity
   generality: I
   mirror-B: D5/B/S3/Zeros/CyclicSnapMonotonicity
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: The cyclic-snap per-update convergence factor strictly increases for every vertex count N ≥ 3. -/

import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NthRewrite
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace CyclicSnapMonotonicity

noncomputable section
open Complex Real Set
open scoped ComplexConjugate BigOperators

private def unitAt (t : ℝ) : ℂ := Complex.exp (t * I)

private def shifted (r t : ℝ) : ℂ := 2 * unitAt t - r

private def psi (r t : ℝ) : ℝ := (shifted r t).arg

private theorem unitAt_re (t : ℝ) : (unitAt t).re = Real.cos t := by
  simp [unitAt, Complex.exp_re, Complex.mul_re, Complex.mul_im]

private theorem unitAt_im (t : ℝ) : (unitAt t).im = Real.sin t := by
  simp [unitAt, Complex.exp_im, Complex.mul_re, Complex.mul_im]

private theorem unitAt_norm (t : ℝ) : ‖unitAt t‖ = 1 := Complex.norm_exp_ofReal_mul_I t

@[simp] private theorem shifted_re (r t : ℝ) : (shifted r t).re = 2 * Real.cos t - r := by
  simp [shifted, Complex.mul_re, unitAt_re]

@[simp] private theorem shifted_im (r t : ℝ) : (shifted r t).im = 2 * Real.sin t := by
  simp [shifted, Complex.mul_im, unitAt_im]

private theorem shifted_ne {r : ℝ} (hr : 0 ≤ r) (hr' : r < 2) (t : ℝ) : shifted r t ≠ 0 := by
  intro h
  have he : 2 * unitAt t = (r : ℂ) := sub_eq_zero.mp h
  have hn := congrArg (fun w : ℂ => ‖w‖) he
  rw [norm_mul, unitAt_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg hr] at hn
  norm_num at hn
  linarith

private theorem psi_mem (r : ℝ) {t : ℝ} (ht : t ∈ Icc 0 π) : psi r t ∈ Icc 0 π := by
  refine ⟨Complex.arg_nonneg_iff.mpr ?_, Complex.arg_le_pi _⟩
  rw [shifted_im]
  exact mul_nonneg (by norm_num) (Real.sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2)

private theorem psi_zero {r : ℝ} (hr : r < 2) : psi r 0 = 0 := by
  apply Complex.arg_eq_zero_iff.mpr
  constructor <;> simp
  linarith

private theorem psi_pi {r : ℝ} (hr : 0 ≤ r) : psi r π = π := by
  apply Complex.arg_eq_pi_iff.mpr
  constructor <;> simp
  linarith

private theorem continuousOn_psi {r : ℝ} (hr : 0 ≤ r) (hb : r < 2) :
    ContinuousOn (psi r) (Icc 0 π) := by
  have hs : Continuous (shifted r) := by unfold shifted unitAt; fun_prop
  refine (((Complex.continuous_re.comp hs).continuousOn.div hs.norm.continuousOn ?_).arccos).congr ?_
  · exact fun t _ => norm_ne_zero_iff.mpr (shifted_ne hr hb t)
  · exact fun t ht => Complex.arg_of_im_nonneg_of_ne_zero
      (Complex.arg_nonneg_iff.mp (psi_mem r ht).1) (shifted_ne hr hb t)

private theorem shifted_cross (r a b : ℝ) :
    (conj (shifted r a) * shifted r b).im =
      4 * Real.sin ((b - a) / 2) *
        (2 * Real.cos ((b - a) / 2) - r * Real.cos ((a + b) / 2)) := by
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, shifted_re, shifted_im]
  have h1 : Real.sin (b - a) =
      2 * Real.sin ((b - a) / 2) * Real.cos ((b - a) / 2) := by
    rw [← Real.sin_two_mul]
    congr 1
    ring
  have h2 : Real.sin b - Real.sin a =
      2 * Real.sin ((b - a) / 2) * Real.cos ((a + b) / 2) := by
    have ha : (a + b) / 2 - (b - a) / 2 = a := by ring
    have hb : (a + b) / 2 + (b - a) / 2 = b := by ring
    nth_rw 1 [← ha, ← hb]
    rw [Real.sin_add, Real.sin_sub]
    ring
  calc
    _ = 4 * Real.sin (b - a) - 2 * r * (Real.sin b - Real.sin a) := by
      rw [Real.sin_sub]
      ring
    _ = _ := by rw [h1, h2]; ring

private theorem psi_strict {r : ℝ} (hr : 0 ≤ r) (hr' : r < 2) :
    StrictMonoOn (psi r) (Icc 0 π) := by
  intro a ha b hb hab
  by_cases he : a = 0 ∧ b = π
  · rw [he.1, he.2, psi_zero hr', psi_pi hr]
    exact Real.pi_pos
  have hdiff : b - a < π := by
    rcases lt_or_eq_of_le ha.1 with h | h
    · linarith [hb.2]
    · have h' : b ≠ π := fun e => he ⟨h.symm, e⟩
      linarith [lt_of_le_of_ne hb.2 h']
  have hc : 0 < Real.cos ((b - a) / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hc' : Real.cos ((a + b) / 2) ≤ Real.cos ((b - a) / 2) :=
    Real.strictAntiOn_cos.antitoneOn
      ⟨by linarith, by linarith [hb.2, ha.1]⟩
      ⟨by linarith [ha.1, hb.1], by linarith [ha.2, hb.2]⟩ (by linarith [ha.1])
  have hcross : 0 < (conj (shifted r a) * shifted r b).im := by
    rw [shifted_cross]
    have hsin := Real.sin_pos_of_pos_of_lt_pi (x := (b - a) / 2)
      (by linarith) (by linarith [Real.pi_pos])
    have hmul := mul_le_mul_of_nonneg_left hc' hr
    have hlt := mul_lt_mul_of_pos_right hr' hc
    have : 0 < 2 * Real.cos ((b - a) / 2) - r * Real.cos ((a + b) / 2) := by linarith
    positivity
  have harg : (conj (shifted r a) * shifted r b).im =
      (‖shifted r a‖ * ‖shifted r b‖) * Real.sin (psi r b - psi r a) := by
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Real.sin_sub, psi]
    rw [← Complex.norm_mul_cos_arg (shifted r a), ← Complex.norm_mul_sin_arg (shifted r b),
      ← Complex.norm_mul_sin_arg (shifted r a), ← Complex.norm_mul_cos_arg (shifted r b)]
    ring
  by_contra! h
  have hs : Real.sin (psi r b - psi r a) ≤ 0 := Real.sin_nonpos_of_nonpos_of_neg_pi_le
    (by linarith) (by linarith [(psi_mem r hb).1, (psi_mem r ha).2])
  rw [harg] at hcross
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity) hs)) hcross

private def polarPoint (r t : ℝ) : ℂ := r * unitAt t

private theorem norm_polarPoint {r : ℝ} (hr : 0 ≤ r) (t : ℝ) : ‖polarPoint r t‖ = r := by
  rw [polarPoint, norm_mul, unitAt_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg hr]

private theorem unitAt_add (s t : ℝ) : unitAt (s + t) = unitAt s * unitAt t := by
  simp [unitAt, add_mul, Complex.exp_add]

private theorem unitAt_pow (t : ℝ) (n : ℕ) : unitAt t ^ n = unitAt ((n : ℝ) * t) := by
  rw [unitAt, unitAt, ← Complex.exp_nat_mul]
  push_cast
  ring_nf

private theorem unitAt_conj (t : ℝ) : conj (unitAt t) = unitAt (-t) := by
  rw [unitAt, unitAt, ← Complex.exp_conj]
  simp

private theorem unitAt_zero : unitAt 0 = 1 := by simp [unitAt]

private theorem unitAt_nonzero (t : ℝ) : unitAt t ≠ 0 := Complex.exp_ne_zero _

private theorem rotated (r t : ℝ) :
    (2 - polarPoint r t) * unitAt (-t) = conj (shifted r t) := by
  simp only [shifted, map_sub, map_mul, map_ofNat, Complex.conj_ofReal, unitAt_conj, polarPoint]
  have h : unitAt t * unitAt (-t) = 1 := by rw [← unitAt_add, add_neg_cancel, unitAt_zero]
  rw [sub_mul, mul_assoc, h, mul_one]

private theorem norm_shifted_sq (r t : ℝ) :
    ‖shifted r t‖ ^ 2 = 4 + r ^ 2 - 4 * r * Real.cos t := by
  rw [Complex.sq_norm, Complex.normSq_apply, shifted_re, shifted_im]
  nlinarith [Real.sin_sq_add_cos_sq t]

private def cosineAt (m : ℕ) (r : ℝ) : ℝ := (4 + r ^ 2 - r ^ (2 * m)) / (4 * r)

private def theta (m : ℕ) (r : ℝ) : ℝ := Real.arccos (cosineAt m r)

private def phase (n : ℕ) (r : ℝ) : ℝ := (n : ℝ) * theta (n + 1) r + psi r (theta (n + 1) r)

private theorem theta_mem (m : ℕ) (r : ℝ) : theta m r ∈ Icc 0 π :=
  ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩

private theorem theta_one (m : ℕ) : theta m 1 = 0 := by norm_num [theta, cosineAt]

private theorem phase_one (n : ℕ) : phase n 1 = 0 := by simp [phase, theta_one, psi_zero (by norm_num : (1 : ℝ) < 2)]

private theorem phase_continuous (n : ℕ) {b : ℝ} (hb : b < 2) :
    ContinuousOn (phase n) (Icc 1 b) := by
  have htheta : ContinuousOn (theta (n + 1)) (Icc 1 b) := by
    unfold theta cosineAt
    apply ContinuousOn.arccos
    refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
    intro r hr
    have : 0 < r := lt_of_lt_of_le zero_lt_one hr.1
    positivity
  have hshift : ContinuousOn (fun r => shifted r (theta (n + 1) r)) (Icc 1 b) := by
    unfold shifted unitAt
    fun_prop
  have hre := (Complex.continuous_re.comp_continuousOn hshift)
  have harg : ContinuousOn (fun r => psi r (theta (n + 1) r)) (Icc 1 b) :=
    ((hre.div hshift.norm (fun r hr =>
        norm_ne_zero_iff.mpr (shifted_ne (zero_le_one.trans hr.1) (hr.2.trans_lt hb) _))).arccos).congr
      (fun r hr => Complex.arg_of_im_nonneg_of_ne_zero
        (Complex.arg_nonneg_iff.mp (psi_mem r (theta_mem _ _)).1)
        (shifted_ne (zero_le_one.trans hr.1) (hr.2.trans_lt hb) _))
  exact (continuousOn_const.mul htheta).add harg

private theorem cosineAt_lt_one {r : ℝ} (hr : 1 < r) {m : ℕ} (hm : 1 ≤ m) :
    cosineAt m r < 1 := by
  have hp := pow_le_pow_right₀ hr.le (show 2 ≤ 2 * m by omega)
  unfold cosineAt
  apply (div_lt_iff₀ (by positivity : 0 < 4 * r)).mpr
  nlinarith

private theorem norm_shifted_eq_pow {r t : ℝ} (hr : 0 ≤ r) {m : ℕ}
    (ht : Real.cos t = cosineAt m r) (hr' : r ≠ 0) :
    ‖shifted r t‖ = r ^ m := by
  have hc : 4 * r * Real.cos t = 4 + r ^ 2 - r ^ (2 * m) := by
    rw [ht, cosineAt, mul_comm (4 * r), div_mul_cancel₀ _ (by positivity : 4 * r ≠ 0)]
  have he : ‖shifted r t‖ ^ 2 = (r ^ m) ^ 2 := by
    rw [norm_shifted_sq, hc, ← pow_mul, mul_comm m 2]
    ring
  have hprod : 0 ≤ ‖shifted r t‖ * r ^ m := by positivity
  nlinarith [norm_nonneg (shifted r t), pow_nonneg hr m, sq_nonneg (‖shifted r t‖ - r ^ m)]

private theorem cos_eq_of_norm_shifted {r t : ℝ} (hr : 0 < r) {m : ℕ}
    (ht : ‖shifted r t‖ = r ^ m) : Real.cos t = cosineAt m r := by
  have he := norm_shifted_sq r t
  rw [ht, ← pow_mul, mul_comm m 2] at he
  unfold cosineAt
  apply (eq_div_iff (by positivity : 4 * r ≠ 0)).mpr
  linarith

private theorem root_iff_unitAt {r t : ℝ} (hr : 0 < r) (n : ℕ)
    (hmod : ‖shifted r t‖ = r ^ (n + 1)) :
    (polarPoint r t) ^ (n + 1) = 2 - polarPoint r t ↔
      unitAt ((n : ℝ) * t + psi r t) = 1 := by
  have hc := congrArg (fun z : ℂ => conj z) (Complex.norm_mul_exp_arg_mul_I (shifted r t))
  change conj ((‖shifted r t‖ : ℂ) * unitAt (psi r t)) = conj (shifted r t) at hc
  rw [map_mul, Complex.conj_ofReal, unitAt_conj] at hc
  have he : (polarPoint r t) ^ (n + 1) * unitAt (-t) * unitAt (psi r t) =
      (r : ℂ) ^ (n + 1) * unitAt ((n : ℝ) * t + psi r t) := by
    rw [polarPoint, mul_pow, unitAt_pow, mul_assoc ((r : ℂ) ^ (n + 1)),
      mul_assoc ((r : ℂ) ^ (n + 1)), ← unitAt_add, ← unitAt_add]
    congr 2
    push_cast
    ring
  have hf : (2 - polarPoint r t) * unitAt (-t) * unitAt (psi r t) = (r : ℂ) ^ (n + 1) := by
    rw [rotated, ← hc, hmod, Complex.ofReal_pow, mul_assoc, ← unitAt_add,
      neg_add_cancel, unitAt_zero, mul_one]
  constructor
  · intro hz
    have heq : (r : ℂ) ^ (n + 1) * unitAt ((n : ℝ) * t + psi r t) =
        (r : ℂ) ^ (n + 1) * 1 := by rw [← he, hz, hf, mul_one]
    exact mul_left_cancel₀ (pow_ne_zero _ (by exact_mod_cast hr.ne')) heq
  · intro h
    rw [h, mul_one, ← hf] at he
    exact mul_right_cancel₀ (unitAt_nonzero _) (mul_right_cancel₀ (unitAt_nonzero _) he)

private theorem radial_cross {n : ℕ} (hn : 2 ≤ n) {b : ℝ} (hb1 : 1 < b) (hb2 : b < 2)
    (hphase : 2 * π < phase n b) :
    ∃ w : ℂ, w ≠ 1 ∧ w ^ (n + 1) = 2 - w ∧ ‖w‖ < b := by
  obtain ⟨r, hr, he⟩ := intermediate_value_Icc hb1.le (phase_continuous n hb2)
    (show 2 * π ∈ Icc (phase n 1) (phase n b) from
      ⟨by rw [phase_one]; positivity, hphase.le⟩)
  have hr1 : 1 < r := lt_of_le_of_ne hr.1 (fun h => by
    rw [← h, phase_one] at he
    linarith [Real.pi_pos])
  have hrb : r < b := lt_of_le_of_ne hr.2 (fun h => by
    rw [← h, he] at hphase
    exact lt_irrefl _ hphase)
  have hlt : theta (n + 1) r < π := by
    apply lt_of_le_of_ne (theta_mem _ _).2
    intro h
    have hc : (2 : ℝ) ≤ n := by exact_mod_cast hn
    unfold phase at he
    rw [h, psi_pi (zero_le_one.trans hr.1)] at he
    nlinarith [Real.pi_pos, mul_nonneg (sub_nonneg.mpr hc) Real.pi_pos.le]
  have hx : -1 < cosineAt (n + 1) r := Real.arccos_lt_pi.mp hlt
  have hy := cosineAt_lt_one hr1 (m := n + 1) (by omega)
  have hcos := Real.cos_arccos hx.le hy.le
  have hmod := norm_shifted_eq_pow (zero_le_one.trans hr.1) hcos (by positivity : r ≠ 0)
  let w := polarPoint r (theta (n + 1) r)
  have hw : ‖w‖ = r := norm_polarPoint (zero_le_one.trans hr.1) _
  refine ⟨w, ?_, (root_iff_unitAt (by positivity) n hmod).mpr ?_, by rwa [hw]⟩
  · intro e
    rw [e, norm_one] at hw
    linarith
  · change unitAt (phase n r) = 1
    rw [he]
    simp [unitAt]

private theorem root_radius_gt_one {z : ℂ} {m : ℕ}
    (hz : z ^ m = 2 - z) (hz1 : z ≠ 1) : 1 < ‖z‖ := by
  by_contra! h
  have ha := Complex.re_le_norm (z ^ m)
  rw [hz, Complex.sub_re] at ha
  norm_num at ha
  rw [← hz] at ha
  have hb : ‖z ^ m‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) h
  have hre : z.re = 1 := le_antisymm ((Complex.re_le_norm z).trans h) (by linarith)
  have hs : ‖z‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) h
  rw [Complex.sq_norm, Complex.normSq_apply, hre] at hs
  apply hz1
  apply Complex.ext
  · simpa using hre
  · simp only [Complex.one_im]
    nlinarith [sq_nonneg z.im]

private theorem root_radius_lt_two {z : ℂ} {m : ℕ} (hm : 3 ≤ m)
    (hz : z ^ m = 2 - z) : ‖z‖ < 2 := by
  by_contra! h
  have hm' := pow_le_pow_right₀ (show 1 ≤ ‖z‖ by linarith) hm
  have hb : ‖z‖ ^ m ≤ 2 + ‖z‖ := by
    rw [← norm_pow, hz]
    simpa using norm_sub_le (2 : ℂ) z
  have hpow : 4 ≤ ‖z‖ ^ 2 := by nlinarith [sq_nonneg (‖z‖ - 2)]
  have hc := mul_le_mul_of_nonneg_right hpow (norm_nonneg z)
  nlinarith

private theorem compare_cosineAt {r : ℝ} (hr : 1 < r) (m : ℕ) :
    cosineAt (m + 1) r < cosineAt m r := by
  have hp := pow_lt_pow_right₀ hr (show 2 * m < 2 * (m + 1) by omega)
  unfold cosineAt
  exact (div_lt_div_iff_of_pos_right (by positivity)).2 (by linarith)

private theorem phase_ge_two_pi {n : ℕ} (hn : 2 ≤ n) {z : ℂ}
    (hz : z ^ (n + 1) = 2 - z) (hz1 : z ≠ 1) (him : 0 ≤ z.im) :
    2 * π ≤ phase n ‖z‖ := by
  let r := ‖z‖
  let t := z.arg
  have hr1 : 1 < r := root_radius_gt_one hz hz1
  have hpolar : polarPoint r t = z := Complex.norm_mul_exp_arg_mul_I z
  have ht0 : 0 ≤ t := Complex.arg_nonneg_iff.mpr him
  have htpi : t ≤ π := Complex.arg_le_pi z
  have hmod : ‖shifted r t‖ = r ^ (n + 1) := by
    rw [← Complex.norm_conj, ← rotated, norm_mul, unitAt_norm, mul_one, hpolar, ← hz, norm_pow]
  have hc := cos_eq_of_norm_shifted (by linarith : 0 < r) hmod
  have ht : theta (n + 1) r = t := by unfold theta; rw [← hc, Real.arccos_cos ht0 htpi]
  have hroot : unitAt (phase n r) = 1 := by
    unfold phase
    rw [ht]
    exact (root_iff_unitAt (by linarith : 0 < r) n hmod).mp (by simpa [hpolar] using hz)
  have htpos : 0 < t := by
    rw [← ht]
    exact Real.arccos_pos.mpr (cosineAt_lt_one hr1 (by omega))
  have hpos : 0 < phase n r := by
    unfold phase
    rw [ht]
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    exact add_pos_of_pos_of_nonneg (mul_pos hnpos htpos) (psi_mem r ⟨ht0, htpi⟩).1
  obtain ⟨k, hk⟩ := (Complex.exp_eq_one_iff_of_im_nonneg
    (x := (phase n r : ℂ) * I) (by simpa using hpos.le)).mp hroot
  have hreal : phase n r = (k : ℝ) * (2 * π) := by
    simpa [mul_assoc, Complex.mul_im, Complex.mul_re] using congrArg Complex.im hk
  have hkpos : 1 ≤ k := by
    by_contra! hh
    have : k = 0 := by omega
    rw [this, Nat.cast_zero, zero_mul] at hreal
    linarith
  rw [hreal]
  have hkle : (1 : ℝ) ≤ k := by exact_mod_cast hkpos
  simpa using mul_le_mul_of_nonneg_right hkle (by positivity : 0 ≤ 2 * π)

private theorem cubic_witness :
    ∃ w : ℂ, w ≠ 1 ∧ w ^ 3 = 2 - w ∧ ‖w‖ < 2 := by
  let w : ℂ := ⟨-1 / 2, Real.sqrt 7 / 2⟩
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7)
  have hq : w ^ 2 + w + 2 = 0 := by
    apply Complex.ext <;> simp [w, pow_two, Complex.mul_re, Complex.mul_im] <;> nlinarith
  have hw : w ^ 3 = 2 - w := by
    linear_combination (w - 1) * hq
  have hnorm : ‖w‖ ^ 2 = 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    dsimp [w]
    nlinarith
  refine ⟨w, ?_, hw, by nlinarith [sq_nonneg (‖w‖ - 2)]⟩
  intro he
  rw [he, norm_one] at hnorm
  norm_num at hnorm

private theorem strictly_smaller_reciprocal_root {n : ℕ} (hn : 1 ≤ n) {z : ℂ}
    (hz : z ^ (n + 1) = 2 - z) (hz1 : z ≠ 1) :
    ∃ w : ℂ, w ≠ 1 ∧ w ^ (n + 2) = 2 - w ∧ ‖w‖ < ‖z‖ := by
  by_cases hbase : n = 1
  · subst n
    have hf : (z - 1) * (z + 2) = 0 := by
      linear_combination hz
    have hz2 : z = -2 := by
      rcases mul_eq_zero.mp hf with h | h
      · exact (hz1 (sub_eq_zero.mp h)).elim
      · linear_combination h
    simpa [hz2] using cubic_witness
  have hn2 : 2 ≤ n := by omega
  set r := ‖z‖
  have hr1 : 1 < r := root_radius_gt_one hz hz1
  have hr2 : r < 2 := root_radius_lt_two (by omega) hz
  have hold : 2 * π ≤ phase n r := by
    by_cases him : 0 ≤ z.im
    · exact phase_ge_two_pi hn2 hz hz1 him
    have hcz : (conj z) ^ (n + 1) = 2 - conj z := by
      simpa [map_ofNat] using congrArg (fun x : ℂ => conj x) hz
    have hcz1 : conj z ≠ 1 := by
      intro e
      apply hz1
      simpa using congrArg (fun x : ℂ => conj x) e
    have hi : 0 ≤ (conj z).im := by simp; linarith
    simpa [r] using phase_ge_two_pi hn2 hcz hcz1 hi
  have hnew : 2 * π < phase (n + 1) r := by
    by_cases hpi : theta (n + 1 + 1) r = π
    · unfold phase
      rw [hpi, psi_pi (by linarith)]
      have hnr : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      push_cast
      nlinarith [mul_nonneg (sub_nonneg.mpr hnr) Real.pi_pos.le, Real.pi_pos]
    have hx : -1 < cosineAt (n + 1 + 1) r := Real.arccos_lt_pi.mp
      (lt_of_le_of_ne (theta_mem _ _).2 hpi)
    have hy := (cosineAt_lt_one hr1 (m := n + 1) (by omega)).le
    have htheta : theta (n + 1) r < theta (n + 1 + 1) r :=
      Real.arccos_lt_arccos hx.le (compare_cosineAt hr1 _) hy
    have hpsi := psi_strict (by linarith : 0 ≤ r) hr2 (theta_mem _ _) (theta_mem _ _) htheta
    unfold phase at hold ⊢
    push_cast
    have hθ := (theta_mem (n + 1) r).1
    have hprod := mul_nonneg (Nat.cast_nonneg (α := ℝ) n)
      (sub_nonneg.mpr htheta.le)
    nlinarith
  obtain ⟨w, hw1, hw, wh⟩ := radial_cross (n := n + 1) (by omega) hr1 hr2 hnew
  exact ⟨w, hw1, hw, wh⟩

open Polynomial

/-- The characteristic polynomial for a cyclic-snap polygon with `n + 2` vertices. -/
def snapPoly (n : ℕ) : ℂ[X] :=
  C 2 * X ^ n + ∑ j ∈ Finset.range n, X ^ j

private theorem eval_snapPoly (n : ℕ) (x : ℂ) :
    (snapPoly n).eval x = 2 * x ^ n + ∑ j ∈ Finset.range n, x ^ j := by
  simp [snapPoly, Polynomial.eval_finsetSum]

private theorem root_ne_zero {n : ℕ} (hn : 1 ≤ n) {x : ℂ} (hx : (snapPoly n).IsRoot x) :
    x ≠ 0 := by
  rintro rfl
  have hn' : n = (n - 1) + 1 := by omega
  change (snapPoly n).eval 0 = 0 at hx
  rw [eval_snapPoly, hn', zero_pow (by omega), mul_zero, zero_add, Finset.sum_range_succ'] at hx
  simp at hx

private theorem root_ne_one {n : ℕ} {x : ℂ} (hx : (snapPoly n).IsRoot x) : x ≠ 1 := by
  rintro rfl
  change (snapPoly n).eval 1 = 0 at hx
  simp [eval_snapPoly] at hx
  have he := congrArg Complex.re hx
  simp [Complex.add_re, Complex.natCast_re] at he
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  linarith

private theorem eval_snapPoly_mul (n : ℕ) (x : ℂ) :
    (x - 1) * (snapPoly n).eval x = 2 * x ^ (n + 1) - x ^ n - 1 := by
  rw [eval_snapPoly, mul_add, mul_geom_sum, pow_succ]
  ring

private theorem reciprocal_root {n : ℕ} {x : ℂ} (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    (snapPoly n).IsRoot x ↔ (x⁻¹) ^ (n + 1) = 2 - x⁻¹ := by
  have h₁ : x⁻¹ ^ (n + 1) * x ^ (n + 1) = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hx0, one_pow]
  have h₂ : x⁻¹ * x ^ (n + 1) = x ^ n := by
    rw [pow_succ', ← mul_assoc, inv_mul_cancel₀ hx0, one_mul]
  have h₃ : (2 - x⁻¹) * x ^ (n + 1) = 2 * x ^ (n + 1) - x ^ n := by
    rw [sub_mul, h₂]
  constructor
  · intro hx
    have hp := eval_snapPoly_mul n x
    change (snapPoly n).eval x = 0 at hx
    rw [hx, mul_zero] at hp
    apply mul_right_cancel₀ (pow_ne_zero _ hx0)
    rw [h₁, h₃]
    linear_combination hp
  · intro hx
    have he : 1 = 2 * x ^ (n + 1) - x ^ n := by
      rw [← h₁, hx, h₃]
    have hp := eval_snapPoly_mul n x
    change (snapPoly n).eval x = 0
    apply (mul_eq_zero.mp (show (x - 1) * (snapPoly n).eval x = 0 by rw [hp, ← he, sub_self])).resolve_left
    exact sub_ne_zero.mpr hx1

private theorem root_has_larger_successor {n : ℕ} (hn : 1 ≤ n) {x : ℂ}
    (hx : (snapPoly n).IsRoot x) :
    ∃ y : ℂ, (snapPoly (n + 1)).IsRoot y ∧ ‖x‖ < ‖y‖ := by
  have hx0 := root_ne_zero hn hx
  have hx1 := root_ne_one hx
  have hix1 : x⁻¹ ≠ 1 := by simpa using hx1
  obtain ⟨w, hw1, hw, hlt⟩ := strictly_smaller_reciprocal_root hn
    ((reciprocal_root hx0 hx1).mp hx) hix1
  have hw0 : w ≠ 0 := by rintro rfl; simp at hw
  have hy1 : w⁻¹ ≠ 1 := by simpa using hw1
  refine ⟨w⁻¹, (reciprocal_root (inv_ne_zero hw0) hy1).mpr (by simpa using hw), ?_⟩
  have hni := (inv_lt_inv₀ (norm_pos_iff.mpr (inv_ne_zero hx0)) (norm_pos_iff.mpr hw0)).mpr hlt
  simpa [norm_inv] using hni

private theorem snapPoly_coeff (n : ℕ) : (snapPoly n).coeff n = 2 := by
  rw [snapPoly, coeff_add, C_mul_X_pow_eq_monomial, coeff_monomial, finsetSum_coeff, ite_eq_left rfl]
  have hz : ∑ i ∈ Finset.range n, ((X : ℂ[X]) ^ i).coeff n = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [coeff_X_pow, ite_eq_right (ne_of_gt (Finset.mem_range.mp hi))]
  rw [hz, add_zero]

private theorem snapPoly_has_max {n : ℕ} (hn : 1 ≤ n) :
    ∃ x : ℂ, (snapPoly n).IsRoot x ∧
      ∀ y : ℂ, (snapPoly n).IsRoot y → ‖y‖ ≤ ‖x‖ := by
  classical
  have hc := snapPoly_coeff n
  have hp : snapPoly n ≠ 0 := by rintro he; rw [he, coeff_zero] at hc; norm_num at hc
  have hn' : 0 < (snapPoly n).natDegree :=
    lt_of_lt_of_le (show 0 < n by omega)
      (le_natDegree_of_ne_zero (n := n) (by rw [hc]; norm_num))
  obtain ⟨z, hz⟩ := Complex.exists_root (natDegree_pos_iff_degree_pos.mp hn')
  let s := (snapPoly n).roots.toFinset
  have hmem (x : ℂ) : x ∈ s ↔ (snapPoly n).IsRoot x :=
    Multiset.mem_toFinset.trans (Polynomial.mem_roots hp)
  obtain ⟨x, hx, hxmax⟩ := Finset.exists_max_image s (fun y => ‖y‖) ⟨z, (hmem z).mpr hz⟩
  exact ⟨x, (hmem x).mp hx, fun y hy => hxmax y ((hmem y).mpr hy)⟩

/-- The maximal root modulus of the characteristic polynomial for `N ≥ 3`. -/
def C_N (N : ℕ) : ℝ :=
  sSup ((fun x : ℂ => ‖x‖) '' {x | (snapPoly (N - 2)).IsRoot x})

/-- The convergence factor per cyclic-snap vertex update strictly increases with the vertex count. -/
theorem C_N_lt_succ (N : ℕ) (hN : 3 ≤ N) : C_N N < C_N (N + 1) := by
  have hn : 1 ≤ N - 2 := by omega
  have hs : N + 1 - 2 = (N - 2) + 1 := by omega
  obtain ⟨x, hx, hxmax⟩ := snapPoly_has_max hn
  obtain ⟨u, hu, humax⟩ := snapPoly_has_max (n := N + 1 - 2) (by omega)
  have hC : C_N N = ‖x‖ := by
    apply IsGreatest.csSup_eq
    exact ⟨⟨x, hx, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact hxmax y hy⟩
  have hC' : C_N (N + 1) = ‖u‖ := by
    apply IsGreatest.csSup_eq
    exact ⟨⟨u, hu, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact humax y hy⟩
  obtain ⟨y, hy, hylt⟩ := root_has_larger_successor hn hx
  rw [hC, hC']
  exact hylt.trans_le (humax y (by simpa [hs] using hy))

end

end CyclicSnapMonotonicity
