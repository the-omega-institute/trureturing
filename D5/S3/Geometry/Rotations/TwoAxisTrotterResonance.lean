/- GID: D5/S3/Geometry/Rotations/TwoAxisTrotterResonance
   generality: G
   mirror-B: D5/B/S3/Geometry/Rotations/TwoAxisTrotterResonance
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Fourth-order quaternion scalar defect and sharp full-turn splitting limit. -/

import D5.S3.Geometry.Rotations.QuaternionOperatorNorm
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Asymptotics.Ring

/-! # Two-axis splitting at a full turn -/

open Asymptotics Filter NormedSpace
open scoped Topology Quaternion Matrix
noncomputable section

namespace D5.S3.Geometry.Rotations.TwoAxisTrotterResonance

open QuaternionOperatorNorm

private theorem cos_remainder :
    (fun x : ℝ => Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24)) =o[𝓝 0] fun x => x ^ 4 := by
  have hh := taylor_isLittleO_univ (x₀ := 0) (n := 4) Real.contDiff_cos
  have hd2 : iteratedDeriv 2 Real.cos 0 = -1 := by
    simp
  have hd4 : iteratedDeriv 4 Real.cos 0 = 1 := by
    simp
  have hd3 : iteratedDeriv 3 Real.cos 0 = 0 := by
    simp
  simp only [taylor_within_apply, iteratedDerivWithin_univ, sub_zero] at hh
  convert hh using 2 with x
  simp only [show (4 : ℕ) + 1 = 5 by decide, Finset.sum_range_succ,
    Finset.range_zero, Finset.sum_empty]
  simp [hd2, hd3, hd4, Nat.factorial_succ]
  ring

private theorem cos_remainder_mul (c : ℝ) :
    (fun x : ℝ => Real.cos (x * c) - (1 - x ^ 2 * c ^ 2 / 2 + x ^ 4 * c ^ 4 / 24))
      =o[𝓝 0] fun x => x ^ 4 := by
  have hc : Tendsto (fun x : ℝ => x * c) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).mul_const c
  have h := cos_remainder.comp_tendsto hc
  have hb := isBigO_const_mul_self (c ^ 4) (fun x : ℝ => x ^ 4) (𝓝 0)
  have hp := h.trans_isBigO (by simpa only [Function.comp_def, mul_pow, mul_comm] using hb)
  simpa only [Function.comp_def, mul_pow] using hp

private theorem cross_norm_sq (a b : Space) :
    ‖generator a b‖ ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 - inner ℝ a b ^ 2 := by
  have hd (u v : Space) : inner ℝ u v = WithLp.ofLp u ⬝ᵥ WithLp.ofLp v := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  have hs (u : Space) : ‖u‖ ^ 2 = WithLp.ofLp u ⬝ᵥ WithLp.ofLp u := by
    rw [← hd, real_inner_self_eq_norm_sq]
  rw [hs, hs, hs, hd]
  change (a.ofLp ⨯₃ b.ofLp) ⬝ᵥ (a.ofLp ⨯₃ b.ofLp) = _
  simpa [dotProduct_comm, pow_two] using cross_dot_cross a.ofLp b.ofLp a.ofLp b.ofLp

/-- The scalar part of the step lift has fourth-order defect
the squared cross-product length divided by 96 relative to the summed-axis cosine. -/
theorem scalar_fourth_order (a b : Space) (ha : a ≠ 0) (hb : b ≠ 0) :
    (fun h : ℝ => (lift (h • a) * lift (h • b)).re -
      Real.cos (h * (‖a + b‖ / 2)) - h ^ 4 * ‖generator a b‖ ^ 2 / 96)
      =o[𝓝[>] 0] fun h => h ^ 4 := by
  let A := ‖a‖ / 2
  let B := ‖b‖ / 2
  let R := ‖a + b‖ / 2
  let d := inner ℝ a b / (‖a‖ * ‖b‖)
  have hA : 0 < A := half_pos (norm_pos_iff.mpr ha)
  have hB : 0 < B := half_pos (norm_pos_iff.mpr hb)
  have hstep : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ),
      (lift (h • a) * lift (h • b)).re =
        ((1 + d) / 2) * Real.cos (h * (A + B)) +
          ((1 - d) / 2) * Real.cos (h * (A - B)) := by
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    rw [step_lift_re, norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hh]
    have ha' : h * ‖a‖ / 2 = h * A := by dsimp [A]; ring
    have hb' : h * ‖b‖ / 2 = h * B := by dsimp [B]; ring
    rw [ha', hb', Real.sinc_of_ne_zero (mul_ne_zero hh.ne' hA.ne'),
      Real.sinc_of_ne_zero (mul_ne_zero hh.ne' hB.ne'),
      mul_add, mul_sub, Real.cos_add, Real.cos_sub]
    dsimp [A, B, d]
    field_simp [hh.ne', norm_ne_zero_iff.mpr ha, norm_ne_zero_iff.mpr hb]
    ring
  have hr : R ^ 2 = A ^ 2 + B ^ 2 + 2 * d * A * B := by
    dsimp [R, A, B, d]
    rw [div_pow, norm_add_sq_real]
    field_simp [norm_ne_zero_iff.mpr ha, norm_ne_zero_iff.mpr hb]
    ring
  have hc : ‖generator a b‖ ^ 2 = 16 * A ^ 2 * B ^ 2 * (1 - d ^ 2) := by
    rw [cross_norm_sq]
    dsimp [A, B, d]
    field_simp [norm_ne_zero_iff.mpr ha, norm_ne_zero_iff.mpr hb]
    ring
  have hh := (((cos_remainder_mul (A + B)).const_mul_left ((1 + d) / 2)).add
      ((cos_remainder_mul (A - B)).const_mul_left ((1 - d) / 2))).sub (cos_remainder_mul R)
  refine (hh.mono nhdsWithin_le_nhds).congr' ?_ EventuallyEq.rfl
  filter_upwards [hstep] with h hs
  rw [hs, hc, show R ^ 4 = (R ^ 2) ^ 2 by ring, hr]
  ring

private theorem sin_eq_mul_sinc (x : ℝ) : Real.sin x = x * Real.sinc x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [Real.sinc_of_ne_zero hx]
    field_simp

private theorem phase_third_order (a b : Space) (ha : a ≠ 0) (hb : b ≠ 0)
    (hr : 0 < ‖a + b‖) :
    Tendsto (fun h : ℝ =>
      (Real.arccos (lift (h • a) * lift (h • b)).re - h * (‖a + b‖ / 2)) / h ^ 3)
      (𝓝[>] 0) (𝓝 (-‖generator a b‖ ^ 2 / (48 * ‖a + b‖))) := by
  let R := ‖a + b‖ / 2
  let c := ‖generator a b‖ ^ 2 / 96
  let p := fun h : ℝ => (lift (h • a) * lift (h • b)).re
  let z := fun h : ℝ => Real.arccos (p h)
  let N := 𝓝[>] (0 : ℝ)
  let F := fun h : ℝ => Real.sinc ((z h + h * R) / 2) * Real.sinc ((z h - h * R) / 2)
  let B := fun h : ℝ => (p h - Real.cos (h * R)) / h ^ 4
  have hpos : ∀ᶠ h in N, 0 < h := self_mem_nhdsWithin
  have hR : 0 < R := half_pos hr
  have hid : Tendsto id N (𝓝 (0 : ℝ)) := nhdsWithin_le_nhds
  have hlin : Tendsto (fun h => h * R) N (𝓝 0) := by simpa using hid.mul_const R
  have hlimB : Tendsto B N (𝓝 c) := by
    have ho := scalar_fourth_order a b ha hb
    have ht := (isLittleO_iff_tendsto' (hpos.mono fun h hh hz =>
      False.elim ((pow_pos hh 4).ne' hz))).mp ho
    have hs := ht.add (tendsto_const_nhds (x := c))
    rw [zero_add] at hs
    refine hs.congr' (hpos.mono fun h hh => ?_)
    dsimp [B, c, p, R]
    field_simp [hh.ne']
    ring
  have hp : Tendsto p N (𝓝 1) := by
    let : NormedAlgebra ℚ ℍ[ℝ] := NormedAlgebra.restrictScalars ℚ ℝ _
    have hl (x : Space) : Continuous (fun h : ℝ => lift (h • x)) := by
      let v := (1 / 2 : ℝ) • QuaternionOperatorNorm.pure x
      have hlin' : Continuous (fun h : ℝ => h • v) := continuous_id.smul continuous_const
      convert exp_continuous.comp hlin' using 1
      ext1 h
      simp only [Function.comp_def, lift, LinearIsometry.map_smul, v, smul_comm (1 / 2 : ℝ) h]
    have hcont : Continuous p := Quaternion.continuous_re.comp ((hl a).mul (hl b))
    simpa [p, lift] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hz : Tendsto z N (𝓝 0) := by
    simpa [z, Function.comp_def] using (Real.continuous_arccos.tendsto 1).comp hp
  have hF : Tendsto F N (𝓝 1) := by
    have hsum := (Real.continuous_sinc.tendsto 0).comp (by
      simpa using (hz.add hlin).div_const 2)
    have hsub := (Real.continuous_sinc.tendsto 0).comp (by
      simpa using (hz.sub hlin).div_const 2)
    simpa [F, Function.comp_def] using hsum.mul hsub
  have hpunit (h : ℝ) : Quaternion.normSq (lift (h • a) * lift (h • b)) = 1 := by
    have hg (x : Space) : Quaternion.normSq (lift x) = 1 := by
      rw [lift, Quaternion.normSq_exp]
      simp [QuaternionOperatorNorm.pure]
    simp [map_mul, hg]
  have hcos (h : ℝ) : Real.cos (z h) = p h := by
    let q := lift (h • a) * lift (h • b)
    have hs := hpunit h
    change Quaternion.normSq q = 1 at hs
    rw [Quaternion.normSq_def'] at hs
    have hq : -1 ≤ q.re ∧ q.re ≤ 1 := by
      constructor <;> nlinarith only [hs, sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK]
    exact Real.cos_arccos hq.1 hq.2
  have hfact (h : ℝ) :
      p h - Real.cos (h * R) = -((z h) ^ 2 - (h * R) ^ 2) / 2 * F h := by
    rw [← hcos, Real.cos_sub_cos, sin_eq_mul_sinc, sin_eq_mul_sinc]
    dsimp only [F]
    ring
  have hFne : ∀ᶠ h in N, F h ≠ 0 :=
    hF.eventually_ne (by norm_num : (1 : ℝ) ≠ 0)
  have hsq : Tendsto (fun h => (z h / h) ^ 2) N (𝓝 (R ^ 2)) := by
    have hd := (((hlimB.const_mul (-2)).div hF one_ne_zero).mul (hid.pow 2)).const_add (R ^ 2)
    simp only [div_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      add_zero] at hd
    refine hd.congr' ?_
    filter_upwards [hpos, hFne] with h hh hf
    change R ^ 2 + (-2 * B h) / F h * h ^ 2 = _
    dsimp only [B]
    rw [hfact]
    field_simp [hh.ne', hf]
    ring
  have hratio : Tendsto (fun h => z h / h) N (𝓝 R) := by
    have hh := (Real.continuous_sqrt.tendsto (R ^ 2)).comp hsq
    rw [Real.sqrt_sq hR.le] at hh
    refine hh.congr' (hpos.mono fun h hp => ?_)
    change √((z h / h) ^ 2) = _
    rw [Real.sqrt_sq (div_nonneg (Real.arccos_nonneg _) hp.le)]
  have hab := hF.mul (hratio.add (tendsto_const_nhds (x := R)))
  have hden : (1 : ℝ) * (R + R) ≠ 0 := by positivity
  have hdiv := (hlimB.const_mul (-2)).div hab hden
  have hc : -2 * c / (1 * (R + R)) = -‖generator a b‖ ^ 2 / (48 * ‖a + b‖) := by
    dsimp [c, R]
    field_simp
    ring
  rw [hc] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [hpos, hFne] with h hh hf
  change -2 * B h / (F h * (z h / h + R)) = (z h - h * R) / h ^ 3
  dsimp only [B]
  rw [hfact]
  have hnon : z h / h + R ≠ 0 :=
    (add_pos_of_nonneg_of_pos (div_nonneg (Real.arccos_nonneg _) hh.le) hR).ne'
  have hsum : z h + h * R ≠ 0 :=
    (add_pos_of_nonneg_of_pos (Real.arccos_nonneg _) (mul_pos hh hR)).ne'
  field_simp [hh.ne', hf, hnon, hsum]
  ring

/-- The sharp second-order Euclidean operator norm limit at a positive full turn. -/
theorem tendsto_resonant_trotter_error (a b : Space) (m : ℕ) (hm : 0 < m)
    (hr : ‖a + b‖ = 2 * Real.pi * m) (hc : generator a b ≠ 0) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ 2 *
      ‖(exp ((n : ℝ)⁻¹ • generator a) * exp ((n : ℝ)⁻¹ • generator b)) ^ n -
        exp (generator (a + b))‖) atTop (𝓝 (‖generator a b‖ ^ 2 / (24 * ‖a + b‖))) := by
  have ha : a ≠ 0 := by
    rintro rfl
    apply hc
    change WithLp.toLp 2 ((0 : Fin 3 → ℝ) ⨯₃ b.ofLp) = 0
    rw [map_zero, LinearMap.zero_apply, WithLp.toLp_zero]
  have hb : b ≠ 0 := by
    rintro rfl
    exact hc (map_zero (generator a))
  have hr' : 0 < ‖a + b‖ := by rw [hr]; positivity
  let H : ℕ → ℝ := fun n => (n : ℝ)⁻¹
  let R := ‖a + b‖ / 2
  let θ := fun n : ℕ => Real.arccos (lift (H n • a) * lift (H n • b)).re
  let Δ := fun n : ℕ => (n : ℝ) * θ n - R
  let K := ‖generator a b‖ ^ 2 / (48 * ‖a + b‖)
  have hH : Tendsto H atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  have hnz := eventually_ne_atTop (0 : ℕ)
  have hpos : ∀ᶠ n in atTop, 0 < H n := hnz.mono fun n hn =>
    inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
  have hH' : Tendsto H atTop (𝓝[>] (0 : ℝ)) := tendsto_nhdsWithin_iff.mpr ⟨hH, hpos⟩
  have hphase : Tendsto (fun n => (θ n - H n * R) / H n ^ 3) atTop (𝓝 (-K)) := by
    simpa only [K, neg_div, Function.comp_def] using (phase_third_order a b ha hb hr').comp hH'
  have hΔ : Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * Δ n) atTop (𝓝 (-K)) := by
    refine hphase.congr' (hnz.mono fun n hn => ?_)
    change (θ n - H n * R) / H n ^ 3 = (n : ℝ) ^ 2 * Δ n
    dsimp only [H, Δ]
    field_simp [Nat.cast_ne_zero.mpr hn]
  have hzero : Tendsto Δ atTop (𝓝 0) := by
    have ht := hΔ.mul (hH.pow 2)
    rw [zero_pow (by decide : 2 ≠ 0), mul_zero] at ht
    refine ht.congr' (hnz.mono fun n hn => ?_)
    dsimp only [H]
    field_simp [Nat.cast_ne_zero.mpr hn]
  have hsin := (Real.continuous_sinc.tendsto 0).comp hzero
  rw [Real.sinc_zero] at hsin
  have ht := ((hΔ.mul hsin).abs).const_mul 2
  rw [mul_one, abs_neg, abs_of_nonneg (by positivity : 0 ≤ K)] at ht
  have hcoeff : 2 * K = ‖generator a b‖ ^ 2 / (24 * ‖a + b‖) := by
    dsimp [K]
    ring
  rw [hcoeff] at ht
  refine ht.congr fun n => ?_
  have hR : R = (m : ℝ) * Real.pi := by dsimp [R]; rw [hr]; ring
  have hv : |Real.sin ((n : ℝ) * θ n)| = |Real.sin (Δ n)| := by
    rw [show (n : ℝ) * θ n = Δ n + (m : ℝ) * Real.pi by
      dsimp [Δ]; rw [← hR]; ring]
    rw [Real.sin_add, Real.sin_nat_mul_pi, mul_zero, add_zero, abs_mul, Real.cos_nat_mul_pi,
      abs_pow, abs_neg, abs_one, one_pow, mul_one]
  rw [norm_trotter_error_full_turn a b m n hr]
  change 2 * |(n : ℝ) ^ 2 * Δ n * Real.sinc (Δ n)| =
    (n : ℝ) ^ 2 * (2 * |Real.sin ((n : ℝ) * θ n)|)
  rw [hv, sin_eq_mul_sinc, mul_assoc, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) ^ 2)]
  ring

end D5.S3.Geometry.Rotations.TwoAxisTrotterResonance

end
