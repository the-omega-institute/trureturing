/- GID: D5/S3/Geometry/Riemannian/SphericalHeightRates
   generality: G
   mirror-B: D5/B/S3/Geometry/Riemannian/SphericalHeightRates
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Analysis.Asymptotics.SpecificAsymptotics]
   utility: none
   digest: Sharp south-pole norm rates for normalized spherical height steps. -/

import D5.S3.Geometry.Riemannian.SphericalHeightBasin
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Sharp norm rates and finite-arrival persistence at the south pole. -/

open Filter
open scoped InnerProductSpace Topology

namespace D5.S3.Geometry.Riemannian.SphericalHeightRates

open SphericalHeightRetraction

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def height (p x : E) : ℝ := 1 + ⟪p, x⟫_ℝ

private def stepDenom (η h : ℝ) : ℝ := √(1 + η ^ 2 * (h * (2 - h)))

private def stepNumer (η h : ℝ) : ℝ := 1 - h + η * (h * (2 - h))

private theorem height_step {p x : E} (hp : ‖p‖ = 1) (hx : ‖x‖ = 1) (η : ℝ) :
    1 ≤ stepDenom η (height p x) ∧
      height p (step p η x) = 1 - stepNumer η (height p x) / stepDenom η (height p x) := by
  have geom := step_geometry (p := p) hx η
  have hq : 1 - ⟪p, x⟫_ℝ ^ 2 = height p x * (2 - height p x) := by
    unfold height
    ring
  rw [hp, one_pow] at geom
  dsimp only at geom
  rw [hq] at geom
  refine ⟨geom.1, ?_⟩
  have hb : ⟪p, x⟫_ℝ - η * (height p x * (2 - height p x)) =
      -stepNumer η (height p x) := by
    unfold stepNumer height
    ring
  change 1 + ⟪p, step p η x⟫_ℝ = _
  rw [geom.2.2.2.1, hb, neg_div, ← sub_eq_add_neg]
  rfl

private theorem norm_sq_eq_twice_height {p x : E} (hp : ‖p‖ = 1) (hx : ‖x‖ = 1) :
    ‖x + p‖ ^ 2 = 2 * height p x := by
  unfold height
  rw [norm_add_sq_real, hp, hx, ← real_inner_comm p x]
  ring

private theorem height_quotient_limits {p : E} {x : ℕ → E} {η : ℝ}
    (hp : ‖p‖ = 1) (hx : ∀ n, ‖x n‖ = 1) (hstep : ∀ n, x (n + 1) = step p η (x n))
    (hlim : Tendsto (fun n => height p (x n)) atTop (𝓝 0))
    (hpos : ∀ n, 0 < height p (x n)) :
    Tendsto (fun n => height p (x (n + 1)) / height p (x n)) atTop (𝓝 ((1 - η) ^ 2)) ∧
      (η = 1 → Tendsto (fun n => height p (x (n + 1)) / height p (x n) ^ 3) atTop (𝓝 1)) := by
  let h := fun n => height p (x n)
  have hw : Tendsto (fun n => 2 - h n) atTop (𝓝 2) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (2 : ℝ))).sub hlim
  have hD : Tendsto (fun n => stepDenom η (h n)) atTop (𝓝 1) := by
    have hr := (tendsto_const_nhds (x := (1 : ℝ))).add ((hlim.mul hw).const_mul (η ^ 2))
    simpa only [stepDenom, h, mul_zero, zero_mul, add_zero, Real.sqrt_one] using hr.sqrt
  have hB : Tendsto (fun n => stepNumer η (h n)) atTop (𝓝 1) := by
    have hr := ((tendsto_const_nhds (x := (1 : ℝ))).sub hlim).add ((hlim.mul hw).const_mul η)
    simpa only [stepNumer, h, sub_zero, mul_zero, zero_mul, add_zero] using hr
  have hDB : Tendsto (fun n => stepDenom η (h n) * (stepDenom η (h n) + stepNumer η (h n)))
      atTop (𝓝 2) := by
    convert hD.mul (hD.add hB) using 1
    norm_num
  have hfactor : ∀ᶠ n in atTop,
      h (n + 1) = h n * ((2 - h n) * (1 - η + η * h n) ^ 2) /
        (stepDenom η (h n) * (stepDenom η (h n) + stepNumer η (h n))) := by
    filter_upwards [(hD.add hB).eventually_ne (by norm_num : (1 : ℝ) + 1 ≠ 0)] with n hsum
    let d := stepDenom η (h n)
    let b := stepNumer η (h n)
    have geom := height_step hp (hx n) η
    have hd : 0 < d := zero_lt_one.trans_le geom.1
    have hd2 : d ^ 2 = 1 + η ^ 2 * (h n * (2 - h n)) :=
      Real.sq_sqrt (Real.sqrt_pos.mp hd).le
    have hs : h (n + 1) = 1 - b / d :=
      (congrArg (height p) (hstep n)).trans geom.2
    have hdiff : d ^ 2 - b ^ 2 = h n * ((2 - h n) * (1 - η + η * h n) ^ 2) := by
      rw [hd2]
      dsimp only [b, stepNumer]
      ring
    rw [hs, ← hdiff]
    change 1 - b / d = (d ^ 2 - b ^ 2) / (d * (d + b))
    change d + b ≠ 0 at hsum
    field_simp [hd.ne', hsum]
    ring
  constructor
  · have htop : Tendsto (fun n => (2 - h n) * (1 - η + η * h n) ^ 2) atTop
        (𝓝 (2 * (1 - η) ^ 2)) := by
      simpa only [h, sub_zero, mul_zero, add_zero] using
        hw.mul (((tendsto_const_nhds (x := 1 - η)).add (hlim.const_mul η)).pow 2)
    have hquot := htop.div hDB (by norm_num)
    rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at hquot
    refine hquot.congr' ?_
    filter_upwards [hfactor] with n hn
    let den := stepDenom η (h n) * (stepDenom η (h n) + stepNumer η (h n))
    let num := (2 - h n) * (1 - η + η * h n) ^ 2
    change num / den = h (n + 1) / h n
    rw [show h (n + 1) = h n * num / den from hn, div_div, mul_comm den,
      mul_div_mul_left _ _ (hpos n).ne']
  · intro hη
    subst η
    have hquot := hw.div hDB (by norm_num)
    rw [div_self (by norm_num : (2 : ℝ) ≠ 0)] at hquot
    refine hquot.congr' ?_
    filter_upwards [hfactor] with n hn
    let den := stepDenom 1 (h n) * (stepDenom 1 (h n) + stepNumer 1 (h n))
    change (2 - h n) / den = h (n + 1) / h n ^ 3
    rw [show h (n + 1) = h n * ((2 - h n) * (1 - 1 + 1 * h n) ^ 2) / den from hn]
    simp only [sub_self, one_mul, zero_add]
    rw [show h n * ((2 - h n) * h n ^ 2) = h n ^ 3 * (2 - h n) by ring,
      div_div, mul_comm den, mul_div_mul_left _ _ (pow_ne_zero _ (hpos n).ne')]

private theorem norm_rate {p : E} {x : ℕ → E} {η : ℝ}
    (hp : ‖p‖ = 1) (hx : ∀ n, ‖x n‖ = 1) (hstep : ∀ n, x (n + 1) = step p η (x n))
    (hlim : Tendsto (fun n => height p (x n)) atTop (𝓝 0))
    (hpos : ∀ n, 0 < height p (x n)) :
    Tendsto (fun n => ‖x (n + 1) + p‖ / ‖x n + p‖) atTop (𝓝 |1 - η|) := by
  have hs := (height_quotient_limits hp hx hstep hlim hpos).1.sqrt
  rw [Real.sqrt_sq_eq_abs] at hs
  refine hs.congr fun n => ?_
  have he : (‖x (n + 1) + p‖ / ‖x n + p‖) ^ 2 =
      height p (x (n + 1)) / height p (x n) := by
    rw [div_pow, norm_sq_eq_twice_height hp (hx (n + 1)), norm_sq_eq_twice_height hp (hx n),
      mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
  rw [← he, Real.sqrt_sq (by positivity)]

private theorem cubic_norm_rate {p : E} {x : ℕ → E}
    (hp : ‖p‖ = 1) (hx : ∀ n, ‖x n‖ = 1) (hstep : ∀ n, x (n + 1) = step p 1 (x n))
    (hlim : Tendsto (fun n => height p (x n)) atTop (𝓝 0))
    (hpos : ∀ n, 0 < height p (x n)) :
    Tendsto (fun n => ‖x (n + 1) + p‖ / ‖x n + p‖ ^ 3) atTop (𝓝 (1 / 2)) := by
  have hquot := (height_quotient_limits hp hx hstep hlim hpos).2 rfl
  have hs := (hquot.const_mul (1 / 4)).sqrt
  have hlimit : √((1 / 4 : ℝ) * 1) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) * 1 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hlimit] at hs
  refine hs.congr fun n => ?_
  have he : (‖x (n + 1) + p‖ / ‖x n + p‖ ^ 3) ^ 2 =
      (1 / 4) * (height p (x (n + 1)) / height p (x n) ^ 3) := by
    rw [div_pow, pow_right_comm, norm_sq_eq_twice_height hp (hx (n + 1)),
      norm_sq_eq_twice_height hp (hx n)]
    field_simp [(hpos n).ne']
    ring
  rw [← he, Real.sqrt_sq (by positivity)]

private theorem critical_norm_rate {p : E} {x : ℕ → E}
    (hp : ‖p‖ = 1) (hx : ∀ n, ‖x n‖ = 1) (hstep : ∀ n, x (n + 1) = step p 2 (x n))
    (hlim : Tendsto (fun n => height p (x n)) atTop (𝓝 0))
    (hpos : ∀ n, 0 < height p (x n)) :
    Tendsto (fun n : ℕ => (n : ℝ) * ‖x n + p‖ ^ 2) atTop (𝓝 (1 / 6)) := by
  let h := fun n => height p (x n)
  let d := fun n => stepDenom 2 (h n)
  let f := fun n => (h n)⁻¹
  have hw : Tendsto (fun n => 2 - h n) atTop (𝓝 2) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (2 : ℝ))).sub hlim
  have hD : Tendsto d atTop (𝓝 1) := by
    have hr := (tendsto_const_nhds (x := (1 : ℝ))).add ((hlim.mul hw).const_mul ((2 : ℝ) ^ 2))
    simpa only [d, stepDenom, h, zero_mul, mul_zero, add_zero, Real.sqrt_one] using hr.sqrt
  have hDp := hD.add (tendsto_const_nhds (x := (1 : ℝ)))
  have hdrop : Tendsto (fun n => (h n - h (n + 1)) / h n ^ 2) atTop (𝓝 12) := by
    have hfour := (hw.const_mul 4).div hDp (by norm_num)
    have htop := (hw.const_mul 2).mul ((tendsto_const_nhds (x := (2 : ℝ))).add hfour)
    have hquot := htop.div (hD.mul hDp) (by norm_num)
    norm_num at hquot
    refine hquot.congr fun n => ?_
    have geom := height_step hp (hx n) 2
    have hd : 0 < d n := zero_lt_one.trans_le geom.1
    have hd2 : d n ^ 2 = 1 + 4 * (h n * (2 - h n)) := by
      change (√(1 + 2 ^ 2 * (h n * (2 - h n)))) ^ 2 = _
      rw [Real.sq_sqrt (Real.sqrt_pos.mp hd).le]
      ring
    have hdp : d n + 1 ≠ 0 := by positivity
    have hsub : (d n - 1) * (d n + 1) = 4 * (h n * (2 - h n)) := by
      linear_combination hd2
    have hsub' := (eq_div_iff hdp).2 hsub
    have ht : ⟪p, x n⟫_ℝ = h n - 1 := by
      change ⟪p, x n⟫_ℝ = 1 + ⟪p, x n⟫_ℝ - 1
      ring
    have hq : 1 - ⟪p, x n⟫_ℝ ^ 2 = h n * (2 - h n) := by
      rw [ht]
      ring
    have hdrop' : h n - h (n + 1) =
        2 * (h n * (2 - h n)) * (d n - 1 + 2 * h n) / (d n * (d n + 1)) := by
      have howner := height_drop hp (hx n) 2
      dsimp only at howner
      rw [hq, ht, ← hstep n] at howner
      change h n - h (n + 1) = _
      calc
        h n - h (n + 1) = ⟪p, x n⟫_ℝ - ⟪p, x (n + 1)⟫_ℝ := by
          simp only [h, height, add_sub_add_left_eq_sub]
        _ = (2 * (h n * (2 - h n)) / (d n * (d n + 1))) * (d n + 1 + 2 * (h n - 1)) := by
          rw [ht]
          exact howner
        _ = _ := by ring
    change 2 * (2 - h n) * (2 + 4 * (2 - h n) / (d n + 1)) / (d n * (d n + 1)) =
      (h n - h (n + 1)) / h n ^ 2
    have hne : h n ≠ 0 := (hpos n).ne'
    rw [hdrop', hsub']
    field_simp [hd.ne', hdp, hne]
    ring
  have hratiolim : Tendsto (fun n => h (n + 1) / h n) atTop (𝓝 1) := by
    convert (height_quotient_limits hp hx hstep hlim hpos).1 using 1
    norm_num
  have hincr : Tendsto (fun n => f (n + 1) - f n) atTop (𝓝 12) := by
    have hquot := hdrop.div hratiolim one_ne_zero
    rw [div_one] at hquot
    refine hquot.congr fun n => ?_
    change ((h n - h (n + 1)) / h n ^ 2) / (h (n + 1) / h n) =
      (h (n + 1))⁻¹ - (h n)⁻¹
    have hne : h n ≠ 0 := (hpos n).ne'
    have hnext : h (n + 1) ≠ 0 := (hpos (n + 1)).ne'
    field_simp [hne, hnext]
  have hmean : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * (f n - f 0)) atTop (𝓝 12) := by
    simpa only [Finset.sum_range_sub] using hincr.cesaro
  have hinvN : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hfmean : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * f n) atTop (𝓝 12) := by
    simpa only [mul_sub, sub_add_cancel, zero_mul, add_zero] using
      hmean.add (hinvN.mul_const (f 0))
  have hscaled : Tendsto (fun n : ℕ => (n : ℝ) * h n) atTop (𝓝 (1 / 12)) := by
    simpa only [f, mul_inv_rev, inv_inv, mul_comm, one_div] using
      hfmean.inv₀ (by norm_num)
  have hnorm := hscaled.const_mul 2
  norm_num at hnorm
  refine hnorm.congr fun n => ?_
  rw [norm_sq_eq_twice_height hp (hx n)]
  ring

/-- Nonlanding unit orbits have the sharp norm rates through step size two.
Any orbit that reaches the south pole stays there. -/
theorem south_convergence_rates {p x : E} (hp : ‖p‖ = 1) (hx : ‖x‖ = 1) (hn : x ≠ p)
    {η : ℝ} (hη : 0 < η) (h₂ : η ≤ 2) :
    let e := fun y : E => ‖y + p‖
    let orbit := fun n : ℕ => (step p η)^[n] x
    (∀ k, orbit k = -p → ∀ m, orbit (m + k) = -p) ∧
      ((∀ n, orbit n ≠ -p) →
        Tendsto (fun n => e (orbit (n + 1)) / e (orbit n)) atTop (𝓝 |1 - η|) ∧
        (η = 1 → Tendsto (fun n => e (orbit (n + 1)) / e (orbit n) ^ 3) atTop (𝓝 (1 / 2))) ∧
        (η = 2 → Tendsto (fun n : ℕ => (n : ℝ) * e (orbit n) ^ 2) atTop (𝓝 (1 / 6)))) := by
  dsimp only
  constructor
  · intro k hk m
    have hfixed : step p η (-p) = -p :=
      (step_fixed_iff hp (by simpa only [norm_neg] using hp) η).2 (Or.inr (Or.inr rfl))
    rw [Function.iterate_add_apply, hk, Function.iterate_fixed hfixed]
  · intro hnever
    let orbit := fun n : ℕ => (step p η)^[n] x
    have hstep (n : ℕ) : orbit (n + 1) = step p η (orbit n) :=
      Function.iterate_succ_apply' _ n _
    have hu (n : ℕ) : ‖orbit n‖ = 1 :=
      SphericalHeightBasin.orbit_unit hx η n
    have hs := SphericalHeightBasin.tendsto_south hp hx hn hη h₂
    have herror : Tendsto (fun n => ‖orbit n + p‖) atTop (𝓝 0) := by
      have hc : Continuous (fun y : E => ‖y + p‖) :=
        continuous_norm.comp (continuous_id.add continuous_const)
      simpa only [Function.comp_def, orbit, neg_add_cancel, norm_zero] using
        (hc.continuousAt (x := -p)).tendsto.comp hs
    have hlim : Tendsto (fun n => height p (orbit n)) atTop (𝓝 0) := by
      have ht := (herror.pow 2).const_mul (1 / 2 : ℝ)
      norm_num at ht
      refine ht.congr fun n => ?_
      rw [norm_sq_eq_twice_height hp (hu n)]
      ring
    have hpos (n : ℕ) : 0 < height p (orbit n) := by
      have he : 0 < ‖orbit n + p‖ :=
        norm_pos_iff.mpr (fun hz => hnever n (eq_neg_of_add_eq_zero_left hz))
      nlinarith [norm_sq_eq_twice_height hp (hu n), sq_pos_of_pos he]
    refine ⟨norm_rate (x := orbit) (η := η) hp hu hstep hlim hpos, ?_, ?_⟩
    · rintro rfl
      exact cubic_norm_rate (x := orbit) hp hu hstep hlim hpos
    · rintro rfl
      exact critical_norm_rate (x := orbit) hp hu hstep hlim hpos

end

end D5.S3.Geometry.Riemannian.SphericalHeightRates
