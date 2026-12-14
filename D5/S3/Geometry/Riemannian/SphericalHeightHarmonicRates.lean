/- GID: D5/S3/Geometry/Riemannian/SphericalHeightHarmonicRates
   generality: G
   mirror-B: D5/B/S3/Geometry/Riemannian/SphericalHeightHarmonicRates
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Analysis.Asymptotics.SpecificAsymptotics]
   utility: none
   digest: Sharp long-time rates for normalized spherical height descent with harmonic steps. -/

import D5.S3.Geometry.Riemannian.SphericalHeightHarmonicBasin
import D5.S3.Geometry.Riemannian.SphericalHeightRates
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Reciprocal square error and the threshold at one half. -/

open Filter Finset Real Set Asymptotics
open scoped InnerProductSpace Topology

namespace D5.S3.Geometry.Riemannian.SphericalHeightHarmonicRates

open SphericalHeightHarmonicBasin SphericalHeightBasin

open private time_pos time_tendsto stepSize_mem stepSize_tendsto unit_orbit
  radius_orbit_succ inner_step_bound inner_orbit error_sq
  from D5.S3.Geometry.Riemannian.SphericalHeightHarmonicBasin
open private height stepDenom stepNumer height_step norm_sq_eq_twice_height
  from D5.S3.Geometry.Riemannian.SphericalHeightRates
open private reversalRadius_bounds from D5.S3.Geometry.Riemannian.SphericalHeightBasin

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def a (c N : ℝ) (n : ℕ) : ℝ := stepSize c N n - 1

private def product (c N : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => ((a c N n) ^ 2)⁻¹ * product c N n

private theorem a_pos {c N : ℝ} (hc : 0 ≤ c) (hN : c < N) (n : ℕ) :
    0 < a c N n :=
  sub_pos.mpr (stepSize_mem hc hN n).1

private theorem product_pos {c N : ℝ} (hc : 0 ≤ c) (hN : c < N) (n : ℕ) :
    0 < product c N n := by
  induction n with
  | zero => exact zero_lt_one
  | succ n ih => exact mul_pos (inv_pos.mpr (pow_pos (a_pos hc hN n) 2)) ih

private theorem time_succ (N : ℝ) (n : ℕ) : time N (n + 1) = time N n + 1 := by
  simp only [time, Nat.cast_add, Nat.cast_one]
  ring

private theorem summable_time_rpow {N s : ℝ} (hN : 0 < N) (hs : s < -1) :
    Summable (fun n => time N n ^ s) := by
  refine (Real.summable_nat_rpow.2 hs).of_norm_bounded_eventually ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have ht : (n : ℝ) ≤ time N n := by unfold time; linarith
  rw [Real.norm_of_nonneg (rpow_nonneg (hn'.le.trans ht) _)]
  exact rpow_le_rpow_of_nonpos hn' ht (by linarith)

private theorem log_one_add_error {z : ℝ} (hz : |z| ≤ 1 / 2) :
    |log (1 + z) - z| ≤ 2 * z ^ 2 := by
  have h := abs_log_sub_add_sum_range_le (x := -z) (by rw [abs_neg]; linarith) 1
  norm_num [Finset.sum_range_succ, abs_neg, sub_neg_eq_add, sub_eq_add_neg,
    ← sq_abs] at h
  calc
    _ ≤ |z| ^ 2 / (1 - |z|) := by simpa [sub_eq_add_neg, add_comm, sq_abs] using h
    _ ≤ 2 * z ^ 2 := by
      rw [sq_abs, div_le_iff₀ (by linarith)]
      nlinarith only [mul_nonneg (sq_nonneg z) (show 0 ≤ 1 - 2 * |z| by linarith)]

private theorem product_limit {c N : ℝ} (hc : 0 ≤ c) (hN : c < N) :
    ∃ K : ℝ, 0 < K ∧ Tendsto (fun n => product c N n / time N n ^ (2 * c)) atTop (𝓝 K) := by
  let L := fun n => log (product c N n / time N n ^ (2 * c))
  let d := fun n => L (n + 1) - L n
  have hN0 := hc.trans_lt hN
  have hL (n : ℕ) : L n = log (product c N n) - 2 * c * log (time N n) := by
    exact (log_div (product_pos hc hN n).ne' (rpow_pos_of_pos (time_pos hc hN n) _).ne').trans
      (by rw [log_rpow (time_pos hc hN n)])
  have hd (n : ℕ) :
      d n = -2 * log (1 - c / time N n) - (2 * c) * log (1 + 1 / time N n) := by
    have ht := time_pos hc hN n
    have ha : a c N n = 1 - c / time N n := by unfold a stepSize; ring
    have ht' : time N (n + 1) = (1 + 1 / time N n) * time N n := by
      rw [time_succ]
      field_simp
    change L (n + 1) - L n = _
    rw [hL, hL, product, log_mul (inv_ne_zero (pow_ne_zero _ (a_pos hc hN n).ne'))
      (product_pos hc hN n).ne', log_inv, log_pow, ha, ht',
      log_mul (by positivity) ht.ne']
    ring
  have hsum : Summable d := by
    refine ((summable_time_rpow hN0 (s := -2) (by norm_num)).mul_left
      (4 * c ^ 2 + 4 * c)).of_norm_bounded_eventually ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [(time_tendsto N).eventually_ge_atTop (2 * c + 2)] with n hn
    have ht := time_pos hc hN n
    have hb : |-(c / time N n)| ≤ 1 / 2 := by
      rw [abs_neg, abs_of_nonneg (div_nonneg hc ht.le), div_le_iff₀ ht]
      linarith
    have hb' : |1 / time N n| ≤ 1 / 2 := by
      rw [abs_of_pos (one_div_pos.mpr ht), div_le_iff₀ ht]
      linarith
    have h1 := log_one_add_error hb
    have h2 := log_one_add_error hb'
    rw [← sub_eq_add_neg] at h1
    have hs : d n =
        -2 * (log (1 - c / time N n) - -(c / time N n)) -
          (2 * c) * (log (1 + 1 / time N n) - 1 / time N n) := by
      rw [hd]
      ring
    rw [Real.norm_eq_abs, hs]
    calc
      _ ≤ |-2 * (log (1 - c / time N n) - -(c / time N n))| +
          |(2 * c) * (log (1 + 1 / time N n) - 1 / time N n)| := abs_sub _ _
      _ ≤ 2 * (2 * (-(c / time N n)) ^ 2) +
          (2 * c) * (2 * (1 / time N n) ^ 2) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ 2 * c by positivity)]
        norm_num only [abs_neg, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
        gcongr
      _ = _ := by
        rw [rpow_neg ht.le, rpow_two]
        field_simp
        ring
  have hs : Tendsto L atTop (𝓝 (L 0 + ∑' n, d n)) := by
    apply (tendsto_const_nhds.add hsum.hasSum.tendsto_sum_nat).congr
    intro n
    change L 0 + (∑ i ∈ range n, (L (i + 1) - L i)) = L n
    rw [Finset.sum_range_sub]
    ring
  refine ⟨exp (L 0 + ∑' n, d n), exp_pos _, ?_⟩
  refine (continuous_exp.continuousAt.tendsto.comp hs).congr fun n => ?_
  exact exp_log (div_pos (product_pos hc hN n) (rpow_pos_of_pos (time_pos hc hN n) _))

private theorem reciprocal_error_increment {p x : E} {c N : ℝ} (hp : ‖p‖ = 1)
    (hx : ‖x‖ = 1) (hn : x ≠ p) (hc : 0 ≤ c) (hN : c < N)
    (hnever : ∀ n, orbit p x c N n ≠ -p) :
    let y := fun n => (‖orbit p x c N n + p‖ ^ 2)⁻¹
    Tendsto (fun n => y (n + 1) - ((a c N n) ^ 2)⁻¹ * y n) atTop (𝓝 6) := by
  let h := fun n => height p (orbit p x c N n)
  let η := stepSize c N
  let A := a c N
  let D := fun n => stepDenom (η n) (h n)
  let B := fun n => stepNumer (η n) (h n)
  let U := fun n => D n * (D n + B n)
  let V := fun n => (2 - h n) * (A n - η n * h n) ^ 2
  let F := fun n => η n ^ 2 * (2 - h n) * (1 + B n / (D n + 1)) - 1 + η n * (2 - h n)
  let G := fun n => -(A n) ^ 2 - 4 * A n * η n +
    (2 * η n ^ 2 + 2 * A n * η n) * h n - η n ^ 2 * h n ^ 2
  have hs := (south_basin hp hx hn hc hN).1
  have hh : Tendsto h atTop (𝓝 0) := by
    have ht := (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := p)).inner hs)
    simpa [h, height, inner_neg_right, real_inner_self_eq_norm_sq, hp] using ht
  have he := stepSize_tendsto c N
  have ha : Tendsto A atTop (𝓝 1) := by
    change Tendsto (fun n => stepSize c N n - 1) atTop (𝓝 1)
    convert he.sub_const 1 using 1
    norm_num
  have hD : Tendsto D atTop (𝓝 1) := by
    convert ((tendsto_const_nhds (x := (1 : ℝ))).add
      ((he.pow 2).mul (hh.mul ((tendsto_const_nhds (x := (2 : ℝ))).sub hh)))).sqrt using 1
    all_goals first | rfl | simp
  have hB : Tendsto B atTop (𝓝 1) := by
    convert ((tendsto_const_nhds (x := (1 : ℝ))).sub hh).add
      (he.mul (hh.mul ((tendsto_const_nhds (x := (2 : ℝ))).sub hh))) using 1
    all_goals first | rfl | simp
  have hF : Tendsto F atTop (𝓝 15) := by
    have hw := (tendsto_const_nhds (x := (2 : ℝ))).sub hh
    have hr := hB.div (hD.add_const 1) (by norm_num)
    convert ((((he.pow 2).mul hw).mul (hr.const_add 1)).sub_const 1).add (he.mul hw) using 1
    norm_num
  have hG : Tendsto G atTop (𝓝 (-9)) := by
    convert (((ha.pow 2).neg.sub ((ha.const_mul 4).mul he)).add
      ((((he.pow 2).const_mul 2).add ((ha.const_mul 2).mul he)).mul hh)).sub
      ((he.pow 2).mul (hh.pow 2)) using 1
    norm_num
  have hV : Tendsto V atTop (𝓝 2) := by
    convert ((tendsto_const_nhds (x := (2 : ℝ))).sub hh).mul ((ha.sub (he.mul hh)).pow 2) using 1
    norm_num
  have hβ : Tendsto (fun n => (A n ^ 2 * F n - G n) / (2 * A n ^ 2 * V n)) atTop (𝓝 6) := by
    convert (((ha.pow 2).mul hF).sub hG).div (((ha.pow 2).const_mul 2).mul hV)
      (by norm_num) using 1
    norm_num
  refine hβ.congr' ?_
  filter_upwards [hV.eventually_ne (by norm_num : (2 : ℝ) ≠ 0),
    hB.eventually (lt_mem_nhds (show (-1 : ℝ) < 1 by norm_num))] with n hv hb
  have hstep := height_step (p := p) (x := orbit p x c N n) hp (unit_orbit hx c N n) (η n)
  have hd : 1 ≤ D n := hstep.1
  have hd2 : D n ^ 2 = 1 + η n ^ 2 * (h n * (2 - h n)) := by
    have hb := abs_le.mp (show |⟪p, orbit p x c N n⟫_ℝ| ≤ 1 by
      simpa [hp, unit_orbit hx c N n] using abs_real_inner_le_norm p (orbit p x c N n))
    exact sq_sqrt (by have : 0 ≤ h n * (2 - h n) := mul_nonneg
                        (by dsimp [h, height]; linarith [hb.1]) (by dsimp [h, height]; linarith [hb.2])
                      positivity)
  have hA : A n = η n - 1 := rfl
  have hB' : B n = 1 - h n + η n * (h n * (2 - h n)) := rfl
  have hdiff : D n ^ 2 - B n ^ 2 = h n * V n := by
    rw [hd2, hB']
    unfold V
    rw [hA]
    ring
  have hnext : h (n + 1) = h n * V n / U n := by
    calc
      _ = 1 - B n / D n := hstep.2
      _ = _ := by
        rw [← hdiff]
        unfold U
        field_simp [show D n ≠ 0 by linarith, show D n + B n ≠ 0 by linarith]
        ring
  have hDr : D n - 1 = h n * (η n ^ 2 * (2 - h n) / (D n + 1)) := by
    field_simp [show D n + 1 ≠ 0 by linarith]
    linarith only [hd2]
  have hU : U n = 2 + h n * F n := by
    calc
      _ = D n ^ 2 + (D n - 1) * B n + B n := by unfold U; ring
      _ = _ := by
        rw [hd2, hDr]
        unfold F
        rw [show B n = 1 + h n * (-1 + η n * (2 - h n)) by rw [hB']; ring]
        ring
  have hV' : V n = 2 * A n ^ 2 + h n * G n := by unfold V G; ring
  have hpos : h n ≠ 0 := by
    have hp' : ‖orbit p x c N n + p‖ ≠ 0 :=
      norm_ne_zero_iff.mpr fun hz => hnever n (eq_neg_of_add_eq_zero_left hz)
    have heq : ‖orbit p x c N n + p‖ ^ 2 = 2 * h n := norm_sq_eq_twice_height hp (unit_orbit hx c N n)
    exact fun hz => (pow_ne_zero 2 hp') (by simp [heq, hz])
  have hAp : A n ≠ 0 := (a_pos hc hN n).ne'
  have hUp : U n ≠ 0 := (mul_pos (by linarith : 0 < D n) (by linarith : 0 < D n + B n)).ne'
  change _ = (‖orbit p x c N (n + 1) + p‖ ^ 2)⁻¹ - (A n ^ 2)⁻¹ * (‖orbit p x c N n + p‖ ^ 2)⁻¹
  rw [norm_sq_eq_twice_height hp (unit_orbit hx c N (n + 1)),
    norm_sq_eq_twice_height hp (unit_orbit hx c N n)]
  change _ = (2 * h (n + 1))⁻¹ - (A n ^ 2)⁻¹ * (2 * h n)⁻¹
  rw [hnext]
  field_simp [hAp, hpos, hv, hUp]
  linear_combination hV' - A n ^ 2 * hU


private theorem sum_increment_ratio {v H : ℕ → ℝ} {L : ℝ}
    (hH : Tendsto H atTop atTop) (hinc : ∀ n, 0 < H (n + 1) - H n)
    (hv : Tendsto (fun n => v n / (H (n + 1) - H n)) atTop (𝓝 L)) (b : ℝ) :
    Tendsto (fun n => (b + ∑ i ∈ range n, v i) / H n) atTop (𝓝 L) := by
  let w := fun n => H (n + 1) - H n
  let S := fun n => ∑ i ∈ range n, w i
  have hS (n : ℕ) : S n = H n - H 0 := Finset.sum_range_sub H n
  have hS_top : Tendsto S atTop atTop :=
    (tendsto_atTop_add_const_right atTop (-H 0) hH).congr fun n => by rw [hS, sub_eq_add_neg]
  have he : (fun n => v n - L * w n) =o[atTop] w := by
    apply (isLittleO_iff_tendsto (fun n hn => False.elim ((hinc n).ne' hn))).2
    have ht := hv.sub_const L
    rw [sub_self] at ht
    refine ht.congr fun n => ?_
    dsimp [w]
    field_simp [(hinc n).ne']
  have he' := he.sum_range (fun n => (hinc n).le) hS_top
  have hs : Tendsto (fun n => S n / H n) atTop (𝓝 1) := by
    have ht := (hH.const_div_atTop (H 0)).const_sub 1
    rw [sub_zero] at ht
    refine ht.congr' ?_
    filter_upwards [hH.eventually_ge_atTop 1] with n hn
    have hn' : H n ≠ 0 := (zero_lt_one.trans_le hn).ne'
    rw [hS, sub_div, div_self hn']
  have hd : Tendsto (fun n => (∑ i ∈ range n, (v i - L * w i)) / S n) atTop (𝓝 0) :=
    he'.tendsto_div_nhds_zero
  have h := ((hH.const_div_atTop b).add (hd.mul hs)).add (hs.const_mul L)
  norm_num at h
  refine h.congr' ?_
  filter_upwards [hS_top.eventually_ge_atTop 1] with n hn
  have hn' : S n ≠ 0 := (zero_lt_one.trans_le hn).ne'
  rw [div_mul_div_cancel₀ hn', ← Finset.mul_sum]
  change b / H n + ((∑ i ∈ range n, v i) - L * S n) / H n + L * (S n / H n) = _
  rw [sub_div, add_div]
  ring

private def primitive (s t : ℝ) : ℝ :=
  if s = 1 then log t else t ^ (1 - s) / (1 - s)

private theorem primitive_derivative {s t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x => primitive s x) (t ^ (-s)) t := by
  by_cases hs : s = 1
  · subst s
    simpa only [primitive, ite_true, rpow_neg_one] using hasDerivAt_log ht.ne'
  · have hd := (hasDerivAt_rpow_const (p := 1 - s) (Or.inl ht.ne')).div_const (1 - s)
    have hn : 1 - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs)
    have he : (1 - s) * t ^ (1 - s - 1) / (1 - s) = t ^ (-s) := by
      rw [show 1 - s - 1 = -s by ring]
      field_simp
    rw [he] at hd
    simpa only [primitive, ite_eq_right hs] using hd

private theorem primitive_increment {s N : ℝ} (hN : 0 < N) :
    let H := fun n => primitive s (time N n)
    (∀ n, 0 < H (n + 1) - H n) ∧
      Tendsto (fun n => (H (n + 1) - H n) / time N n ^ (-s)) atTop (𝓝 1) := by
  let H := fun n => primitive s (time N n)
  have hp (n : ℕ) : 0 < time N n := by unfold time; positivity
  have hm (n : ℕ) : ∃ q ∈ Ioo (time N n) (time N (n + 1)),
      H (n + 1) - H n = q ^ (-s) := by
    have hlt : time N n < time N (n + 1) := by rw [time_succ]; linarith
    obtain ⟨q, hq, he⟩ := exists_hasDerivAt_eq_slope (primitive s) (fun x => x ^ (-s)) hlt
      (fun x hx => (primitive_derivative ((hp n).trans_le hx.1)).continuousAt.continuousWithinAt)
      (fun x hx => primitive_derivative ((hp n).trans hx.1))
    refine ⟨q, hq, ?_⟩
    simpa only [H, time_succ, add_sub_cancel_left, div_one] using he.symm
  choose q hq hEq using hm
  have hqpos (n : ℕ) : 0 < q n := (hp n).trans (hq n).1
  refine ⟨fun n => hEq n ▸ rpow_pos_of_pos (hqpos n) _, ?_⟩
  have htop := time_tendsto N
  have hupper : Tendsto (fun n => (time N n + 1) / time N n) atTop (𝓝 1) := by
    have ht := (htop.const_div_atTop 1).const_add 1
    rw [add_zero] at ht
    refine ht.congr ?_
    intro n
    rw [add_div, div_self (hp n).ne']
  have hr : Tendsto (fun n => q n / time N n) atTop (𝓝 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    · intro n
      exact (le_div_iff₀ (hp n)).2 (by simpa using (hq n).1.le)
    · intro n
      exact div_le_div_of_nonneg_right (by simpa [time_succ] using (hq n).2.le) (hp n).le
  have ht := (Real.continuousAt_rpow_const 1 (-s) (Or.inl one_ne_zero)).tendsto.comp hr
  rw [one_rpow] at ht
  refine ht.congr fun n => ?_
  change (q n / time N n) ^ (-s) = _
  rw [div_rpow (hqpos n).le (hp n).le, hEq]

private theorem time_pow_ratio {N s : ℝ} (hN : 0 < N) :
    Tendsto (fun n => time N (n + 1) ^ s / time N n ^ s) atTop (𝓝 1) := by
  have hp (n : ℕ) : 0 < time N n := by unfold time; positivity
  have h : Tendsto (fun n => time N (n + 1) / time N n) atTop (𝓝 1) := by
    have ht := ((time_tendsto N).const_div_atTop 1).const_add 1
    rw [add_zero] at ht
    refine ht.congr ?_
    intro n
    rw [time_succ, add_div, div_self (hp n).ne']
  have hh := (Real.continuousAt_rpow_const 1 s (Or.inl one_ne_zero)).tendsto.comp h
  rw [one_rpow] at hh
  refine hh.congr fun n => ?_
  exact div_rpow (hp (n + 1)).le (hp n).le _

private theorem normalized_reciprocal {c N : ℝ} (hc : 0 ≤ c) (hN : c < N)
    {y : ℕ → ℝ} (hy : ∀ n, 0 < y n)
    (hβ : Tendsto (fun n => y (n + 1) - (a c N n ^ 2)⁻¹ * y n) atTop (𝓝 6)) :
    (c < 1 / 2 → Tendsto (fun n => time N n / y n) atTop (𝓝 ((1 - 2 * c) / 6))) ∧
    (c = 1 / 2 → Tendsto (fun n => time N n * log (time N n) / y n) atTop (𝓝 (1 / 6))) ∧
    (1 / 2 < c → ∃ C : ℝ, 0 < C ∧ Tendsto (fun n => time N n ^ (2 * c) / y n) atTop (𝓝 C)) := by
  let s := 2 * c
  let P := product c N
  let z := fun n => y n / P n
  let v := fun n => z (n + 1) - z n
  let β := fun n => y (n + 1) - (a c N n ^ 2)⁻¹ * y n
  have hN0 := hc.trans_lt hN
  obtain ⟨K, hK, hP⟩ := product_limit hc hN
  have hv (n : ℕ) : v n = β n / P (n + 1) := by
    have ha := (a_pos hc hN n).ne'
    have hp := (product_pos hc hN n).ne'
    unfold v z β P
    rw [product]
    field_simp [ha, hp]
    <;> ring
  have hP' : Tendsto (fun n => P (n + 1) / time N n ^ s) atTop (𝓝 K) := by
    have h := (hP.comp (tendsto_add_atTop_nat 1)).mul (time_pow_ratio (s := s) hN0)
    rw [mul_one] at h
    refine h.congr fun n => ?_
    change P (n + 1) / time N (n + 1) ^ s * (time N (n + 1) ^ s / time N n ^ s) = _
    rw [div_mul_div_cancel₀ (rpow_pos_of_pos (time_pos hc hN (n + 1)) s).ne']
  have hvw : Tendsto (fun n => v n / time N n ^ (-s)) atTop (𝓝 (6 / K)) := by
    refine (hβ.div hP' hK.ne').congr fun n => ?_
    change β n / (P (n + 1) / time N n ^ s) = v n / time N n ^ (-s)
    rw [hv, rpow_neg (time_pos hc hN n).le]
    field_simp [(product_pos hc hN (n + 1)).ne',
      (rpow_pos_of_pos (time_pos hc hN n) s).ne']
  let H := fun n => primitive s (time N n)
  obtain ⟨hi, hi'⟩ := primitive_increment (s := s) hN0
  have hsum (hH : Tendsto H atTop atTop) :
      Tendsto (fun n => y n / (time N n ^ s * H n)) atTop (𝓝 6) := by
    have hw : Tendsto (fun n => v n / (H (n + 1) - H n)) atTop (𝓝 (6 / K)) := by
      have h := hvw.div hi' one_ne_zero
      rw [div_one] at h
      refine h.congr fun n => ?_
      change (v n / time N n ^ (-s)) / ((H (n + 1) - H n) / time N n ^ (-s)) = _
      field_simp [(hi n).ne', (rpow_pos_of_pos (time_pos hc hN n) (-s)).ne']
    have ht := sum_increment_ratio hH hi hw (z 0)
    have ht' : Tendsto (fun n => z n / H n) atTop (𝓝 (6 / K)) := by
      refine ht.congr fun n => ?_
      change (z 0 + ∑ i ∈ range n, (z (i + 1) - z i)) / H n = _
      rw [Finset.sum_range_sub]
      congr 1
      ring
    have h := ht'.mul hP
    rw [div_mul_cancel₀ _ hK.ne'] at h
    refine h.congr' ?_
    filter_upwards [hH.eventually_ge_atTop 1] with n hn
    change y n / P n / H n * (P n / time N n ^ s) = _
    field_simp [(product_pos hc hN n).ne', (rpow_pos_of_pos (time_pos hc hN n) s).ne',
      (zero_lt_one.trans_le hn).ne']
    exact mul_div_cancel_right₀ _ (product_pos hc hN n).ne'
  refine ⟨?_, ?_, ?_⟩
  · intro hl
    have hlt : s < 1 := by dsimp [s]; linarith
    have hH : Tendsto H atTop atTop := by
      unfold H primitive
      simp only [hlt.ne, ite_false]
      exact ((tendsto_rpow_atTop (sub_pos.mpr hlt)).comp (time_tendsto N)).atTop_div_const
        (sub_pos.mpr hlt)
    have ht := ((hsum hH).inv₀ (by norm_num : (6 : ℝ) ≠ 0)).const_mul (1 - s)
    refine ht.congr fun n => ?_
    dsimp only [H, primitive]
    rw [ite_eq_right hlt.ne, ← mul_div_assoc, ← rpow_add (time_pos hc hN n)]
    rw [show s + (1 - s) = 1 by ring, rpow_one]
    field_simp [(hy n).ne', sub_ne_zero.mpr (Ne.symm hlt.ne)]
  · intro he
    have h1 : s = 1 := by dsimp [s]; linarith
    have hH : Tendsto H atTop atTop := by
      simpa [H, primitive, h1, Function.comp_def] using tendsto_log_atTop.comp (time_tendsto N)
    have ht := (hsum hH).inv₀ (by norm_num : (6 : ℝ) ≠ 0)
    simpa [H, primitive, h1, inv_div, one_div] using ht
  · intro hl
    have hs : -s < -1 := by dsimp [s]; linarith
    have hsumv : Summable v := by
      refine ((summable_time_rpow hN0 hs).mul_left (6 / K + 1)).of_norm_bounded_eventually ?_
      rw [Nat.cofinite_eq_atTop]
      filter_upwards [hvw.eventually (gt_mem_nhds (show 6 / K < 6 / K + 1 by linarith)),
        hvw.eventually (lt_mem_nhds (show 0 < 6 / K by positivity))] with n hn hn'
      have hw := rpow_pos_of_pos (time_pos hc hN n) (-s)
      have hv0 : 0 ≤ v n := by
        have := (lt_div_iff₀ hw).mp hn'
        simpa only [zero_mul] using this.le
      rw [Real.norm_of_nonneg hv0]
      exact (div_le_iff₀ hw).1 hn.le
    let Z := z 0 + ∑' i, v i
    have hZ : Tendsto z atTop (𝓝 Z) := by
      refine (tendsto_const_nhds.add hsumv.hasSum.tendsto_sum_nat).congr fun n => ?_
      change z 0 + (∑ i ∈ range n, (z (i + 1) - z i)) = z n
      rw [Finset.sum_range_sub]
      ring
    have hvpos : ∀ᶠ n in atTop, 0 < v n := by
      filter_upwards [hβ.eventually (lt_mem_nhds (show (0 : ℝ) < 6 by norm_num))] with n hn
      exact hv n ▸ div_pos hn (product_pos hc hN (n + 1))
    obtain ⟨m, hm⟩ := eventually_atTop.1 hvpos
    have hmono : Monotone (fun n => z (m + n)) :=
      monotone_nat_of_le_succ fun n => sub_nonneg.mp (hm _ (Nat.le_add_right m n)).le
    have hZpos : 0 < Z :=
      (div_pos (hy m) (product_pos hc hN m)).trans_le
        (hmono.ge_of_tendsto (hZ.comp (tendsto_add_atTop_nat m) |>.congr fun n => by
          simp [Nat.add_comm]) 0)
    refine ⟨(Z * K)⁻¹, inv_pos.mpr (mul_pos hZpos hK), ?_⟩
    refine ((hZ.mul hP).inv₀ (mul_ne_zero hZpos.ne' hK.ne')).congr fun n => ?_
    dsimp only [z, P]
    field_simp [(hy n).ne', (product_pos hc hN n).ne',
      (rpow_pos_of_pos (time_pos hc hN n) s).ne']


/-- The three sharp long-time rates for a harmonic-step orbit of everywhere positive error. -/
theorem south_convergence_rates {p x : E} {c N : ℝ} (hp : ‖p‖ = 1) (hx : ‖x‖ = 1)
    (hn : x ≠ p) (hc : 0 ≤ c) (hN : c < N) :
    let e := fun n => ‖orbit p x c N n + p‖
    (∀ n, 0 < e n) →
      (c < 1 / 2 → Tendsto (fun n => time N n * e n ^ 2) atTop (𝓝 ((1 - 2 * c) / 6))) ∧
      (c = 1 / 2 → Tendsto (fun n => time N n * log (time N n) * e n ^ 2) atTop (𝓝 (1 / 6))) ∧
      (1 / 2 < c → ∃ C : ℝ, 0 < C ∧ Tendsto (fun n => time N n ^ c * e n) atTop (𝓝 C)) := by
  intro e he
  have hnever (n : ℕ) : orbit p x c N n ≠ -p := by
    intro hs
    have h := he n
    simp [e, hs] at h
  let y := fun n => (e n ^ 2)⁻¹
  have hy (n : ℕ) : 0 < y n := inv_pos.mpr (pow_pos (he n) 2)
  obtain ⟨hl, hm, hh⟩ := normalized_reciprocal hc hN hy
    (reciprocal_error_increment hp hx hn hc hN hnever)
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · simpa only [y, div_inv_eq_mul] using hl h
  · simpa only [y, div_inv_eq_mul] using hm h
  · obtain ⟨C, hC, hlim⟩ := hh h
    refine ⟨√C, sqrt_pos.mpr hC, (hlim.sqrt).congr fun n => ?_⟩
    rw [show 2 * c = c + c by ring, rpow_add (time_pos hc hN n), show y n = (e n ^ 2)⁻¹ from rfl,
      div_inv_eq_mul, ← pow_two, ← mul_pow, sqrt_sq (mul_nonneg (rpow_nonneg (time_pos hc hN n).le _) (he n).le)]

private theorem error_le_radius {p x : E} (hp : ‖p‖ = 1) (hx : ‖x‖ = 1) :
    ‖x + p‖ ≤ radius p x := by
  let r := radius p x
  have h0 : 0 ≤ r := arccos_nonneg _
  have hπ : r ≤ π := arccos_le_pi _
  have hsin : 0 ≤ sin (r / 2) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos])
  have hcos : cos r = 1 - 2 * sin (r / 2) ^ 2 := by
    conv_lhs => rw [show r = 2 * (r / 2) by ring]
    exact cos_two_mul_eq_one_sub _
  have h := error_sq hp hx
  change ‖x + p‖ ^ 2 = 2 - 2 * cos r at h
  rw [hcos] at h
  have he : ‖x + p‖ = 2 * sin (r / 2) := by
    nlinarith only [h, norm_nonneg (x + p), hsin]
  rw [he]
  linarith [sin_le (show 0 ≤ r / 2 by linarith)]

/-- In the summable regime, actual nonlanding meridian starts have arbitrarily small
positive limiting coefficients at fixed schedule parameters. -/
theorem exists_small_coefficient {p u : E} {c N : ℝ} (hp : ‖p‖ = 1)
    (hu : ‖u‖ = 1) (hpu : ⟪p, u⟫_ℝ = 0) (hc : 1 / 2 < c) (hN : c < N)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ x : E, ‖x‖ = 1 ∧ x ≠ p ∧ (∀ n, 0 < ‖orbit p x c N n + p‖) ∧
      ∃ C : ℝ, 0 < C ∧ C < ε ∧
        Tendsto (fun n => time N n ^ c * ‖orbit p x c N n + p‖) atTop (𝓝 C) := by
  have hc0 : 0 ≤ c := by linarith
  obtain ⟨K, hK, hlim⟩ := product_limit hc0 hN
  let b := reversalRadius (stepSize c N 0)
  let r := min b (ε * √K) / 2
  let x := meridian p u r
  have hb := reversalRadius_bounds (stepSize_mem hc0 hN 0).1
  have hK' := sqrt_pos.mpr hK
  have hm : 0 < min b (ε * √K) := lt_min hb.1 (mul_pos hε hK')
  have hr0 : 0 < r := half_pos hm
  have hmin : r < min b (ε * √K) := by dsimp [r]; linarith
  have hrb : r < b := hmin.trans_le (min_le_left ..)
  have hrε : r < ε * √K := hmin.trans_le (min_le_right ..)
  have hrπ : r < π := by linarith [show r < reversalRadius (stepSize c N 0) from hrb, hb.2, pi_pos]
  have hx : ‖x‖ = 1 := meridian_unit hp hu hpu r
  have hrad : radius p x = r := radius_meridian hp hpu ⟨hr0.le, hrπ.le⟩
  have hn : x ≠ p := by
    intro he
    rw [he] at hrad
    have hh : radius p p = π := by simp [radius, real_inner_self_eq_norm_sq, hp]
    exact hrπ.ne (hrad.symm.trans hh)
  have hi := inner_orbit hp hx hc0 hN (m := 0) (hrad ▸ (show r ∈ Ioo 0 b from ⟨hr0, hrb⟩))
  simp only [Nat.zero_add] at hi
  let ρ := fun n => radius p (orbit p x c N n)
  have hpos (n : ℕ) : 0 < ‖orbit p x c N n + p‖ := by
    apply norm_pos_iff.mpr
    intro hz
    have hs := eq_neg_of_add_eq_zero_left hz
    have he : ρ n = 0 := by simp [ρ, hs, radius, real_inner_self_eq_norm_sq, hp]
    exact (hi n).1.ne' he
  obtain ⟨C, hC, hC_lim⟩ := ((south_convergence_rates hp hx hn hc0 hN) hpos).2.2 hc
  have hp_sqrt (n : ℕ) : √(product c N (n + 1)) = √(product c N n) / a c N n := by
    rw [product, sqrt_mul (inv_nonneg.mpr (sq_nonneg _)), sqrt_inv,
      sqrt_sq (a_pos hc0 hN n).le, inv_mul_eq_div]
  have hbound (n : ℕ) : √(product c N n) * ρ n ≤ r := by
    induction n with
    | zero => simpa [product, ρ, orbit] using hrad.le
    | succ n ih =>
      have hs : ρ (n + 1) < a c N n * ρ n := by
        change radius p (orbit p x c N (n + 1)) < _
        rw [radius_orbit_succ hp hx hc0 hN]
        exact (inner_step_bound hc0 hN n (hi n)).2
      have hp' := sqrt_pos.mpr (product_pos hc0 hN (n + 1))
      calc
        _ ≤ √(product c N (n + 1)) * (a c N n * ρ n) :=
          mul_le_mul_of_nonneg_left hs.le hp'.le
        _ = √(product c N n) * ρ n := by
          rw [hp_sqrt]
          field_simp [(a_pos hc0 hN n).ne']
        _ ≤ r := ih
  have hprod_lim : Tendsto (fun n => √(product c N n) / time N n ^ c) atTop (𝓝 √K) := by
    refine hlim.sqrt.congr fun n => ?_
    rw [sqrt_div (product_pos hc0 hN n).le, show 2 * c = c + c by ring,
      rpow_add (time_pos hc0 hN n), ← pow_two, sqrt_sq (rpow_nonneg (time_pos hc0 hN n).le _)]
  have hfinal : √K * C ≤ r := by
    apply le_of_tendsto (hprod_lim.mul hC_lim)
    filter_upwards with n
    change √(product c N n) / time N n ^ c * (time N n ^ c * ‖orbit p x c N n + p‖) ≤ r
    rw [← mul_assoc, div_mul_cancel₀ _ (rpow_pos_of_pos (time_pos hc0 hN n) c).ne']
    exact (mul_le_mul_of_nonneg_left (error_le_radius hp (unit_orbit hx c N n)) (sqrt_nonneg _)).trans (hbound n)
  exact ⟨x, hx, hn, hpos, C, hC, (lt_of_mul_lt_mul_left (hfinal.trans_lt (by rwa [mul_comm])) hK'.le), hC_lim⟩

end

end D5.S3.Geometry.Riemannian.SphericalHeightHarmonicRates
