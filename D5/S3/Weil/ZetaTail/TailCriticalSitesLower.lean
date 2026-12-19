/- GID: D5/S3/Weil/ZetaTail/TailCriticalSitesLower
   generality: G
   mirror-B: D5/B/S3/Weil/ZetaTail/TailCriticalSitesLower
   mirror-E: none(waiver:noncomputational-measure-estimate)
   anchors: []
   utility: none
   digest: The critical strict tail has an inverse-square readout distortion floor under a bounded normalized site budget. -/

import D5.S3.Weil.ZetaTail.TailAdaptiveSites
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! A local weighted-window bound and allocation across dyadic logarithmic bands
give the critical site lower bound. -/

namespace D5.S3.Weil.ZetaTail.TailCriticalSitesLower

open D5.S3.Weil.ZetaTail.PositiveOrdinateLaw
open D5.S3.Weil.ZetaTail.TailAdaptiveSites (reference_moment_upper)
open D5.S3.Weil.ZetaAnalytic.RiemannPoissonDensity (zeroCountingMeasure)
open D5.S3.Weil.ZeroData.ActualReciprocalSquareBounds (firstLiMass firstLiMass_pos)
open D5.S3.Weil.ZeroData.CumulativeRvmError (cumulative_rvm_error)
open D5.S3.Weil.ZeroData.UnconditionalCanonicalZeroData (zetaZeroData)
open Filter Finset MeasureTheory Set Topology
open scoped ENNReal

private theorem weighted_window {u v : ℝ} (hu : 1 < u) :
    (∫⁻ x in Ioc u v, ENNReal.ofReal (x / Real.log x ^ (3 : ℕ)) ∂referenceLaw) ≤
      ENNReal.ofReal ((2 / firstLiMass) / (u * Real.log u ^ (3 : ℕ))) *
        (Zeta23.Ncount u v : ℝ≥0∞) := by
  let c := 2 / firstLiMass
  let f := fun x : ℝ => ENNReal.ofReal (c * (1 / (x ^ 2 + 1 / 4)))
  let g := fun x : ℝ => ENNReal.ofReal (x / Real.log x ^ (3 : ℕ))
  let a := ENNReal.ofReal (c / (u * Real.log u ^ (3 : ℕ)))
  let ν := zeroCountingMeasure zetaZeroData
  change (∫⁻ x in Ioc u v, g x ∂(ν.restrict (Ioi 0)).withDensity f) ≤ _
  have hf : Measurable f := by dsimp [f, c]; fun_prop
  have hg : Measurable g := by dsimp [g]; fun_prop
  rw [setLIntegral_withDensity_eq_setLIntegral_mul _ hf hg measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc]
  have hsub : Ioc u v ⊆ Ioi (0 : ℝ) := by
    intro x hx
    exact (zero_lt_one.trans hu).trans hx.1
  rw [inter_eq_left.mpr hsub]
  have hc : 0 ≤ c := by dsimp [c]; positivity [firstLiMass_pos]
  have hdom : ∀ᵐ x ∂ν.restrict (Ioc u v), (f * g) x ≤ a := by
    filter_upwards [ae_restrict_mem (μ := ν) measurableSet_Ioc] with x hx
    have hu0 := zero_lt_one.trans hu
    have hx0 := hu0.trans hx.1
    have hlogu := Real.log_pos hu
    have hlogux := Real.log_le_log hu0 hx.1.le
    have hlogx := hlogu.trans_le hlogux
    have hdx : 0 < x ^ 2 + 1 / 4 := by positivity
    have hdz : 0 < Real.log x ^ (3 : ℕ) := by positivity
    have hdorder : u * Real.log u ^ (3 : ℕ) ≤ x * Real.log x ^ (3 : ℕ) :=
      mul_le_mul hx.1.le (pow_le_pow_left₀ hlogu.le hlogux 3) (by positivity) hx0.le
    have hsq : x ^ 2 ≤ x ^ 2 + 1 / 4 := by linarith
    have hrec : 1 / (x ^ 2 + 1 / 4) ≤ 1 / x ^ 2 :=
      one_div_le_one_div_of_le (by positivity) hsq
    have hprod : ((c * (1 / (x ^ 2 + 1 / 4))) * (x / Real.log x ^ (3 : ℕ))) ≤
        c / (x * Real.log x ^ (3 : ℕ)) := by
      calc
        _ ≤ (c * (1 / x ^ 2)) * (x / Real.log x ^ (3 : ℕ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrec hc) (by positivity)
        _ = _ := by field_simp
    simp only [a, f, g, Pi.mul_apply, ← ENNReal.ofReal_mul (by positivity : 0 ≤ c * (1 / (x ^ 2 + 1 / 4)))]
    exact ENNReal.ofReal_le_ofReal
      (hprod.trans (div_le_div_of_nonneg_left hc (by positivity) hdorder))
  calc
    _ ≤ ∫⁻ _ in Ioc u v, a ∂ν := lintegral_mono_ae hdom
    _ = _ := by
      rw [lintegral_const, Measure.restrict_apply_univ]
      change a * (Measure.sum fun n => (zetaZeroData.multiplicity n : ℝ≥0∞) • Measure.dirac (zetaZeroData.zero n).im)
        (Ioc u v) = _
      rw [count_on_window]

private theorem main_term_increment_upper {a u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    v * (Real.log v - a - 1) - u * (Real.log u - a - 1) ≤
      (v - u) * (Real.log v - a) := by
  have hv := hu.trans_le huv
  have hd := Real.log_le_sub_one_of_pos (div_pos hv hu)
  rw [Real.log_div hv.ne' hu.ne'] at hd
  have h := mul_le_mul_of_nonneg_left hd hu.le
  have hcancel : u * (v / u - 1) = v - u := by field_simp
  rw [hcancel] at h
  nlinarith only [h]

private theorem interval_count_upper :
    ∃ U D : ℝ, 1 < U ∧ 0 ≤ D ∧
      ∀ u v : ℝ, U ≤ u → u ≤ v →
        (Zeta23.Ncount u v : ℝ) ≤
          (v - u) * Real.log v / (2 * Real.pi) + D * (Real.log v)^2 := by
  obtain ⟨U, D, hU, hD, herr⟩ := cumulative_rvm_error
  let a := Real.log (2 * Real.pi)
  let c := 1 / (2 * Real.pi)
  let N := fun z : ℝ => (Zeta23.Ncount 0 z : ℝ)
  let M := fun z : ℝ => c * z * (Real.log (z / (2 * Real.pi)) - 1)
  have hc : 0 < c := by dsimp [c]; positivity
  have ha : 0 ≤ a := Real.log_nonneg (by linarith [Real.pi_gt_three])
  refine ⟨U, 2 * D, hU, by positivity, ?_⟩
  intro u v hu hv
  have hu1 := hU.trans_le hu
  have hu0 := zero_lt_one.trans hu1
  have hv0 := hu0.trans_le hv
  have hlogu : 0 ≤ Real.log u := Real.log_nonneg hu1.le
  have hloguv := Real.log_le_log hu0 hv
  have hformula {z : ℝ} (hz : 0 < z) :
      M z = c * (z * (Real.log z - a - 1)) := by
    dsimp [M, a]
    rw [Real.log_div hz.ne' (by positivity : (2 * Real.pi) ≠ 0)]
    ring
  have hM : M v - M u ≤ c * ((v - u) * Real.log v) := by
    rw [hformula hu0, hformula hv0, ← mul_sub]
    apply mul_le_mul_of_nonneg_left _ hc.le
    exact (main_term_increment_upper (a := a) hu0 hv).trans
      (mul_le_mul_of_nonneg_left (sub_le_self _ ha) (sub_nonneg.mpr hv))
  have he1 : |N u - M u| ≤ D * (Real.log v)^2 :=
    (herr u hu).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlogu hloguv 2) hD)
  have he2 : |N v - M v| ≤ D * (Real.log v)^2 := herr v (hu.trans hv)
  have hN : N v = N u + (Zeta23.Ncount u v : ℝ) := by
    dsimp [N]
    exact_mod_cast Zeta23.Ncount_add hu0.le hv
  have hupper : (Zeta23.Ncount u v : ℝ) ≤
      c * ((v - u) * Real.log v) + 2 * D * (Real.log v)^2 := by
    linarith only [hM, hN, (abs_le.mp he1).1, (abs_le.mp he2).2]
  convert hupper using 1
  dsimp [c]
  ring

private theorem window_scale :
    ∃ U C : ℝ, 1 < U ∧ 0 < C ∧ ∀ u v : ℝ, U ≤ u → u ≤ v → v ≤ 2*u →
      (∫⁻ x in Ioc u v, ENNReal.ofReal (x / Real.log x ^ (3 : ℕ)) ∂referenceLaw) ≤
        ENNReal.ofReal (C * ((v-u)/u / (Real.log u)^2 + 1 / (u * Real.log u))) := by
  obtain ⟨U, D, hU, hD, hcount⟩ := interval_count_upper
  let c := 2 / firstLiMass
  let C := c * max (1 / Real.pi) (4 * D)
  have hc : 0 < c := by dsimp [c]; positivity [firstLiMass_pos]
  have hC : 0 < C :=
    mul_pos hc ((by positivity [Real.pi_pos] : 0 < 1/Real.pi).trans_le (le_max_left _ _))
  refine ⟨max U 2, C, (by norm_num : (1 : ℝ) < 2).trans_le (le_max_right _ _), hC, ?_⟩
  intro u v hu huv hv
  have huU := (le_max_left U 2).trans hu
  have hu2 := (le_max_right U 2).trans hu
  have hu1 := hU.trans_le huU
  have hu0 := zero_lt_one.trans hu1
  have hv0 := hu0.trans_le huv
  have hlogu := Real.log_pos hu1
  have hlogv := hlogu.trans_le (Real.log_le_log hu0 huv)
  have hlogs : Real.log v ≤ 2 * Real.log u := by
    have h := Real.log_le_log hv0 hv
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hu0.ne'] at h
    linarith only [h, Real.log_le_log (by norm_num : (0 : ℝ) < 2) hu2]
  have hcounts : (Zeta23.Ncount u v : ℝ) ≤ (v-u)*Real.log u*(1/Real.pi) +
      (4*D)*(Real.log u)^2 := by
    apply (hcount u v huU huv).trans
    have h1 := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hlogs (sub_nonneg.mpr huv)) (by positivity : 0 ≤ 2*Real.pi)
    have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlogv.le hlogs 2) hD
    have hnorm : (v-u)*(2*Real.log u)/(2*Real.pi) = (v-u)*Real.log u*(1/Real.pi) := by ring
    linarith only [h1,h2,hnorm]
  refine (weighted_window (v := v) hu1).trans ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hnormalized :
      (c / (u * Real.log u ^ (3 : ℕ))) * ((v-u)*Real.log u*(1/Real.pi) + (4*D)*(Real.log u)^2) =
        (c * (1/Real.pi)) * ((v-u)/u / (Real.log u)^2) +
          (c * (4*D)) * (1/(u*Real.log u)) := by field_simp
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left hcounts (by positivity)
    _ = _ := hnormalized
    _ ≤ _ := by
      rw [mul_add]
      exact add_le_add
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left _ _) hc.le) (by positivity))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right _ _) hc.le) (by positivity))

private theorem log_window_upper :
    ∃ B A : ℝ, 1 ≤ B ∧ 0 < A ∧ ∀ b v r : ℝ,
      B ≤ b → b ≤ v → 0 ≤ r → r ≤ 1/4 →
      (∫⁻ x in Ioc (Real.exp (v-r)) (Real.exp (v+r)),
        ENNReal.ofReal (x / Real.log x ^ (3 : ℕ)) ∂referenceLaw) ≤
        ENNReal.ofReal (A * (r/b^2 + Real.exp (-b/2)/b)) := by
  obtain ⟨U, C, hU, hC, hwin⟩ := window_scale
  refine ⟨max 1 (2*Real.log U), 16*C, le_max_left _ _, by positivity, ?_⟩
  intro b v r hb hv hr hr4
  have hb1 := (le_max_left 1 (2*Real.log U)).trans hb
  have hb0 : 0 < b := by linarith
  have hU0 := zero_lt_one.trans hU
  have hbU := (le_max_right 1 (2*Real.log U)).trans hb
  let a := Real.exp (v-r)
  let z := Real.exp (v+r)
  have ha0 : 0 < a := Real.exp_pos _
  have hhalf : b/2 ≤ v-r := by linarith
  have hUa : U ≤ a := (Real.log_le_iff_le_exp hU0).mp (by linarith)
  have haz : a ≤ z := Real.exp_le_exp.mpr (by linarith)
  have hratio : z/a = Real.exp (2*r) := by
    dsimp [a,z]
    rw [← Real.exp_sub]
    congr 1
    ring
  have h2r : 2*r ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hz2 : z ≤ 2*a := by
    apply (div_le_iff₀ ha0).mp
    calc
      z/a = Real.exp (2*r) := hratio
      _ ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr h2r
      _ = 2 := Real.exp_log (by norm_num)
  have hd0 : 0 ≤ 2*r := by positivity
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    (show 0 ≤ 1-2*r by linarith) hd0 (show 1-2*r+2*r=1 by ring)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, Real.exp_zero] at hconv
  have he : Real.exp (2*r) - 1 ≤ 4*r := by
    linarith only [hconv, mul_le_mul_of_nonneg_left Real.exp_one_lt_three.le hd0]
  have hwidth : (z-a)/a ≤ 4*r := by
    rw [sub_div, div_self ha0.ne', hratio]
    exact he
  have hloga : b/2 ≤ Real.log a := by dsimp [a]; simpa only [Real.log_exp] using hhalf
  have hloga0 : 0 < Real.log a := by linarith
  have harea : ((z-a)/a)/(Real.log a)^2 ≤ 16*r/b^2 := by
    calc
      _ ≤ (4*r)/(Real.log a)^2 := div_le_div_of_nonneg_right hwidth (sq_nonneg _)
      _ ≤ (4*r)/(b/2)^2 := div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ (by positivity) hloga 2)
      _ = _ := by ring
  have hresidue : 1/(a*Real.log a) ≤ 2*Real.exp (-b/2)/b := by
    calc
      _ ≤ 1/(Real.exp (b/2)*(b/2)) := one_div_le_one_div_of_le (by positivity)
        (mul_le_mul (Real.exp_le_exp.mpr hhalf) hloga (by positivity) ha0.le)
      _ = _ := by
        rw [show -b/2 = -(b/2) by ring, Real.exp_neg]
        field_simp
  apply (hwin a z hUa haz hz2).trans
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ C*(16*r/b^2 + 2*Real.exp (-b/2)/b) :=
      mul_le_mul_of_nonneg_left (add_le_add harea hresidue) hC.le
    _ = (16*C)*(r/b^2) + (2*C)*(Real.exp (-b/2)/b) := by ring
    _ ≤ _ := by
      rw [mul_add]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by linarith only [hC])
        (by positivity))

private theorem normalized_tail_close :
    ∃ W : ℝ, 1 ≤ W ∧ ∀ w ≥ W,
      |w * (∫ x in Ioi (Real.exp w), x / Real.log x ^ (3 : ℝ) ∂referenceLaw) -
        1 / (Real.pi * firstLiMass)| ≤ (1 / (Real.pi * firstLiMass)) / 10 := by
  obtain ⟨U, D, hU, hD, herr⟩ := referenceLaw_logMomentTail_twoTerms (s := 3) (by norm_num)
  let c := 1 / (Real.pi * firstLiMass)
  let a := Real.log (2 * Real.pi)
  let K := c * |a| / 2 + D
  have hc : 0 < c := by dsimp [c]; positivity [firstLiMass_pos, Real.pi_pos]
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨max 1 (max (Real.log U) (10 * K / c)), le_max_left _ _, ?_⟩
  intro w hw
  have hw1 := (le_max_left 1 _).trans hw
  have hw0 : 0 < w := zero_lt_one.trans_le hw1
  have hlogU : Real.log U ≤ w := ((le_max_left _ _).trans (le_max_right 1 _)).trans hw
  have hUexp : U ≤ Real.exp w := (Real.log_le_iff_le_exp (by linarith)).mp hlogU
  let T := ∫ x in Ioi (Real.exp w), x / Real.log x ^ (3 : ℝ) ∂referenceLaw
  have h := herr (Real.exp w) hUexp
  simp only [Real.log_exp, show 2 - (3 : ℝ) = -1 by norm_num,
    show 1 - (3 : ℝ) = -2 by norm_num, show (3 : ℝ) - 2 = 1 by norm_num,
    show (3 : ℝ) - 1 = 2 by norm_num, div_one,
    Real.rpow_neg hw0.le, Real.rpow_one, Real.rpow_two] at h
  change |T - c * (w⁻¹ - a * ((w ^ 2)⁻¹ / 2))| ≤ D * (w⁻¹ / Real.exp w) at h
  have hscaled := mul_le_mul_of_nonneg_left h hw0.le
  rw [← abs_of_pos hw0, ← abs_mul] at hscaled
  rw [abs_of_pos hw0] at hscaled
  have herror : |w * T - (c - c*a/(2*w))| ≤ D / Real.exp w := by
    convert hscaled using 1 <;> field_simp
  have hdexp : D / Real.exp w ≤ D / w :=
    div_le_div_of_nonneg_left hD hw0 (by linarith [Real.add_one_le_exp w])
  have hnorm : |(c - c*a/(2*w)) - c| = c * |a| / (2*w) := by
    rw [show c - c*a/(2*w) - c = -(c*a/(2*w)) by ring, abs_neg, abs_div,
      abs_mul, abs_of_pos hc, abs_of_pos (by positivity : 0 < 2*w)]
  have hsum : D / w + c*|a|/(2*w) = K / w := by dsimp [K]; field_simp; ring
  have hthreshold : 10 * K / c ≤ w := ((le_max_right _ _).trans (le_max_right 1 _)).trans hw
  have hsmall : K / w ≤ c / 10 := by
    have ht := (div_le_iff₀ hc).mp hthreshold
    rw [div_le_iff₀ hw0]
    nlinarith
  calc
    |w*T-c| ≤ |w*T-(c-c*a/(2*w))| + |(c-c*a/(2*w))-c| := abs_sub_le _ _ _
    _ ≤ D/w+c*|a|/(2*w) := add_le_add (herror.trans hdexp) hnorm.le
    _ = K/w := hsum
    _ ≤ c/10 := hsmall

private theorem core_mass_lower :
    ∃ B c : ℝ, 1 ≤ B ∧ 0 < c ∧ ∀ b ≥ B,
      c / b ≤ ∫ x in Ioc (Real.exp (5*b/4)) (Real.exp (7*b/4)),
        x / Real.log x ^ (3 : ℝ) ∂referenceLaw := by
  obtain ⟨W, hW, hclose⟩ := normalized_tail_close
  obtain ⟨A, G, _, hG, hM⟩ := reference_moment_upper (s := 3) (by norm_num)
  let c := 1 / (Real.pi * firstLiMass)
  have hc : 0 < c := by dsimp [c]; positivity [firstLiMass_pos, Real.pi_pos]
  refine ⟨max W (Real.log G), c / 16, hW.trans (le_max_left _ _), by positivity, ?_⟩
  intro b hb
  have hWb := (le_max_left W (Real.log G)).trans hb
  have hb1 := hW.trans hWb
  have hb0 : 0 < b := by linarith
  let u := 5*b/4
  let v := 7*b/4
  have hbu : b ≤ u := by dsimp [u]; linarith
  have huv : u ≤ v := by dsimp [u,v]; linarith
  have hu0 := hb0.trans_le hbu
  have hv0 := hu0.trans_le huv
  have hGu : G ≤ Real.exp u :=
    (Real.log_le_iff_le_exp ((Real.exp_pos 1).trans_le hG)).mp
      (((le_max_right W (Real.log G)).trans hb).trans hbu)
  have hint := (hM (Real.exp u) hGu).1
  change c / 16 / b ≤ ∫ x in Ioc (Real.exp u) (Real.exp v),
    x / Real.log x ^ (3 : ℝ) ∂referenceLaw
  rw [← intervalIntegral.integral_of_le (Real.exp_le_exp.mpr huv),
    ← intervalIntegral.integral_Ioi_sub_Ioi hint (Real.exp_le_exp.mpr huv)]
  change c / 16 / b ≤
    (∫ x in Ioi (Real.exp u), x / Real.log x ^ (3 : ℝ) ∂referenceLaw) -
    ∫ x in Ioi (Real.exp v), x / Real.log x ^ (3 : ℝ) ∂referenceLaw
  have hlow := (abs_le.mp (hclose u (hWb.trans hbu))).1
  have hhigh := (abs_le.mp (hclose v (hWb.trans (hbu.trans huv)))).2
  have huL : (9*c/10)/u ≤ ∫ x in Ioi (Real.exp u), x / Real.log x ^ (3 : ℝ) ∂referenceLaw := by
    rw [div_le_iff₀ hu0, mul_comm]
    change -(c/10) ≤ u * (∫ x in Ioi (Real.exp u), x / Real.log x ^ (3 : ℝ) ∂referenceLaw) - c at hlow
    linarith only [hlow]
  have hvU : (∫ x in Ioi (Real.exp v), x / Real.log x ^ (3 : ℝ) ∂referenceLaw) ≤ (11*c/10)/v := by
    rw [le_div_iff₀ hv0, mul_comm]
    change v * (∫ x in Ioi (Real.exp v), x / Real.log x ^ (3 : ℝ) ∂referenceLaw) - c ≤ c/10 at hhigh
    linarith only [hhigh]
  apply le_trans _ (sub_le_sub huL hvU)
  dsimp [u,v]
  have hcalc : (9*c/10)/(5*b/4) - (11*c/10)/(7*b/4) = (16/175 : ℝ) * c / b := by
    field_simp
    ring
  rw [hcalc]
  apply div_le_div_of_nonneg_right _ hb0.le
  linarith only [hc]

private theorem increased_log_readout {x y : ℝ} (hx : 6 ≤ x) (hxy : x ≤ y) :
    (y - x) / 2 ≤ (y - 3 * Real.log y) - (x - 3 * Real.log x) := by
  have hx0 : 0 < x := by linarith
  have hy0 := hx0.trans_le hxy
  have hlog := Real.log_le_sub_one_of_pos (div_pos hy0 hx0)
  rw [Real.log_div hy0.ne' hx0.ne'] at hlog
  have hprod := mul_le_mul_of_nonneg_left hlog hx0.le
  have hcancel : x * (y/x - 1) = y-x := by field_simp
  rw [hcancel] at hprod
  have hnonneg := sub_nonneg.mpr (Real.log_le_log hx0 hxy)
  have hfactor := mul_le_mul_of_nonneg_right hx hnonneg
  nlinarith only [hprod, hfactor]

private theorem pointwise_far {u v r : ℝ} (hu : 1 < u) (hv : 1 < v)
    (hu6 : 6 ≤ Real.log u) (hv6 : 6 ≤ Real.log v)
    (hr : 0 ≤ r) (hr1 : r ≤ 1) (hfar : r ≤ |Real.log u - Real.log v|) :
    (r/4) * (u / Real.log u ^ (3 : ℝ)) ≤
      |u / Real.log u ^ (3 : ℝ) - v / Real.log v ^ (3 : ℝ)| := by
  let F := fun x : ℝ => x / Real.log x ^ (3 : ℝ)
  let a := Real.log u - 3 * Real.log (Real.log u)
  let b := Real.log v - 3 * Real.log (Real.log v)
  have hF (x : ℝ) (hx : 1 < x) :
      F x = Real.exp (Real.log x - 3 * Real.log (Real.log x)) := by
    dsimp [F]
    rw [Real.exp_sub, Real.exp_log (zero_lt_one.trans hx),
      Real.rpow_def_of_pos (Real.log_pos hx), mul_comm (3 : ℝ)]
  change r / 4 * F u ≤ |F u - F v|
  rw [hF u hu, hF v hv]
  change r/4 * Real.exp a ≤ |Real.exp a - Real.exp b|
  have hscale : 1 + r/2 ≤ Real.exp (r/2) := by simpa only [add_comm] using Real.add_one_le_exp (r/2)
  rcases le_total (Real.log u) (Real.log v) with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub] at hfar
    have hab : a + r/2 ≤ b := by
      dsimp [a,b]
      linarith only [increased_log_readout hu6 h,hfar]
    have he := Real.exp_le_exp.mpr hab
    rw [Real.exp_add] at he
    have hge := (mul_le_mul_of_nonneg_left hscale (Real.exp_pos a).le).trans he
    have hp := mul_nonneg hr (Real.exp_pos a).le
    exact (show r/4 * Real.exp a ≤ -(Real.exp a - Real.exp b) by
      nlinarith only [hge,hp]).trans (neg_le_abs _)
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hfar
    have hba : b + r/2 ≤ a := by
      dsimp [a,b]
      linarith only [increased_log_readout hv6 h,hfar]
    have he := Real.exp_le_exp.mpr hba
    rw [Real.exp_add] at he
    have hge := (mul_le_mul_of_nonneg_left hscale (Real.exp_pos b).le).trans he
    have hfactor : 1 ≤ (1-r/4) * (1+r/2) := by
      nlinarith only [mul_nonneg hr (sub_nonneg.mpr hr1),hr]
    have hle := (mul_le_mul_of_nonneg_left hfactor (Real.exp_pos b).le).trans
      (show Real.exp b * ((1-r/4)*(1+r/2)) ≤ Real.exp a*(1-r/4) by
        rw [show Real.exp b * ((1-r/4)*(1+r/2)) =
          (Real.exp b*(1+r/2))*(1-r/4) by ring]
        exact mul_le_mul_of_nonneg_right hge (by linarith only [hr1]))
    exact (show r/4 * Real.exp a ≤ Real.exp a - Real.exp b by
      rw [mul_one] at hle
      linarith only [hle]).trans (le_abs_self _)

private theorem local_radius {b c A m η : ℝ} (hb : 0 < b) (hc : 0 < c) (hA : 0 < A)
    (hm : 0 ≤ m) (hη : A*m*η ≤ c/4) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1/4 ∧
      A*m*(r / b^2 + η / b) ≤ c/(2*b) ∧
      (c/8 * min (1/4) (c/(4*A))) / (b+m+1) ≤ r*c/(8*b) := by
  let M := m + 1
  let R := c / (4*A)
  let r := min (1/4 : ℝ) (R*b/M)
  have hM : 0 < M := by dsimp [M]; positivity
  have hR : 0 < R := by dsimp [R]; positivity
  have hr : 0 < r := lt_min (by norm_num) (by positivity)
  refine ⟨r, hr, min_le_left _ _, ?_, ?_⟩
  · have hRbound : r * M ≤ R*b := (le_div_iff₀ hM).mp (min_le_right _ _)
    have hmb : m*r ≤ R*b := by dsimp [M] at hRbound; nlinarith [mul_nonneg hm hr.le]
    have hpart : A*m*(r/b^2) ≤ c/(4*b) := by
      calc
        _ = A * (m*r) / b^2 := by ring
        _ ≤ A * (R*b) / b^2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmb hA.le)
          (sq_nonneg _)
        _ = _ := by dsimp [R]; field_simp
    have hpartη : A*m*(η/b) ≤ c/(4*b) := by
      calc
        _ = (A*m*η)/b := by ring
        _ ≤ (c/4)/b := div_le_div_of_nonneg_right hη hb.le
        _ = _ := by ring
    calc
      _ = A*m*(r/b^2)+ A*m*(η/b) := by ring
      _ ≤ c/(4*b)+c/(4*b) := add_le_add hpart hpartη
      _ = _ := by ring
  · let k := min (1/4 : ℝ) R
    have hk : 0 < k := lt_min (by norm_num) hR
    have hD : 0 < b+m+1 := by positivity
    have hminor : k*b/(b+m+1) ≤ r := by
      apply le_min
      · apply (div_le_iff₀ hD).2
        have hk1 : k ≤ 1/4 := min_le_left _ _
        have h := mul_le_mul_of_nonneg_right hk1 hb.le
        linarith [mul_nonneg hm (by norm_num : 0 ≤ (1/4 : ℝ))]
      · calc
          _ ≤ R*b/(b+m+1) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_right _ _) hb.le) hD.le
          _ ≤ R*b/M := div_le_div_of_nonneg_left (by positivity) hM (by dsimp [M]; linarith)
    have hdiv := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hminor (show 0 ≤ c by positivity)) (by positivity : 0 ≤ 8*b)
    change (c/8*k)/(b+m+1) ≤ r*c/(8*b)
    convert hdiv using 1
    field_simp

private theorem uncovered_mass {α ι : Type*} [MeasurableSpace α] (ν : Measure α)
    (core : Set α) (sites : Finset ι) (window : ι → Set α)
    {M a : ℝ} (hM : 0 ≤ M)
    (hcore : ENNReal.ofReal M ≤ ν core)
    (hwindow : ∀ i ∈ sites, ν (window i) ≤ ENNReal.ofReal a)
    (hcount : (sites.card : ℝ) * a ≤ M/2) :
    ENNReal.ofReal (M/2) ≤ ν (core \ ⋃ i ∈ sites, window i) := by
  let covered := ⋃ i ∈ sites, window i
  have hcover : ν covered ≤ ENNReal.ofReal (M/2) := by
    calc
      _ ≤ ∑ i ∈ sites, ν (window i) := measure_biUnion_finset_le sites window
      _ ≤ ∑ i ∈ sites, ENNReal.ofReal a := Finset.sum_le_sum hwindow
      _ = ENNReal.ofReal ((sites.card : ℝ) * a) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]
      _ ≤ _ := ENNReal.ofReal_le_ofReal hcount
  have hhalf : ENNReal.ofReal M - ENNReal.ofReal (M/2) = ENNReal.ofReal (M/2) := by
    rw [← ENNReal.ofReal_sub _ (by positivity : 0 ≤ M/2)]
    congr 1
    ring
  rw [← hhalf]
  exact (tsub_le_tsub hcore hcover).trans (le_measure_sdiff (μ := ν))

private theorem residual_cost {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {core residual : Set α} (hresidual : MeasurableSet residual) (hsubset : residual ⊆ core)
    (weight error : α → ℝ≥0∞) (hweighted : Measurable weight) {c r : ℝ≥0∞}
    (hmass : c ≤ (μ.withDensity weight) residual)
    (hbound : ∀ x ∈ residual, r * weight x ≤ error x) :
    r*c ≤ ∫⁻ x in core, error x ∂μ := by
  have hnear : r*c ≤ ∫⁻ x in residual, r*weight x ∂μ := by
    rw [lintegral_const_mul _ hweighted, ← withDensity_apply _ hresidual]
    gcongr
  have hmono : (∫⁻ x in residual, r*weight x ∂μ) ≤ ∫⁻ x in residual, error x ∂μ := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := μ) hresidual] with x hx
    exact hbound x hx
  exact (hnear.trans hmono).trans (lintegral_mono_set hsubset)

private theorem one_band_lower :
    ∃ B η C : ℝ, 6 ≤ B ∧ 0 < η ∧ 0 < C ∧ ∀ b ≥ B,
      ∀ (sites : Finset ℝ) (Q : ℝ → ℝ),
      (∀ v ∈ sites, Real.exp 6 ≤ v) → (∀ x, Q x ∈ sites) →
      let m : ℝ := (sites.filter (fun v => Real.log v ∈ Ioc b (2*b))).card
      m * Real.exp (-b/2) ≤ η →
      ENNReal.ofReal (C/(b+m+1)) ≤
        ∫⁻ x in Ioc (Real.exp b) (Real.exp (2*b)),
          ENNReal.ofReal (|x/Real.log x^(3:ℝ) - Q x/Real.log (Q x)^(3:ℝ)|) ∂referenceLaw := by
  classical
  obtain ⟨B, A, _, hA, hwindow⟩ := log_window_upper
  obtain ⟨B', c, _, hc, hcore⟩ := core_mass_lower
  let C := c/8 * min (1/4) (c/(4*A))
  have hC : 0 < C := by dsimp [C]; exact mul_pos (by positivity) (lt_min (by norm_num) (by positivity))
  refine ⟨max 6 (max B B'), c/(4*A), C, le_max_left _ _, by positivity, hC, ?_⟩
  intro b hb sites Q hsite hQ
  let active := sites.filter (fun v => Real.log v ∈ Ioc b (2*b))
  let m : ℝ := active.card
  change m * Real.exp (-b/2) ≤ c/(4*A) → _
  intro hbudget
  have hb6 := (le_max_left (6:ℝ) (max B B')).trans hb
  have hb0 : 0 < b := by linarith
  have hm : 0 ≤ m := by dsimp [m]; positivity
  have hrem : A*m*Real.exp (-b/2) ≤ c/4 := by
    have he := (le_div_iff₀ (by positivity : 0 < 4*A)).mp hbudget
    nlinarith only [he]
  obtain ⟨r, hr, hr4, hsum, hrad⟩ := local_radius hb0 hc hA hm hrem
  let F := fun x : ℝ => x/Real.log x^(3:ℝ)
  let weight := fun x : ℝ => ENNReal.ofReal (F x)
  let ν := referenceLaw.withDensity weight
  let core := Ioc (Real.exp (5*b/4)) (Real.exp (7*b/4))
  let band := Ioc (Real.exp b) (Real.exp (2*b))
  let box (v : ℝ) := Ioc (Real.exp (Real.log v-r)) (Real.exp (Real.log v+r))
  let covered := ⋃ v ∈ active, box v
  let rest := core \ covered
  have hw : Measurable weight := by dsimp [weight,F]; fun_prop
  have hbox (v : ℝ) (hv : v ∈ active) : ν (box v) ≤
      ENNReal.ofReal (A*(r/b^2+Real.exp (-b/2)/b)) := by
    have hvb : b ≤ Real.log v := (mem_filter.mp hv).2.1.le
    have hBb : B ≤ b := ((le_max_left B B').trans (le_max_right (6:ℝ) _)).trans hb
    rw [show ν (box v) = ∫⁻ x in box v, weight x ∂referenceLaw from
      withDensity_apply _ measurableSet_Ioc]
    have hpow (x : ℝ) : x ^ (3 : ℝ) = x ^ (3 : ℕ) := Real.rpow_natCast x 3
    simpa only [box,weight,F,hpow] using hwindow b (Real.log v) r hBb hvb hr.le hr4
  have hB'b : B' ≤ b := ((le_max_right B B').trans (le_max_right (6:ℝ) _)).trans hb
  have hmass : ENNReal.ofReal (c/b) ≤ ν core := by
    have hpos : ∀ᵐ x ∂referenceLaw.restrict core, 0 ≤ F x := by
      filter_upwards [ae_restrict_mem (μ := referenceLaw) (s := core) measurableSet_Ioc] with x hx
      have hx0 := (Real.exp_pos (5*b/4)).trans hx.1
      have hlog : 0 ≤ Real.log x := by
        have hxL : 5*b/4 < Real.log x := (Real.lt_log_iff_exp_lt hx0).mpr hx.1
        linarith
      exact div_nonneg hx0.le (Real.rpow_nonneg hlog _)
    have hlow := hcore b hB'b
    change c/b ≤ ∫ x in core, F x ∂referenceLaw at hlow
    rw [integral_eq_lintegral_of_nonneg_ae hpos (by
      have hF : Measurable F := by dsimp [F]; fun_prop
      exact hF.aestronglyMeasurable)] at hlow
    rw [show ν core = ∫⁻ x in core, weight x ∂referenceLaw from withDensity_apply _ measurableSet_Ioc]
    exact (ENNReal.ofReal_le_ofReal hlow).trans ENNReal.ofReal_toReal_le
  have hcap : (active.card : ℝ) * (A*(r/b^2+Real.exp (-b/2)/b)) ≤ (c/b)/2 := by
    change m * (A*(r/b^2+Real.exp (-b/2)/b)) ≤ (c/b)/2
    rw [show (c/b)/2=c/(2*b) by ring]
    ring_nf at hsum ⊢
    exact hsum
  have huncovered : ENNReal.ofReal ((c/b)/2) ≤ ν rest :=
    uncovered_mass ν core active box (by positivity) hmass hbox hcap
  have hcovered : MeasurableSet covered :=
    MeasurableSet.biUnion active.countable_toSet (fun _ _ => measurableSet_Ioc)
  have hrest : MeasurableSet rest :=
    MeasurableSet.inter (show MeasurableSet core from measurableSet_Ioc) hcovered.compl
  have hsubset : rest ⊆ band := by
    intro x hx
    exact ⟨(Real.exp_le_exp.mpr (by linarith)).trans_lt hx.1.1,
      hx.1.2.trans (Real.exp_le_exp.mpr (by linarith))⟩
  let error := fun x : ℝ => ENNReal.ofReal |F x - F (Q x)|
  have hbound (x : ℝ) (hx : x ∈ rest) :
      ENNReal.ofReal (r/4) * weight x ≤ error x := by
    have hx0 := (Real.exp_pos (5*b/4)).trans hx.1.1
    have hxL : 5*b/4 < Real.log x := (Real.lt_log_iff_exp_lt hx0).2 hx.1.1
    have hxU : Real.log x ≤ 7*b/4 := (Real.log_le_iff_le_exp hx0).2 hx.1.2
    have hx6 : 6 ≤ Real.log x := by linarith
    have hx1 : 1 < x := (Real.log_pos_iff hx0.le).1 (by linarith)
    have hq := hQ x
    have hqexp := hsite _ hq
    have hq0 := (Real.exp_pos (6:ℝ)).trans_le hqexp
    have hq6 : 6 ≤ Real.log (Q x) := by
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos (6:ℝ)) hqexp
    have hq1 : 1 < Q x := (Real.log_pos_iff hq0.le).1 (by linarith)
    have hfar : r ≤ |Real.log x - Real.log (Q x)| := by
      by_contra! hclose
      have hi := abs_lt.mp hclose
      have hqband : Real.log (Q x) ∈ Ioc b (2*b) := by
        change b < Real.log (Q x) ∧ Real.log (Q x) ≤ 2*b
        constructor <;> linarith [hi.1, hi.2]
      have hactive : Q x ∈ active := mem_filter.mpr ⟨hq,hqband⟩
      have hxbox : x ∈ box (Q x) :=
        ⟨(Real.lt_log_iff_exp_lt hx0).mp (by linarith [hi.1]),
          (Real.log_le_iff_le_exp hx0).mp (by linarith [hi.2])⟩
      exact hx.2 (mem_iUnion.mpr ⟨Q x, mem_iUnion.mpr ⟨hactive,hxbox⟩⟩)
    rw [show weight x = ENNReal.ofReal (F x) from rfl, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (pointwise_far hx1 hq1 hx6 hq6 hr.le (by linarith) hfar)
  have hcost := residual_cost referenceLaw hrest hsubset weight error hw huncovered hbound
  change ENNReal.ofReal (C/(b+m+1)) ≤ ∫⁻ x in band, error x ∂referenceLaw
  apply le_trans _ hcost
  rw [← ENNReal.ofReal_mul (by positivity), show r/4*(c/b/2)=r*c/(8*b) by ring]
  exact ENNReal.ofReal_le_ofReal hrad

private theorem allocation_lower {L κ K c D : ℝ} {J : ℕ} {n : ℝ} {m : ℕ → ℝ} {cost : ℕ → ℝ}
    (hL : 0 < L) (hlogL : 1 ≤ Real.log L)
    (hκ : 0 < κ) (hK : 0 ≤ K) (hc : 0 < c) (hD : 0 < D)
    (hJ : Real.log L ≤ D * (J : ℝ))
    (hJL : (J : ℝ) ≤ L) (hJL2 : (2 : ℝ)^J ≤ L)
    (hm : ∀ j, 0 ≤ m j) (hbudget : (∑ j ∈ range J, m j) ≤ n)
    (hn : n ≤ K * L^2 * (Real.log L)^2)
    (hcost : ∀ j < J, c / (κ*L*(2 : ℝ)^j + m j + 1) ≤ cost j) :
    c / (D^2 * (κ+K+1)) / L^2 ≤ ∑ j ∈ range J, cost j := by
  let g : ℕ → ℝ := fun j => κ*L*(2 : ℝ)^j + m j + 1
  have hg j : 0 < g j := by dsimp [g]; positivity [hm j]
  have hJp : 0 < (J : ℝ) := by
    by_contra! h
    have h' := mul_nonpos_of_nonneg_of_nonpos hD.le h
    linarith
  have hJ0 : 0 < J := by exact_mod_cast hJp
  have hJsum : 0 < ∑ j ∈ range J, g j := by
    apply Finset.sum_pos (fun j _ => hg j)
    exact ⟨0, Finset.mem_range.mpr hJ0⟩
  have hgeom : (∑ j ∈ range J, (2 : ℝ)^j) ≤ L := by
    have heq : (∑ j ∈ range J, (2 : ℝ)^j) = (2 : ℝ)^J - 1 := by
      have he := geom_sum_mul (2 : ℝ) J
      norm_num at he
      exact he
    linarith
  have hLg : (∑ j ∈ range J, κ*L*(2 : ℝ)^j) ≤ κ*L^2 := by
    rw [← Finset.mul_sum]
    calc
      _ ≤ κ*L*L := mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = _ := by ring
  have hL1 : 1 ≤ L := by
    have hLlog := Real.log_le_sub_one_of_pos hL
    linarith
  have hLs : L ≤ L^2 := by nlinarith [mul_nonneg hL.le (sub_nonneg.mpr hL1)]
  have hlogSq : 1 ≤ (Real.log L)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hlogL) (by linarith : 0 ≤ Real.log L + 1)]
  have hmain : (∑ j ∈ range J, g j) ≤ (κ+K+1) * L^2 * (Real.log L)^2 := by
    dsimp [g]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have hLκ := mul_le_mul_of_nonneg_left hlogSq (by positivity : 0 ≤ κ * L^2)
    have hLsq := mul_le_mul_of_nonneg_left hlogSq (by positivity : 0 ≤ L^2)
    nlinarith only [hLκ,hLsq,hLg,hbudget,hn,hJL.trans hLs]
  have hJbig : (Real.log L)^2 ≤ D^2 * (J : ℝ)^2 := by
    calc
      _ ≤ (D * (J : ℝ))^2 := pow_le_pow_left₀ (by linarith) hJ 2
      _ = _ := by ring
  have hCauchy : (J : ℝ)^2 / (∑ j ∈ range J, g j) ≤ ∑ j ∈ range J, 1 / g j := by
    simpa using (Finset.sq_sum_div_le_sum_sq_div (range J) (fun _ => (1 : ℝ)) (fun j _ => hg j))
  have hlead : 1 / (D^2 * (κ+K+1)) / L^2 ≤ (J : ℝ)^2 / (∑ j ∈ range J, g j) := by
    have hP : 0 < D^2 * (κ+K+1) * L^2 := by positivity
    rw [div_div, div_le_div_iff₀ hP hJsum, one_mul]
    refine hmain.trans ?_
    calc
      _ ≤ (κ+K+1)*L^2*(D^2*(J : ℝ)^2) :=
        mul_le_mul_of_nonneg_left hJbig (by positivity)
      _ = _ := by ring
  calc
    _ = c * (1 / (D^2 * (κ+K+1)) / L^2) := by field_simp
    _ ≤ c * ((J : ℝ)^2 / (∑ j ∈ range J, g j)) := mul_le_mul_of_nonneg_left hlead hc.le
    _ ≤ c * (∑ j ∈ range J, 1 / g j) := mul_le_mul_of_nonneg_left hCauchy hc.le
    _ ≤ _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j hj
      simpa only [mul_one_div] using hcost j (Finset.mem_range.mp hj)

private theorem multiband_lower (κ K D : ℝ) (hκ : 0 < κ) (hK : 0 < K) (hD : 0 < D) :
    ∃ B η C : ℝ, 6 ≤ B ∧ 0 < η ∧ 0 < C ∧
      ∀ (L : ℝ) (J : ℕ) (sites : Finset ℝ) (Q : ℝ → ℝ),
      1 ≤ Real.log L → B ≤ κ*L →
      Real.log L ≤ D*(J:ℝ) → (J:ℝ) ≤ L → (2:ℝ)^J ≤ L →
      (sites.card : ℝ) ≤ K*L^2*(Real.log L)^2 →
      (sites.card : ℝ)*Real.exp (-(κ*L)/2) ≤ η →
      (∀ v ∈ sites, v ∈ Ioi (Real.exp (κ*L))) → (∀ x, Q x ∈ sites) →
      ENNReal.ofReal (C/L^2) ≤
        ∫⁻ x in Ioi (Real.exp (κ*L)),
          ENNReal.ofReal |x/Real.log x^(3:ℝ) - Q x/Real.log (Q x)^(3:ℝ)| ∂referenceLaw := by
  classical
  obtain ⟨B, η, c, hB, hη, hc, hband⟩ := one_band_lower
  refine ⟨B,η,c/(D^2*(κ+K+1)),hB,hη,by positivity,?_⟩
  intro L J sites Q hLlog hLB hJ hJL hJ2 hn hrem hAllowed hQ
  have hL : 0 < L := by
    by_contra! hh
    have hz := mul_nonpos_of_nonneg_of_nonpos hκ.le hh
    linarith
  let base (j : ℕ) := κ*L*(2:ℝ)^j
  let intv (j : ℕ) := Ioc (base j) (2*base j)
  let band (j : ℕ) := Ioc (Real.exp (base j)) (Real.exp (2*base j))
  let active (j : ℕ) := sites.filter (fun v => Real.log v ∈ intv j)
  let alloc (j : ℕ) : ℝ := (active j).card
  let obs := fun x : ℝ => ENNReal.ofReal |x/Real.log x^(3:ℝ) - Q x/Real.log (Q x)^(3:ℝ)|
  have hbase0 (j : ℕ) : κ*L ≤ base j :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
  have hbase (j : ℕ) : B ≤ base j := hLB.trans (hbase0 j)
  have hcut {i j : ℕ} (hij : i < j) : 2*base i ≤ base j := by
    have hstep : 2*base i=base (i+1) := by dsimp [base]; rw [pow_succ]; ring
    rw [hstep]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
  have hdisj {i j : ℕ} (hne : i ≠ j) : Disjoint (intv i) (intv j) := by
    rcases lt_or_gt_of_ne hne with hl | hl
    · exact Set.disjoint_left.mpr (fun x hx hy => not_lt_of_ge (hx.2.trans (hcut hl)) hy.1)
    · exact (Set.disjoint_left.mpr (fun x hx hy => not_lt_of_ge (hx.2.trans (hcut hl)) hy.1)).symm
  have hbdisj : (↑(range J) : Set ℕ).PairwiseDisjoint band := by
    intro i hi j hj hij
    rcases lt_or_gt_of_ne hij with hl | hl
    · exact Set.disjoint_left.mpr (fun x hx hy =>
        not_lt_of_ge (hx.2.trans (Real.exp_le_exp.mpr (hcut hl))) hy.1)
    · exact (Set.disjoint_left.mpr (fun x hx hy =>
        not_lt_of_ge (hx.2.trans (Real.exp_le_exp.mpr (hcut hl))) hy.1)).symm
  have hadisj : (↑(range J) : Set ℕ).PairwiseDisjoint active := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact Set.disjoint_left.mp (hdisj hij) (mem_filter.mp hx).2 (mem_filter.mp hy).2
  have hsites : (range J).biUnion active ⊆ sites := by
    intro x hx
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hx
    exact (mem_filter.mp hj).1
  have halloc : (∑ j ∈ range J, alloc j) ≤ (sites.card : ℝ) := by
    dsimp [alloc]
    exact_mod_cast (Finset.card_biUnion hadisj).symm.trans_le (Finset.card_le_card hsites)
  have hAllocNonneg (j : ℕ) : 0 ≤ alloc j := by dsimp [alloc]; positivity
  have hCj (j : ℕ) : ENNReal.ofReal (c/(base j+alloc j+1)) ≤
      ∫⁻ x in band j, obs x ∂referenceLaw := by
    have hal : alloc j ≤ (sites.card : ℝ) := by
      dsimp [alloc,active]
      exact_mod_cast Finset.card_filter_le _ _
    have he : Real.exp (-(base j)/2) ≤ Real.exp (-(κ*L)/2) :=
      Real.exp_le_exp.mpr (by linarith [hbase0 j])
    have hr := (mul_le_mul hal he (Real.exp_pos _).le (Nat.cast_nonneg (α:=ℝ) sites.card)).trans hrem
    exact hband (base j) (hbase j) sites Q
      (fun v hv => (Real.exp_le_exp.mpr (hB.trans hLB)).trans (hAllowed v hv).le) hQ hr
  have hsum := allocation_lower (L:=L) (κ:=κ) (K:=K) (D:=D) (c:=c)
    hL hLlog hκ hK.le hc hD hJ hJL hJ2 hAllocNonneg halloc hn
    (cost := fun j => c/(base j+alloc j+1)) (fun _ _ => le_rfl)
  calc
    _ ≤ ENNReal.ofReal (∑ j ∈ range J, c/(base j+alloc j+1)) := ENNReal.ofReal_le_ofReal hsum
    _ = ∑ j ∈ range J, ENNReal.ofReal (c/(base j+alloc j+1)) := by
      rw [ENNReal.ofReal_sum_of_nonneg]
      intro j hj
      have hb0 : 0 ≤ base j := (by positivity : 0 ≤ κ*L).trans (hbase0 j)
      positivity [hAllocNonneg j]
    _ ≤ ∑ j ∈ range J, ∫⁻ x in band j, obs x ∂referenceLaw :=
      Finset.sum_le_sum fun j _ => hCj j
    _ = ∫⁻ x in ⋃ j ∈ range J, band j, obs x ∂referenceLaw :=
      (lintegral_biUnion_finset hbdisj (fun _ _ => measurableSet_Ioc) _).symm
    _ ≤ _ := by
      apply lintegral_mono_set
      intro x hx
      obtain ⟨j,hjx⟩ := mem_iUnion.mp hx
      obtain ⟨_,hxj⟩ := mem_iUnion.mp hjx
      exact (Real.exp_le_exp.mpr (hbase0 j)).trans_lt hxj.1

private theorem real_nat_le_two_pow : ∀ j : ℕ, (j:ℝ) ≤ (2:ℝ)^j := by
  intro j
  induction j with
  | zero => norm_num
  | succ j ih =>
    rw [Nat.cast_succ,pow_succ]
    have h : 1 ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
    linarith

private theorem available_band_count {L : ℝ} (hL : Real.exp 2 ≤ L) :
    let J := ⌊Real.log L / Real.log 2⌋₊
    Real.log L ≤ (2*Real.log 2)*(J:ℝ) ∧ (J:ℝ) ≤ L ∧ (2:ℝ)^J ≤ L := by
  dsimp only
  let J := ⌊Real.log L / Real.log 2⌋₊
  have hL0 := (Real.exp_pos (2:ℝ)).trans_le hL
  have hlog : 2 ≤ Real.log L := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos (2:ℝ)) hL
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2le := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  have hfloor := Nat.floor_le (show 0 ≤ Real.log L / Real.log 2 by positivity)
  have hpow : (2:ℝ)^J ≤ L := by
    rw [← Real.rpow_natCast]
    calc
      _ ≤ (2:ℝ) ^ (Real.log L / Real.log 2) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hfloor
      _ = _ := by
        rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
        rw [show Real.log 2 * (Real.log L / Real.log 2) = Real.log L by field_simp]
        exact Real.exp_log hL0
  refine ⟨?_, (real_nat_le_two_pow J).trans hpow, hpow⟩
  have hfloorh := Nat.lt_floor_add_one (Real.log L / Real.log 2)
  have h' := (div_lt_iff₀ h2).mp hfloorh
  change Real.log L < ((J:ℝ)+1)*Real.log 2 at h'
  change Real.log L ≤ (2*Real.log 2)*(J:ℝ)
  linarith only [h',hlog,h2le]

private theorem atomic_remainder_small {κ K η : ℝ} (hκ : 0 < κ) (hK : 0 < K)
    (hη : 0 < η) :
    ∀ᶠ L : ℝ in atTop,
      K*L^2*(Real.log L)^2 * Real.exp (-(κ*L)/2) ≤ η := by
  have hlim := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 4 (κ/2) (by positivity)
  have hlim' := hlim.const_mul K
  simp only [mul_zero] at hlim'
  filter_upwards [eventually_ge_atTop (1:ℝ),hlim'.eventually_lt_const hη] with L hL hwin
  have hlog := Real.log_le_sub_one_of_pos (by linarith : 0 < L)
  have hlog0 := Real.log_nonneg hL
  have hlogL : Real.log L ≤ L := by linarith
  have hsq := pow_le_pow_left₀ hlog0 hlogL 2
  have hpow (x : ℝ) : x ^ (4:ℝ) = x ^ (4:ℕ) := Real.rpow_natCast x 4
  rw [hpow,show -(κ/2)*L = -(κ*L)/2 by ring] at hwin
  apply le_trans _ hwin.le
  calc
    _ ≤ K*L^2*L^2 * Real.exp (-(κ*L)/2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by positivity)) (by positivity)
    _ = _ := by ring

private theorem eventual_lower (κ K : ℝ) (hκ : 0 < κ) (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (sites : Finset ℝ) (Q : ℝ → ℝ),
      (sites.card : ℝ) ≤ K*L^2*(Real.log L)^2 →
      (∀ v ∈ sites, v ∈ Ioi (Real.exp (κ*L))) → (∀ x, Q x ∈ sites) →
      ENNReal.ofReal (C/L^2) ≤
        ∫⁻ x in Ioi (Real.exp (κ*L)),
          ENNReal.ofReal |x/Real.log x^(3:ℝ) - Q x/Real.log (Q x)^(3:ℝ)| ∂referenceLaw := by
  have hlog2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  obtain ⟨B, η, C, hB, hη, hC, hband⟩ :=
    multiband_lower κ K (2*Real.log 2) hκ hK (by positivity)
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop (B/κ),eventually_ge_atTop (Real.exp 2),
    atomic_remainder_small hκ hK hη] with L hBL hL hsmall
  have hLB : B ≤ κ*L := by rw [mul_comm]; exact (div_le_iff₀ hκ).mp hBL
  have hlog : 1 ≤ Real.log L := by
    have h := Real.log_le_log (Real.exp_pos (2:ℝ)) hL
    rw [Real.log_exp] at h
    linarith
  let J := ⌊Real.log L / Real.log 2⌋₊
  obtain ⟨hj,hjl,hj2⟩ := available_band_count hL
  intro sites Q hn hsites hQ
  have hrem : (sites.card:ℝ)*Real.exp (-(κ*L)/2) ≤ η :=
    (mul_le_mul_of_nonneg_right hn (by positivity)).trans hsmall
  exact hband L J sites Q hlog hLB hj hjl hj2 hn hrem hsites hQ

/-- A fixed multiple of the critical budget leaves a strictly positive normalized
absolute distortion on the original strict tail. -/
theorem referenceLaw_tail_critical_sites_lower (κ K : ℝ) (hκ : 0 < κ) (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (sites : Finset ℝ) (Q : ℝ → ℝ), Measurable Q →
      (sites.card : ℝ) ≤ K*L^2*(Real.log L)^2 →
      (∀ v ∈ sites, v ∈ Ioi (Real.exp (κ*L))) → (∀ x, Q x ∈ sites) →
      C/L^2 ≤
        ∫ x in Ioi (Real.exp (κ*L)),
          |x/Real.log x^(3:ℝ) - Q x/Real.log (Q x)^(3:ℝ)| ∂referenceLaw := by
  obtain ⟨C, hC, hLower⟩ := eventual_lower κ K hκ hK
  obtain ⟨A,G,_,hG,hMoment⟩ := reference_moment_upper (s := 3) (by norm_num)
  let B := max 6 (Real.log G)
  have hG0 := (Real.exp_pos 1).trans_le hG
  refine ⟨C,hC,?_⟩
  filter_upwards [hLower,eventually_ge_atTop (B/κ)] with L hL hBL
  intro sites Q hQm hn hsites hQ
  let H := Real.exp (κ*L)
  let F := fun x : ℝ => x/Real.log x^(3:ℝ)
  let μ := referenceLaw.restrict (Ioi H)
  have hB : B ≤ κ*L := by rw [mul_comm]; exact (div_le_iff₀ hκ).mp hBL
  have h6 : 6 ≤ Real.log H := by
    dsimp only [H]
    rw [Real.log_exp]
    exact (le_max_left _ _).trans hB
  have hH0 : 0 < H := Real.exp_pos _
  have hH1 := (Real.log_pos_iff hH0.le).mp (by linarith : 0 < Real.log H)
  have hHG : G ≤ H :=
    (Real.log_le_iff_le_exp hG0).mp ((le_max_right _ _).trans hB)
  have hF : Measurable F := by dsimp [F]; fun_prop
  have hFi : Integrable F μ := (hMoment H hHG).1
  have hFpos : 0 < F H := div_pos hH0 (Real.rpow_pos_of_pos (Real.log_pos hH1) _)
  have hform (x : ℝ) (hx : 1 < x) :
      F x = Real.exp (Real.log x - 3*Real.log (Real.log x)) := by
    dsimp [F]
    rw [Real.exp_sub,Real.exp_log (zero_lt_one.trans hx),
      Real.rpow_def_of_pos (Real.log_pos hx),mul_comm (3:ℝ)]
  have hconst : Integrable (fun _ : ℝ => F H) μ := by
    apply hFi.mono' aestronglyMeasurable_const
    filter_upwards [ae_restrict_mem (μ:=referenceLaw) (s:=Ioi H) measurableSet_Ioi] with x hx
    have hHx : H < x := hx
    have hlog := Real.log_le_log hH0 hHx.le
    have hinc := increased_log_readout h6 hlog
    rw [Real.norm_of_nonneg hFpos.le,hform H hH1,hform x (hH1.trans hHx)]
    apply Real.exp_le_exp.mpr
    linarith only [hinc,hlog]
  let : IsFiniteMeasure μ := (integrable_const_iff_isFiniteMeasure hFpos.ne').mp hconst
  let M := ∑ v ∈ sites, |F v|
  have hQint : Integrable (F ∘ Q) μ := by
    apply (integrable_const M).mono' (hF.comp hQm).aestronglyMeasurable
    filter_upwards with x
    rw [Function.comp_apply,Real.norm_eq_abs]
    exact Finset.single_le_sum (f:=fun v => |F v|) (fun v _ => abs_nonneg _) (hQ x)
  have hDint : Integrable (fun x => |F x-F (Q x)|) μ := (hFi.sub hQint).abs
  have hnorm : ENNReal.ofReal (∫ x, |F x-F (Q x)| ∂μ) =
      ∫⁻ x, ENNReal.ofReal |F x-F (Q x)| ∂μ :=
    ofReal_integral_eq_lintegral_ofReal hDint (ae_of_all _ fun _ => abs_nonneg _)
  have hlow := hL sites Q hn hsites hQ
  change ENNReal.ofReal (C/L^2) ≤ ∫⁻ x, ENNReal.ofReal |F x-F (Q x)| ∂μ at hlow
  rw [← hnorm] at hlow
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hlow

end D5.S3.Weil.ZetaTail.TailCriticalSitesLower
