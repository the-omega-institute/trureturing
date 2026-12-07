/- GID: D5/S3/Analytic/Fourier/CauchyWindowDeficit
   generality: I
   mirror-B: D5/B/S3/Analytic/Fourier/CauchyWindowDeficit
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Explicit two-sided bounds for the continuous Cauchy-window gain deficit. -/

import D5.S3.Analytic.Fourier.CauchyWindowOperator
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-! Quantitative estimates for the normalized continuous Cauchy window. -/

noncomputable section

open MeasureTheory Set Filter
open scoped ComplexConjugate InnerProductSpace
open D5.S3.Analytic.Fourier.ExponentialWindowComparison
open D5.S3.Analytic.Fourier.CauchyWindowOperator

namespace D5.S3.Analytic.Fourier.CauchyWindowDeficit

open private density energy density_pos density_integrable density_integral density_anti
  weighted_integrable phase phase_norm windowFourier windowFourier_norm windowProfile
  windowProfile_continuous windowProfile_translate WindowUnit unitProfile_le_one unitProfile_mass
  windowOperator_inner_self from D5.S3.Analytic.Fourier.ExponentialWindowComparison
open private physicalOperator_norm from D5.S3.Analytic.Fourier.CauchyWindowOperator

private theorem expEnergy_le_capped_mass {r C : ℝ} (hr : 0 < r) (hC : 0 ≤ C)
    {g : ℝ → ℝ} (hg : Measurable g) (h₀ : ∀ t, 0 ≤ g t) (h₁ : ∀ t, g t ≤ 1)
    (hi : Integrable g) (hm : (∫ t, g t) ≤ C) :
    energy r g ≤ 1 - Real.exp (-r * C) := by
  let w := density r
  let c := w C
  have hc : 0 ≤ c := (density_pos hr C).le
  let s := Ioc (0 : ℝ) C
  let u := Ioi C
  have hs : MeasurableSet s := measurableSet_Ioc
  have hu : MeasurableSet u := measurableSet_Ioi
  have hsu : Disjoint s u := by
    refine Set.disjoint_left.mpr ?_
    exact fun _ ht hv => not_lt_of_ge ht.2 hv
  have hsplit : s ∪ u = Ioi 0 := Ioc_union_Ioi_eq_Ioi hC
  have hui : u ⊆ Ioi 0 := fun _ ht => hC.trans_lt ht
  have hsi : s ⊆ Ioi 0 := Ioc_subset_Ioi_self
  have hw : IntegrableOn w (Ioi (0 : ℝ)) := density_integrable hr 0
  have hwg : IntegrableOn (fun t => w t * g t) (Ioi (0 : ℝ)) :=
    weighted_integrable hr 0 hg h₀ h₁
  have hconst : IntegrableOn (fun _ : ℝ => c) s :=
    integrableOn_const measure_Ioc_lt_top.ne
  have hlocal :
      (∫ t in s, w t * g t) + c * C - c * (∫ t in s, g t) ≤ ∫ t in s, w t := by
    have hpoint : ∀ t ∈ s, w t * g t + c - c * g t ≤ w t := by
      intro t ht
      have hwt : c ≤ w t := density_anti hr ht.2
      nlinarith [mul_nonneg (sub_nonneg.mpr hwt) (sub_nonneg.mpr (h₁ t))]
    have hsum : IntegrableOn (fun t => w t * g t + c) s :=
      (hwg.mono_set hsi).add hconst
    have hmul : IntegrableOn (fun t => c * g t) s := hi.integrableOn.const_mul c
    have h := setIntegral_mono_on (hsum.sub hmul) (hw.mono_set hsi) hs hpoint
    change (∫ t in s, (w t * g t + c) - c * g t) ≤ _ at h
    rw [integral_sub hsum hmul, integral_add (hwg.mono_set hsi) hconst, integral_const_mul,
      setIntegral_const, smul_eq_mul] at h
    simpa [s, Real.volume_real_Ioc_of_le hC, mul_comm C c] using h
  have htail :
      (∫ t in u, w t * g t) ≤ c * ∫ t in u, g t := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (hwg.mono_set hui) (hi.integrableOn.const_mul c) hu ?_
    intro t ht
    exact mul_le_mul_of_nonneg_right (density_anti hr ht.le) (h₀ t)
  have hmass : (∫ t in s, g t) + (∫ t in u, g t) ≤ C := by
    rw [← setIntegral_union hsu hu hi.integrableOn hi.integrableOn, hsplit]
    exact setIntegral_le_integral hi (Eventually.of_forall h₀) |>.trans hm
  have htarget : (∫ t in s, w t) = 1 - Real.exp (-r * C) := by
    have h := setIntegral_union hsu hu (hw.mono_set hsi) (hw.mono_set hui)
    rw [hsplit, density_integral hr 0, density_integral hr C, mul_zero, Real.exp_zero] at h
    linarith
  rw [energy, ← hsplit, setIntegral_union hsu hu (hwg.mono_set hsi) (hwg.mono_set hui)]
  change (∫ t in s, w t * g t) + (∫ t in u, w t * g t) ≤ _
  rw [← htarget]
  linarith [mul_le_mul_of_nonneg_left hmass hc]

private theorem spectralWindowValue_le_capped_mass {A : ℝ} (hA : 0 < A) :
    spectralWindowValue A ≤ 1 - Real.exp (-(2 / A) * Real.pi) := by
  rw [spectralWindowValue]
  apply ciSup_le
  intro f
  exact expEnergy_le_capped_mass (by positivity) Real.pi_pos.le
    (windowProfile_continuous f.1).measurable (fun _ => sq_nonneg _)
    (unitProfile_le_one f) (unitProfile_mass f).1 (unitProfile_mass f).2.le


private theorem integral_gaussian_tail_le {a R : ℝ} (ha : 0 < a) (hR : 0 < R) :
    (∫ x in Ioi R, Real.exp (-a * x ^ 2)) ≤ Real.exp (-a * R ^ 2) / (2 * a * R) := by
  let k := 2 * a * R
  have hk : 0 < k := by dsimp [k]; positivity
  have hminor := (integrable_exp_neg_mul_sq ha).integrableOn (s := Ioi R)
  have hmajor := (integrableOn_exp_mul_Ioi (neg_neg_of_pos hk) R).const_mul
    (Real.exp (a * R ^ 2))
  calc
    (∫ x in Ioi R, Real.exp (-a * x ^ 2)) ≤
        ∫ x in Ioi R, Real.exp (a * R ^ 2) * Real.exp (-k * x) := by
      refine setIntegral_mono_on hminor hmajor measurableSet_Ioi ?_
      intro x hx
      rw [← Real.exp_add, Real.exp_le_exp]
      dsimp [k]
      nlinarith [mul_nonneg ha.le (sq_nonneg (x - R))]
    _ = Real.exp (-a * R ^ 2) / (2 * a * R) := by
      rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos hk)]
      have he : a * R ^ 2 + -k * R = -a * R ^ 2 := by dsimp [k]; ring
      rw [show (-Real.exp (-k * R)) / -k = Real.exp (-k * R) / k by simp,
        ← mul_div_assoc, ← Real.exp_add, he]

private theorem angularFourier_real_gaussian {a : ℝ} (ha : 0 < a) (t : ℝ) :
    D5.S3.Weil.ZetaGamma.FormCore.LineFourier.angularFourier
        (fun x => (Real.exp (-a * x ^ 2) : ℂ)) t =
      (↑(Real.sqrt (Real.pi / a) * Real.exp (-t ^ 2 / (4 * a))) : ℂ) := by
  rw [D5.S3.Weil.ZetaGamma.FormCore.LineFourier.angularFourier_eq_integral]
  have hf := fourierIntegral_gaussian (b := (a : ℂ)) (by simpa using ha) (-(t : ℂ))
  have harg (x : ℝ) : ((↑(-(t * x)) : ℂ) * Complex.I) =
      Complex.I * (-↑t) * (↑x : ℂ) := by push_cast; ring
  simp_rw [harg, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg,
    Complex.ofReal_pow]
  rw [hf]
  push_cast
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity : 0 ≤ Real.pi / a)]
  push_cast
  simp


private theorem shifted_energy_ge_symm_band {r R : ℝ} (hr : 0 < r) (hR : 0 < R)
    {g : ℝ → ℝ} (hg : Continuous g) (h₀ : ∀ t, 0 ≤ g t) (h₁ : ∀ t, g t ≤ 1)
    (heven : Function.Even g) :
    density r R * (∫ t in Icc (-R) R, g t) ≤ energy r (fun t => g (t - R)) := by
  let w := fun t => density r (R + t) * g t
  let c := density r R
  have hw : Continuous w := by
    dsimp [w, density]
    fun_prop
  have hband : (∫ x in (0 : ℝ)..(2 * R), density r x * g (x - R)) =
      ∫ t in (-R)..R, w t := by
    have h := intervalIntegral.integral_comp_sub_right
      (fun t => density r (R + t) * g t) (a := 0) (b := 2 * R) R
    rw [zero_sub, show 2 * R - R = R by ring] at h
    simpa only [add_sub_cancel_left, show ∀ x : ℝ, R + (x - R) = x by intro x; ring,
      w] using h
  have hmono : (∫ t in (0 : ℝ)..(2 * R), density r t * g (t - R)) ≤
      energy r (fun t => g (t - R)) := by
    rw [intervalIntegral.integral_of_le (by positivity), energy]
    refine setIntegral_mono_set
      (weighted_integrable hr 0 (hg.comp (continuous_id.sub continuous_const)).measurable
        (fun t => h₀ _) (fun t => h₁ _))
      (Eventually.of_forall fun t => mul_nonneg (density_pos hr t).le (h₀ _))
      (Eventually.of_forall fun t ht => ht.1)
  have hweight (t : ℝ) : 2 * c * g t ≤ w t + w (-t) := by
    have h1 := Real.add_one_le_exp (r * t)
    have h2 := Real.add_one_le_exp (-(r * t))
    have h : 2 ≤ Real.exp (r * t) + Real.exp (-(r * t)) := by linarith
    have hf := mul_le_mul_of_nonneg_right h (mul_nonneg (density_pos hr R).le (h₀ t))
    simp only [w, c, heven t, density] at hf ⊢
    rw [show -r * (R + t) = -r * R + -(r * t) by ring,
      show -r * (R + -t) = -r * R + r * t by ring, Real.exp_add, Real.exp_add]
    convert hf using 1 <;> ring
  have hp :
      (∫ t in (0 : ℝ)..R, 2 * c * g t) ≤ ∫ t in (0 : ℝ)..R, w t + w (-t) := by
    apply intervalIntegral.integral_mono_on hR.le
    · exact (continuous_const.mul hg).intervalIntegrable _ _
    · exact (hw.add (hw.comp continuous_neg)).intervalIntegrable _ _
    · exact fun t _ => hweight t
  have hwneg := intervalIntegral.integral_comp_neg w (a := 0) (b := R)
  rw [neg_zero] at hwneg
  have hwni : IntervalIntegrable (fun t => w (-t)) volume 0 R :=
    (hw.comp continuous_neg).intervalIntegrable _ _
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hw.intervalIntegrable _ _) hwni, hwneg,
    add_comm, intervalIntegral.integral_add_adjacent_intervals
      (hw.intervalIntegrable _ _) (hw.intervalIntegrable _ _)] at hp
  have hge (x : ℝ) : g (-x) = g x := heven x
  have hgneg : (∫ t in (0 : ℝ)..R, g t) = ∫ t in (-R)..(0 : ℝ), g t := by
    simpa only [hge, neg_zero] using intervalIntegral.integral_comp_neg g (a := 0) (b := R)
  have hmass : (∫ t in Icc (-R) R, g t) = 2 * ∫ t in (0 : ℝ)..R, g t := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hg.intervalIntegrable (-R) 0) (hg.intervalIntegrable 0 R), ← hgneg, two_mul]
  calc
    density r R * (∫ t in Icc (-R) R, g t) =
        2 * c * (∫ t in (0 : ℝ)..R, g t) := by rw [hmass]; dsimp [c]; ring
    _ ≤ (∫ t in (-R)..R, w t) := hp
    _ ≤ _ := hband ▸ hmono


open D5.S3.Weil.ZetaGamma.FormCore.LineFourier in
private theorem angular_mass {f : ℝ → ℂ} (h₁ : Integrable f) (h₂ : MemLp f 2) :
    Integrable (fun t => ‖angularFourier f t‖ ^ 2) ∧
      (∫ t, ‖angularFourier f t‖ ^ 2) = (2 * Real.pi) * (∫ x, ‖f x‖ ^ 2) := by
  have hx := h₂.integrable_norm_pow (p := 2) (by norm_num)
  have hp := angular_extended_plancherel h₁ h₂
  have hfinite : (∫⁻ x, ‖f x‖ₑ ^ 2) ≠ ⊤ := by
    rw [squared_mass_eq_eLpNorm f h₂.aestronglyMeasurable]
    rw [pow_two]
    exact ENNReal.mul_ne_top h₂.ne h₂.ne
  have hc : ENNReal.ofReal (1 / (2 * Real.pi)) ≠ 0 := by
    rw [ENNReal.ofReal_ne_zero_iff]
    positivity
  have hfrequency : (∫⁻ t, ‖angularFourier f t‖ₑ ^ 2) ≠ ⊤ := by
    intro htop
    rw [htop, ENNReal.mul_top hc] at hp
    exact hfinite hp
  have hpositive (x : ℂ) : (ENNReal.ofReal (‖x‖ ^ 2)) = ‖x‖ₑ ^ 2 := by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hcont : Continuous (angularFourier f) :=
    (continuous_raw_fourier h₁).comp (continuous_id.div_const _)
  have hy : Integrable (fun t => ‖angularFourier f t‖ ^ 2) := by
    refine ⟨(hcont.norm.pow 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _)]
    simp_rw [hpositive]
    exact hfrequency.lt_top
  refine ⟨hy, ?_⟩
  have hpR := congrArg ENNReal.toReal hp
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ 1 / (2 * Real.pi))] at hpR
  simp_rw [← hpositive] at hpR
  rw [← ofReal_integral_eq_lintegral_ofReal hx (Eventually.of_forall fun _ => sq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal hy (Eventually.of_forall fun _ => sq_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)] at hpR
  field_simp [Real.pi_ne_zero] at hpR
  linarith

open D5.S3.Weil.ZetaGamma.FormCore.LineFourier in
private theorem angular_truncation_mass {f : ℝ → ℂ} (h₁ : Integrable f) (h₂ : MemLp f 2)
    {s u : Set ℝ} (hs : MeasurableSet s) (hu : MeasurableSet u) :
    (2 * Real.pi) * ((∫ x, ‖f x‖ ^ 2) - 3 * (∫ x in sᶜ, ‖f x‖ ^ 2)) -
      2 * (∫ t in uᶜ, ‖angularFourier f t‖ ^ 2) ≤
        ∫ t in u, ‖angularFourier (s.indicator f) t‖ ^ 2 := by
  let fwindow := s.indicator f
  let ftail := sᶜ.indicator f
  have hwindow : Integrable fwindow := h₁.indicator hs
  have htail : Integrable ftail := h₁.indicator hs.compl
  have hwindow₂ : MemLp fwindow 2 := h₂.indicator hs.nullMeasurableSet
  have htail₂ : MemLp ftail 2 := h₂.indicator hs.compl.nullMeasurableSet
  have hwhole := angular_mass h₁ h₂
  have hw := angular_mass hwindow hwindow₂
  have ht := angular_mass htail htail₂
  have hf (x : ℝ) : fwindow x + ftail x = f x := by
    by_cases hx : x ∈ s <;> simp [fwindow, ftail, hx]
  have hF (t : ℝ) : angularFourier fwindow t + angularFourier ftail t =
      angularFourier f t := by
    simp only [angularFourier_eq_integral]
    change (∫ x, phase t x * fwindow x) + (∫ x, phase t x * ftail x) =
      ∫ x, phase t x * f x
    rw [← integral_add
      (hwindow.bdd_mul ((show Continuous (phase t) by unfold phase; fun_prop).aestronglyMeasurable)
        (c := 1) (Eventually.of_forall fun x => (phase_norm t x).le))
      (htail.bdd_mul ((show Continuous (phase t) by unfold phase; fun_prop).aestronglyMeasurable)
        (c := 1) (Eventually.of_forall fun x => (phase_norm t x).le))]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      dsimp only
      rw [← mul_add, hf]
  have hpoint (t : ℝ) :
      ‖angularFourier fwindow t‖ ^ 2 ≤
        2 * ‖angularFourier f t‖ ^ 2 + 2 * ‖angularFourier ftail t‖ ^ 2 := by
    have hdiff : angularFourier fwindow t =
        angularFourier f t - angularFourier ftail t := eq_sub_of_add_eq (hF t)
    have hnorm := norm_sub_le (angularFourier f t) (angularFourier ftail t)
    rw [← hdiff] at hnorm
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    nlinarith [sq_nonneg (‖angularFourier f t‖ - ‖angularFourier ftail t‖)]
  have hsum :=
    setIntegral_mono_on hw.1.integrableOn
      ((hwhole.1.const_mul 2).add (ht.1.const_mul 2)).integrableOn hu.compl
      (fun t _ => hpoint t)
  change (∫ t in uᶜ, ‖angularFourier fwindow t‖ ^ 2) ≤
    ∫ t in uᶜ, 2 * ‖angularFourier f t‖ ^ 2 + 2 * ‖angularFourier ftail t‖ ^ 2 at hsum
  rw [integral_add (hwhole.1.const_mul 2).integrableOn (ht.1.const_mul 2).integrableOn,
    integral_const_mul, integral_const_mul] at hsum
  have htailF := setIntegral_le_integral ht.1 (Eventually.of_forall fun _ => sq_nonneg _)
    (s := uᶜ)
  have htotalWindow := integral_add_compl hu hw.1
  have htotalSource := integral_add_compl hs (h₂.integrable_norm_pow (p := 2) (by norm_num))
  have hwindowMass :
      (∫ x, ‖fwindow x‖ ^ 2) = ∫ x in s, ‖f x‖ ^ 2 := by
    rw [← integral_indicator hs]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by by_cases hx : x ∈ s <;> simp [fwindow, hx]
  have htailMass :
      (∫ x, ‖ftail x‖ ^ 2) = ∫ x in sᶜ, ‖f x‖ ^ 2 := by
    rw [← integral_indicator hs.compl]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by by_cases hx : x ∈ s <;> simp [ftail, hx]
  rw [hw.2, hwindowMass] at htotalWindow
  rw [ht.2, htailMass] at htailF
  change _ ≤ ∫ t in u, ‖angularFourier fwindow t‖ ^ 2
  nlinarith [congrArg (fun x => 2 * Real.pi * x) htotalSource]


private theorem integral_compl_Icc_even {g : ℝ → ℝ} (hg : Integrable g)
    (heven : Function.Even g) {R : ℝ} (hR : 0 ≤ R) :
    (∫ t in (Icc (-R) R)ᶜ, g t) = 2 * (∫ t in Ioi R, g t) := by
  have hu : Iio (-R) ∪ Ioi R = (Icc (-R) R)ᶜ := by
    ext t
    by_cases ht : -R ≤ t
    · simp [ht, not_lt_of_ge ht]
    · simp [ht, lt_of_not_ge ht]
  have hd : Disjoint (Iio (-R)) (Ioi R) := by
    refine Set.disjoint_left.mpr ?_
    exact fun t hl hr => not_lt_of_ge (show -R ≤ R by linarith) (hr.trans hl)
  have hgneg (t : ℝ) : g (-t) = g t := heven t
  have hneg : (∫ t in Iio (-R), g t) = ∫ t in Ioi R, g t := by
    rw [← integral_Iic_eq_integral_Iio]
    simpa only [hgneg] using (integral_comp_neg_Ioi R g).symm
  rw [← hu, setIntegral_union hd measurableSet_Ioi hg.integrableOn hg.integrableOn,
    hneg, two_mul]

open D5.S3.Weil.ZetaGamma.FormCore.LineFourier in
private theorem gaussian_mass_and_tails {a : ℝ} (ha : 1 ≤ a) :
    let g : ℝ → ℂ := fun x => (Real.exp (-a * x ^ 2) : ℂ)
    let Z := Real.sqrt (Real.pi / (2 * a))
    Integrable g ∧ MemLp g 2 ∧
      (∫ x, ‖g x‖ ^ 2) = Z ∧
      (∫ x in (Icc (-1 : ℝ) 1)ᶜ, ‖g x‖ ^ 2) ≤ (2 / 5) * Z * Real.exp (-2 * a) ∧
      (∫ t in (Icc (-(2 * a)) (2 * a))ᶜ, ‖angularFourier g t‖ ^ 2) ≤
        (2 / 5) * (2 * Real.pi) * Z * Real.exp (-2 * a) := by
  let g : ℝ → ℂ := fun x => (Real.exp (-a * x ^ 2) : ℂ)
  let Z := Real.sqrt (Real.pi / (2 * a))
  change Integrable g ∧ MemLp g 2 ∧ _ ∧ _ ∧ _
  have ha' : 0 < a := by positivity
  have hcont : Continuous g := by dsimp [g]; fun_prop
  have hsq (x : ℝ) : ‖g x‖ ^ 2 = Real.exp (-(2 * a) * x ^ 2) := by
    simp only [g, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      pow_two, ← Real.exp_add]
    congr 1
    ring
  have hi : Integrable g := by
    apply (integrable_exp_neg_mul_sq ha').mono hcont.aestronglyMeasurable
    exact Eventually.of_forall fun x => by
      simp only [g, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), le_refl]
  have hsqi : Integrable (fun x => ‖g x‖ ^ 2) := by
    simpa only [hsq] using integrable_exp_neg_mul_sq (by positivity : 0 < 2 * a)
  have hlp : MemLp g 2 := (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).mpr hsqi
  have hF (t : ℝ) : ‖angularFourier g t‖ ^ 2 =
      (Real.pi / a) * Real.exp (-(1 / (2 * a)) * t ^ 2) := by
    rw [angularFourier_real_gaussian ha', Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), mul_pow, Real.sq_sqrt (by positivity),
      pow_two, ← Real.exp_add]
    congr 2
    field_simp
    ring
  have hZpos : 0 < Z := by dsimp [Z]; positivity
  have hZsq : Z ^ 2 = Real.pi / (2 * a) := Real.sq_sqrt (by positivity)
  have hscale : (4 * a * Z) ^ 2 = 8 * Real.pi * a := by
    rw [mul_pow, hZsq]
    field_simp
    ring
  have hcoef : 5 ≤ 4 * a * Z := by
    apply (sq_le_sq₀ (by norm_num) (by positivity)).mp
    rw [hscale]
    have hpi := Real.pi_gt_d2
    nlinarith [mul_le_mul_of_nonneg_left ha Real.pi_pos.le]
  have hinv : 1 / (4 * a) ≤ Z / 5 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hfreqcoef : Real.pi / a / 2 ≤ (2 * Real.pi) * Z / 5 := by
    calc
      Real.pi / a / 2 = (2 * Real.pi) * (1 / (4 * a)) := by field_simp; norm_num
      _ ≤ (2 * Real.pi) * (Z / 5) :=
        mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = _ := by ring
  have hstail := integral_gaussian_tail_le (by positivity : 0 < 2 * a) (by norm_num : 0 < (1 : ℝ))
  have hftail := integral_gaussian_tail_le (by positivity : 0 < 1 / (2 * a))
    (by positivity : 0 < 2 * a)
  have hfst : -(1 / (2 * a)) * (2 * a) ^ 2 = -2 * a := by field_simp
  have hfden : 2 * (1 / (2 * a)) * (2 * a) = 2 := by field_simp
  rw [hfst, hfden] at hftail
  refine ⟨hi, hlp, ?_, ?_, ?_⟩
  · change (∫ x, ‖g x‖ ^ 2) = Z
    simp only [hsq, integral_gaussian, Z]
  · rw [integral_compl_Icc_even hsqi (fun x => by simp only [hsq, neg_sq]) zero_le_one]
    simp only [hsq]
    have hstail' : (∫ t in Ioi (1 : ℝ), Real.exp (-(2 * a) * t ^ 2)) ≤
        (1 / (4 * a)) * Real.exp (-2 * a) := by
      convert hstail using 1
      norm_num
      ring
    have h := mul_le_mul_of_nonneg_right hinv (Real.exp_pos (-2 * a)).le
    change 2 * (∫ t in Ioi (1 : ℝ), Real.exp (-(2 * a) * t ^ 2)) ≤
      (2 / 5) * Z * Real.exp (-2 * a)
    linarith
  · rw [integral_compl_Icc_even (angular_mass hi hlp).1
      (fun t => by simp only [hF, neg_sq]) (by positivity)]
    simp only [hF, integral_const_mul]
    have h := mul_le_mul_of_nonneg_left hftail (by positivity : 0 ≤ Real.pi / a)
    have h' := mul_le_mul_of_nonneg_right hfreqcoef (Real.exp_pos (-2 * a)).le
    nlinarith


private theorem energy_le_window_norm_mul_sq {A : ℝ} (hA : 0 < A) (f : WindowL2) :
    energy (2 / A) (windowProfile f) ≤ ‖windowOperator A‖ * ‖f‖ ^ 2 := by
  have hr : 0 < 2 / A := by positivity
  have he : 0 ≤ energy (2 / A) (windowProfile f) :=
    setIntegral_nonneg measurableSet_Ioi (fun t _ => mul_nonneg (density_pos hr t).le (sq_nonneg _))
  have h := congrArg norm (windowOperator_inner_self hA f)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg he] at h
  calc
    _ = ‖⟪f, windowOperator A f⟫_ℂ‖ := h.symm
    _ ≤ ‖f‖ * ‖windowOperator A f‖ := norm_inner_le_norm _ _
    _ ≤ ‖windowOperator A‖ * ‖f‖ ^ 2 := by
      calc
        _ ≤ ‖f‖ * (‖windowOperator A‖ * ‖f‖) :=
          mul_le_mul_of_nonneg_left ((windowOperator A).le_opNorm f) (norm_nonneg _)
        _ = _ := by ring

open D5.S3.Weil.ZetaGamma.FormCore.LineFourier in
private theorem window_gaussian_band {a : ℝ} (ha : 1 ≤ a) :
    let Z := Real.sqrt (Real.pi / (2 * a))
    ∃ f : WindowL2, ‖f‖ ^ 2 ≤ Z / 2 ∧ Function.Even (windowProfile f) ∧
      (Real.pi * Z / 2) * (1 - 2 * Real.exp (-2 * a)) ≤
        ∫ t in Icc (-(2 * a)) (2 * a), windowProfile f t := by
  let Z := Real.sqrt (Real.pi / (2 * a))
  let s := Icc (-1 : ℝ) 1
  let u := Icc (-(2 * a)) (2 * a)
  let g : ℝ → ℂ := fun x => (Real.exp (-a * x ^ 2) : ℂ)
  have hg := gaussian_mass_and_tails ha
  change Integrable g ∧ MemLp g 2 ∧ (∫ x, ‖g x‖ ^ 2) = Z ∧
    (∫ x in sᶜ, ‖g x‖ ^ 2) ≤ _ ∧
    (∫ t in uᶜ, ‖angularFourier g t‖ ^ 2) ≤ _ at hg
  obtain ⟨hi, h₂, hmass, hspatial, hspectral⟩ := hg
  have hf : MemLp g 2 windowMeasure :=
    (h₂.restrict s).smul_measure ENNReal.ofReal_ne_top
  let f := hf.toLp g
  have hfg : (f : ℝ → ℂ) =ᵐ[windowMeasure] g := hf.coeFn_toLp
  have hcast : (∫ x, ⟪f x, f x⟫_ℂ ∂windowMeasure) = (‖f‖ : ℂ) ^ 2 :=
    (L2.inner_def f f).symm.trans (inner_self_eq_norm_sq_to_K f)
  have hnormCast (x : ℝ) : ⟪f x, f x⟫_ℂ = (↑(‖f x‖ ^ 2) : ℂ) :=
    (inner_self_eq_norm_sq_to_K (f x)).trans (Complex.ofReal_pow _ _).symm
  simp only [hnormCast, ← Complex.ofReal_pow (‖f‖) 2] at hcast
  have hfnorm := Complex.ofReal_injective
    ((integral_complex_ofReal (μ := windowMeasure) (f := fun x => ‖f x‖ ^ 2)).symm.trans hcast)
  have hnorm : ‖f‖ ^ 2 ≤ Z / 2 := by
    have heq : (fun x => ‖f x‖ ^ 2) =ᵐ[windowMeasure] (fun x => ‖g x‖ ^ 2) := by
      filter_upwards [hfg] with x hx
      rw [hx]
    rw [← hfnorm, integral_congr_ae heq, windowMeasure,
      integral_smul_measure, ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]
    have h := setIntegral_le_integral (h₂.integrable_norm_pow (p := 2) (by norm_num))
      (Eventually.of_forall fun _ => sq_nonneg _) (s := s)
    rw [hmass] at h
    change (1 / 2) * (∫ x in s, ‖g x‖ ^ 2) ≤ Z / 2
    linarith
  have hfourier (t : ℝ) : windowFourier f t = angularFourier (s.indicator g) t / 2 := by
    rw [windowFourier, angularFourier_eq_integral]
    have heq : (fun x => phase t x * (s.indicator g) x) =
        s.indicator (fun x => phase t x * g x) := by
      ext x
      by_cases hx : x ∈ s <;> simp [hx]
    change (∫ x, phase t x * f x ∂windowMeasure) =
      (∫ x, phase t x * (s.indicator g) x) / 2
    rw [heq, integral_indicator measurableSet_Icc]
    have hfeq : (fun x => phase t x * f x) =ᵐ[windowMeasure] (fun x => phase t x * g x) := by
      filter_upwards [hfg] with x hx
      rw [hx]
    rw [integral_congr_ae hfeq, windowMeasure,
      integral_smul_measure, ENNReal.toReal_ofReal (by norm_num)]
    change ((1 / 2 : ℝ) • (∫ x in s, phase t x * g x)) = _
    rw [Complex.real_smul]
    push_cast
    ring
  have hprofile (t : ℝ) : windowProfile f t = (1 / 4) * ‖angularFourier (s.indicator g) t‖ ^ 2 := by
    rw [windowProfile, hfourier, norm_div, Complex.norm_ofNat]
    ring
  have hEvenG (x : ℝ) : (s.indicator g) (-x) = (s.indicator g) x := by
    have hm : -x ∈ s ↔ x ∈ s := by
      dsimp [s]
      rw [mem_Icc, mem_Icc]
      constructor <;> intro hx <;> constructor <;> linarith [hx.1, hx.2]
    by_cases hx : x ∈ s
    · simp [g, hx, hm.mpr hx]
    · have hnx : -x ∉ s := fun h => hx (hm.mp h)
      simp [hx, hnx]
  have hEvenF (t : ℝ) : angularFourier (s.indicator g) (-t) =
      angularFourier (s.indicator g) t := by
    simp only [angularFourier_eq_integral]
    change (∫ x, phase (-t) x * (s.indicator g) x) =
      ∫ x, phase t x * (s.indicator g) x
    rw [← integral_neg_eq_self (fun x => phase t x * (s.indicator g) x) volume]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by simp [hEvenG, phase, neg_mul, mul_neg]
  refine ⟨f, hnorm, fun t => by rw [hprofile, hEvenF, hprofile], ?_⟩
  have hband := angular_truncation_mass hi h₂ (s := s) (u := u) measurableSet_Icc measurableSet_Icc
  rw [hmass] at hband
  simp_rw [hprofile, integral_const_mul]
  change (Real.pi * Z / 2) * (1 - 2 * Real.exp (-2 * a)) ≤
    (1 / 4) * ∫ t in u, ‖angularFourier (s.indicator g) t‖ ^ 2
  nlinarith [mul_le_mul_of_nonneg_left hspatial (show 0 ≤ 2 * Real.pi by positivity)]


private theorem exp_tail_le_four_pow (n : ℕ) (hn : 1 ≤ n) :
    4 * Real.pi * Real.exp (-2 * n) ≤ 8 * (1 / 4 : ℝ) ^ n := by
  have hexp : 7 ≤ Real.exp 2 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 27 / 10)
      (show (27 / 10 : ℝ) ≤ Real.exp 1 from by linarith [Real.exp_one_gt_d9]) 2
    have heq : Real.exp 1 ^ 2 = Real.exp 2 := by
      rw [pow_two, ← Real.exp_add]
      norm_num
    rw [heq] at h
    linarith
  have h7 : Real.exp (-2) ≤ (1 / 7 : ℝ) := by
    rw [Real.exp_neg, one_div, inv_le_inv₀ (Real.exp_pos 2) (by norm_num)]
    exact hexp
  have h4 : Real.exp (-2) ≤ (1 / 4 : ℝ) := h7.trans (by norm_num)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [show -2 * (↑(k + 1) : ℝ) = ↑(k + 1) * -2 by ring, Real.exp_nat_mul,
    pow_succ, pow_succ]
  have hk := pow_le_pow_left₀ (Real.exp_pos (-2)).le h4 k
  have hcoef : 4 * Real.pi * Real.exp (-2) ≤ 2 := by
    have h := mul_le_mul_of_nonneg_left h7 (show 0 ≤ 4 * Real.pi by positivity)
    linarith [Real.pi_lt_d2]
  calc
    _ = (4 * Real.pi * Real.exp (-2)) * (Real.exp (-2)) ^ k := by ring
    _ ≤ 2 * (1 / 4 : ℝ) ^ k := by gcongr
    _ = _ := by ring

private theorem window_deficit_upper {A : ℝ} (hA : 0 < A) (n : ℕ) (hn : 1 ≤ n) :
    2 * Real.pi - A * ‖windowOperator A‖ ≤
      8 * Real.pi * n / A + 8 * (1 / 4 : ℝ) ^ n := by
  let a : ℝ := n
  let Z := Real.sqrt (Real.pi / (2 * a))
  have ha : 1 ≤ a := by
    change 1 ≤ (n : ℝ)
    exact_mod_cast hn
  have ha' : 0 < a := by positivity
  have hZ : 0 < Z := by dsimp [Z]; positivity
  have hZsq : Z ^ 2 = Real.pi / (2 * a) := Real.sq_sqrt (by positivity)
  have hZle : Z ≤ 2 := by
    apply (sq_le_sq₀ hZ.le (by norm_num)).mp
    rw [hZsq, div_le_iff₀ (by positivity)]
    linarith [Real.pi_lt_d2]
  obtain ⟨f, hf, hfeven, hfband⟩ := window_gaussian_band ha
  change ‖f‖ ^ 2 ≤ Z / 2 at hf
  change (Real.pi * Z / 2) * (1 - 2 * Real.exp (-2 * a)) ≤
    ∫ t in Icc (-(2 * a)) (2 * a), windowProfile f t at hfband
  have hnorm : ‖f‖ ≤ 1 := by
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
    linarith
  let r := 2 / A
  let R := 2 * a
  have hr : 0 < r := by dsimp [r]; positivity
  have hR : 0 < R := by dsimp [R]; positivity
  obtain ⟨u, hu, huv⟩ := windowProfile_translate f (-R)
  have hweight := shifted_energy_ge_symm_band hr hR (windowProfile_continuous f)
      (fun _ => sq_nonneg _)
      (fun t => pow_le_one₀ (norm_nonneg _) ((windowFourier_norm f t).trans hnorm))
      hfeven
  have hweight' : density r R * (∫ t in Icc (-R) R, windowProfile f t) ≤
      energy r (windowProfile u) := by
    convert hweight using 1
    congr 1
    funext t
    rw [huv, sub_eq_add_neg]
  have hband := mul_le_mul_of_nonneg_left hfband (density_pos hr R).le
  have huBound := energy_le_window_norm_mul_sq hA u
  rw [hu] at huBound
  change energy r (windowProfile u) ≤ ‖windowOperator A‖ * ‖f‖ ^ 2 at huBound
  have h := hband.trans (hweight'.trans (huBound.trans
    (mul_le_mul_of_nonneg_left hf (norm_nonneg _))))
  have hscaled : 2 * Real.pi * Real.exp (-(4 * a / A)) * (1 - 2 * Real.exp (-2 * a)) ≤
      A * ‖windowOperator A‖ := by
    have heq : -r * R = -(4 * a / A) := by dsimp [r, R]; ring
    rw [density, heq] at h
    have h' := mul_le_mul_of_nonneg_left h hA.le
    dsimp [r] at h'
    field_simp at h'
    simp only [← neg_mul] at h'
    nlinarith only [h']
  have hexp := Real.add_one_le_exp (-(4 * a / A))
  have hle : Real.exp (-(4 * a / A)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hsmall := mul_le_mul_of_nonneg_right hle (Real.exp_pos (-2 * a)).le
  have h1 : 2 * Real.pi - A * ‖windowOperator A‖ ≤
      8 * Real.pi * a / A + 4 * Real.pi * Real.exp (-2 * a) := by
    have hlin := mul_le_mul_of_nonneg_left hexp (show 0 ≤ 2 * Real.pi by positivity)
    have hprod := mul_le_mul_of_nonneg_left hsmall (show 0 ≤ 4 * Real.pi by positivity)
    simp only [div_eq_mul_inv] at hlin hscaled hprod ⊢
    nlinarith only [hscaled, hlin, hprod]
  dsimp [a] at h1
  exact h1.trans (add_le_add_right (exp_tail_le_four_pow n hn) _)

private theorem window_operator_deficit {A : ℝ} (hA : 0 < A) (n : ℕ) (hn : 1 ≤ n) :
    2 * Real.pi - A * (1 - Real.exp (-(2 * Real.pi / A))) ≤
      2 * Real.pi - A * ‖windowOperator A‖ ∧
    2 * Real.pi - A * ‖windowOperator A‖ ≤
      8 * Real.pi * n / A + 8 * (1 / 4 : ℝ) ^ n := by
  have hlo := spectralWindowValue_le_capped_mass hA
  rw [spectralWindowValue_eq_norm hA, show -(2 / A) * Real.pi = -(2 * Real.pi / A) by ring] at hlo
  exact ⟨sub_le_sub_left (mul_le_mul_of_nonneg_left hlo hA.le) _, window_deficit_upper hA n hn⟩

/-- Finite-width error bounds for the half-width times the physical Cauchy operator norm. -/
theorem physical_window_operator_deficit {A : ℝ} (hA : 0 < A) (n : ℕ) (hn : 1 ≤ n) :
    2 * Real.pi - A * (1 - Real.exp (-(2 * Real.pi / A))) ≤
      2 * Real.pi - A * ‖physicalOperator hA‖ ∧
    2 * Real.pi - A * ‖physicalOperator hA‖ ≤
      8 * Real.pi * n / A + 8 * (1 / 4 : ℝ) ^ n := by
  rw [physicalOperator_norm hA]
  exact window_operator_deficit hA n hn

end D5.S3.Analytic.Fourier.CauchyWindowDeficit
