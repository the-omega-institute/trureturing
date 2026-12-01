/- GID: D5/S3/Estimation/DecisionRisk/OctaveSelectorMoments
   generality: G
   mirror-B: D5/B/S3/Estimation/DecisionRisk/OctaveSelectorMoments
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A quartic selects the sharp two-moment region of bounded octave densities. -/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

noncomputable section
namespace D5.S3.Estimation.DecisionRisk.OctaveSelectorMoments
open MeasureTheory Set

abbrev Selector := ℝ → ℝ

def panel : Set ℝ := Icc (1/2) 1
private abbrev μ := (volume : Measure ℝ).restrict panel

/-- A selector may be changed on any null subset or outside the measured octave. -/
def Admissible (t : Selector) : Prop :=
  AEStronglyMeasurable t μ ∧ ∀ᵐ x ∂μ, 0 ≤ t x ∧ t x ≤ 1

/-- Unnormalised monomial moment of the selected part of the octave. -/
def moment (n : ℕ) (t : Selector) : ℝ := ∫ x, x^n*t x ∂μ

/-- A unit height selector on a closed subinterval. -/
def band (a b : ℝ) : Selector := (Icc a b).indicator (fun _ => 1)

private instance panelFinite : IsFiniteMeasure μ := by
  constructor
  simp [μ,panel]

private theorem inPanel : ∀ᵐ x ∂μ, x ∈ panel := ae_restrict_mem measurableSet_Icc

private theorem integrable_mono (n : ℕ) {t : Selector} (ht : Admissible t) :
    Integrable (fun x : ℝ => x^n*t x) μ := by
  apply (integrable_const (1:ℝ)).mono' ((continuous_id.pow n).aestronglyMeasurable.mul ht.1)
  filter_upwards [ht.2,inPanel] with x h hx
  change 1/2 ≤ x ∧ x ≤ 1 at hx
  have pos : 0 ≤ x := by linarith
  change ‖x^n*t x‖ ≤ 1
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (pow_nonneg pos n) h.1)]
  exact (mul_le_mul_of_nonneg_right (pow_le_one₀ pos hx.2) h.1).trans (by simpa using h.2)

private theorem admissible_band (a b : ℝ) : Admissible (band a b) := by
  refine ⟨(measurable_const.indicator measurableSet_Icc).aestronglyMeasurable,Filter.Eventually.of_forall fun x => ?_⟩
  by_cases h : x ∈ Icc a b <;> simp [band,h]

private theorem admissible_one : Admissible (fun _ => 1) :=
  ⟨aestronglyMeasurable_const,Filter.Eventually.of_forall fun _ => ⟨zero_le_one,le_rfl⟩⟩

private theorem band_moment (n : ℕ) {a b : ℝ} (ha : 1/2 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
    moment n (band a b) = (b^(n+1) - a^(n+1))/(n+1) := by
  have eq : (fun x : ℝ => x^n*band a b x) = (Icc a b).indicator (fun x => x^n) := by
    funext x
    by_cases h : x ∈ Icc a b <;> simp [band,h]
  rw [moment,eq,setIntegral_indicator measurableSet_Icc,panel, Set.inter_eq_right.mpr (Icc_subset_Icc ha hb),
    integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hab,integral_pow]

private theorem one_moment (n : ℕ) : moment n (fun _ => 1) =
    (1^(n+1) - (1/2 : ℝ)^(n+1))/(n+1) := by
  have eq : moment n (fun _ => 1) = moment n (band (1/2) 1) := by
    apply integral_congr_ae
    filter_upwards [inPanel] with x hx
    rw [band,Set.indicator_of_mem (show x∈Icc (1/2:ℝ) 1 from hx)]
  exact eq.trans (band_moment n le_rfl le_rfl (by norm_num))

private def complement (t : Selector) : Selector := fun x => 1-t x

private theorem admissible_complement {t : Selector} (ht : Admissible t) : Admissible (complement t) := by
  refine ⟨aestronglyMeasurable_const.sub ht.1,?_⟩
  filter_upwards [ht.2] with x h
  dsimp [complement]
  constructor <;> linarith [h.1,h.2]

private theorem complement_moment {t : Selector} (ht : Admissible t) (n : ℕ) :
    moment n (complement t) = moment n (fun _ => 1)-moment n t := by
  unfold moment complement
  simp_rw [mul_sub]
  exact integral_sub (integrable_mono n admissible_one) (integrable_mono n ht)


/-- An affine function of the three moments is also the integral of a polynomial score. -/
private theorem polynomial_read {t : Selector} (ht : Admissible t) (a b c : ℝ) :
    ∫ x, (a*x^4+b*x^2+c)*t x ∂μ = a*moment 4 t + b*moment 2 t + c*moment 0 t := by
  have eq : (fun x : ℝ => (a*x^4+b*x^2+c)*t x) =
      (fun x => a*(x^4*t x)+b*(x^2*t x)+c*(x^0*t x)) := by funext x; ring
  have hsum : Integrable (fun x : ℝ => a*(x^4*t x)+b*(x^2*t x)) μ :=
    ((integrable_mono 4 ht).const_mul a).add ((integrable_mono 2 ht).const_mul b)
  rw [eq,integral_add hsum
    ((integrable_mono 0 ht).const_mul c), integral_add ((integrable_mono 4 ht).const_mul a)
    ((integrable_mono 2 ht).const_mul b)]
  simp only [integral_const_mul,moment]

private theorem score_integrable {t : Selector} (ht : Admissible t) (a b c : ℝ) :
    Integrable (fun x : ℝ => (a*x^4+b*x^2+c)*t x) μ := by
  convert (((integrable_mono 4 ht).const_mul a).add ((integrable_mono 2 ht).const_mul b)).add
    ((integrable_mono 0 ht).const_mul c) using 1
  ext x
  simp only [Pi.add_apply]
  ring

private theorem band_minimizes (a b p q r : ℝ) {t : Selector} (ht : Admissible t)
    (inside : ∀ x ∈ panel, x ∈ Icc a b → p*x^4+q*x^2+r ≤ 0)
    (outside : ∀ x ∈ panel, x ∉ Icc a b → 0 ≤ p*x^4+q*x^2+r) :
    p*moment 4 (band a b)+q*moment 2 (band a b)+r*moment 0 (band a b) ≤
      p*moment 4 t+q*moment 2 t+r*moment 0 t := by
  rw [← polynomial_read (admissible_band a b),← polynomial_read ht]
  apply integral_mono_ae (score_integrable (admissible_band a b) _ _ _) (score_integrable ht _ _ _)
  filter_upwards [ht.2,inPanel] with x ht' hx
  by_cases h : x ∈ Icc a b
  · rw [band,Set.indicator_of_mem h]
    exact mul_le_mul_of_nonpos_left ht'.2 (inside x hx h)
  · simp only [band,Set.indicator_of_notMem h,mul_zero]
    exact mul_nonneg (outside x hx h) ht'.1

private theorem lower_q {t : Selector} (ht : Admissible t) (hm : moment 0 t=1/4) :
    19/56*(7/24) ≤ moment 2 t := by
  have h := band_minimizes (1/2) (3/4) 0 1 (-(3/4)^2) ht
    (by intro x hx h; change 1/2 ≤ x ∧ x ≤ 3/4 at h; nlinarith [sq_nonneg (x-1/2),mul_nonneg (sub_nonneg.mpr h.1) (sub_nonneg.mpr h.2)])
    (by intro x hx h; change 1/2 ≤ x ∧ x ≤ 1 at hx; have hh : 3/4 < x := lt_of_not_ge (fun z => h ⟨hx.1,z⟩); nlinarith [sq_nonneg (x-3/4)])
  rw [hm,band_moment 0 le_rfl (by norm_num) (by norm_num), band_moment 2 le_rfl (by norm_num) (by norm_num)] at h
  linarith

/-- Normalized lower boundary for the sixth clock moment at fourth coordinate q. -/
def lower (q : ℝ) : ℝ := (15680*q^2+280*q-1)/8928

private theorem quartic_min {a b : ℝ} (ha : 1/2 ≤ a) (hab : a ≤ b) {t : Selector} (ht : Admissible t)
    (h0 : moment 0 t=moment 0 (band a b)) (h2 : moment 2 t=moment 2 (band a b)) :
    moment 4 (band a b) ≤ moment 4 t := by
  have factor (x : ℝ) : 1*x^4+(-(a^2+b^2))*x^2+a^2*b^2 = (x^2-a^2)*(x^2-b^2) := by ring
  have h := band_minimizes a b 1 (-(a^2+b^2)) (a^2*b^2) ht
    (by
      intro x hx h
      rw [factor]
      exact mul_nonpos_of_nonneg_of_nonpos
        (sub_nonneg.mpr (pow_le_pow_left₀ (by linarith) h.1 2))
        (sub_nonpos.mpr (pow_le_pow_left₀ (by linarith [h.1]) h.2 2)))
    (by
      intro x hx h
      rw [factor]
      change 1/2 ≤ x ∧ x ≤ 1 at hx
      by_cases hh : x < a
      · apply mul_nonneg_of_nonpos_of_nonpos <;> apply sub_nonpos.mpr
        · exact pow_le_pow_left₀ (by linarith) hh.le 2
        · exact pow_le_pow_left₀ (by linarith) (hh.le.trans hab) 2
      · have hb : b < x := lt_of_not_ge (fun z => h ⟨le_of_not_gt hh,z⟩)
        exact mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (by linarith) (le_of_not_gt hh) 2))
          (sub_nonneg.mpr (pow_le_pow_left₀ (by linarith) hb.le 2)))
  rw [h0,h2] at h
  linarith


private theorem lower_extremizer {q : ℝ} (hq : 19/56 ≤ q ∧ q ≤ 37/56) :
    ∃ s : Selector, Admissible s ∧ moment 0 s = 1/4 ∧ moment 2 s = 7/24*q ∧
      moment 4 s = 31/160*lower q ∧
      ∀ t : Selector, Admissible t → moment 0 t = 1/4 → moment 2 t = 7/24*q → moment 4 s ≤ moment 4 t := by
  let u := Real.sqrt (7*q/6-1/192)
  have hu2 : u^2=7*q/6-1/192 := Real.sq_sqrt (by linarith [hq.1])
  have hleft : 5/8 ≤ u := by
    calc (5/8:ℝ) = Real.sqrt ((5/8:ℝ)^2) := (Real.sqrt_sq (by norm_num)).symm
         _ ≤ u := Real.sqrt_le_sqrt (by linarith [hq.1])
  have hright : u ≤ 7/8 := by
    calc u ≤ Real.sqrt ((7/8:ℝ)^2) := Real.sqrt_le_sqrt (by linarith [hq.2])
         _ = _ := Real.sqrt_sq (by norm_num)
  let a := u-1/8
  let b := u+1/8
  have ha : 1/2 ≤ a := by dsimp [a]; linarith
  have hb : b ≤ 1 := by dsimp [b]; linarith
  have hab : a ≤ b := by dsimp [a,b]; linarith
  have m0 : moment 0 (band a b)=1/4 := by rw [band_moment 0 ha hb hab]; dsimp [a,b]; ring
  have m2 : moment 2 (band a b)=7/24*q := by
    rw [band_moment 2 ha hb hab]
    dsimp [a,b]
    linear_combination hu2/4
  have m4 : moment 4 (band a b)=31/160*lower q := by
    rw [band_moment 4 ha hb hab]
    calc _ = (u^2)^2/4+u^2/128+1/81920 := by dsimp [a,b]; ring
         _ = _ := by rw [hu2]; unfold lower; ring
  exact ⟨band a b,admissible_band _ _,m0,m2,m4,fun _ ht hm hv => quartic_min ha hab ht (hm.trans m0.symm) (hv.trans m2.symm)⟩

private def mix (w : ℝ) (l h : Selector) : Selector := fun x => (1-w)*l x+w*h x

private theorem admissible_mix {l h : Selector} (hl : Admissible l) (hh : Admissible h)
    {w : ℝ} (hw : w∈Icc 0 1) : Admissible (mix w l h) := by
  refine ⟨(hl.1.const_mul (1-w)).add (hh.1.const_mul w),?_⟩
  filter_upwards [hl.2,hh.2] with x hx hy
  change 0 ≤ (1-w)*l x+w*h x ∧ (1-w)*l x+w*h x ≤ 1
  have h' := sub_nonneg.mpr hw.2
  constructor
  · exact add_nonneg (mul_nonneg h' hx.1) (mul_nonneg hw.1 hy.1)
  · nlinarith [mul_nonneg h' (sub_nonneg.mpr hx.2),mul_nonneg hw.1 (sub_nonneg.mpr hy.2)]

private theorem mix_moment (n : ℕ) (w : ℝ) {l h : Selector} (hl : Admissible l) (hh : Admissible h) :
    moment n (mix w l h) = (1-w)*moment n l + w*moment n h := by
  have eq : (fun x : ℝ => x^n*mix w l h x) = fun x => (1-w)*(x^n*l x)+w*(x^n*h x) := by
    funext x; unfold mix; ring
  rw [moment,eq,integral_add ((integrable_mono n hl).const_mul _) ((integrable_mono n hh).const_mul _)]
  simp only [integral_const_mul,moment]

private theorem totals :
    moment 0 (fun _ => 1) = 1/2 ∧ moment 2 (fun _ => 1) = 7/24 ∧ moment 4 (fun _ => 1) = 31/160 := by
  rw [one_moment 0,one_moment 2,one_moment 4]
  norm_num

/-- Exactly the points between the two explicit curves are the measured fourth
and sixth clock coordinates of a selector matching the second clock coordinate. -/
theorem octave_selector_moments (q z : ℝ) :
    (∃ t : Selector, Admissible t ∧ moment 0 t = 1/4 ∧ moment 2 t = 7/24*q ∧ moment 4 t = 31/160*z) ↔
      19/56 ≤ q ∧ q ≤ 37/56 ∧ lower q ≤ z ∧ z ≤ 1-lower (1-q) := by
  obtain ⟨tot0,tot2,tot4⟩ := totals
  constructor
  · rintro ⟨t,ht,h0,h2,h4⟩
    have ct := admissible_complement ht
    have c0 : moment 0 (complement t)=1/4 := by rw [complement_moment ht,tot0,h0]; norm_num
    have c2 : moment 2 (complement t)=7/24*(1-q) := by rw [complement_moment ht,tot2,h2]; ring
    have c4 : moment 4 (complement t)=31/160*(1-z) := by rw [complement_moment ht,tot4,h4]; ring
    have ql := lower_q ht h0
    have qr := lower_q ct c0
    rw [h2] at ql
    rw [c2] at qr
    have hr : 19/56 ≤ q ∧ q ≤ 37/56 := ⟨by linarith,by linarith⟩
    obtain ⟨_,_,_,_,lo,hlo⟩ := lower_extremizer hr
    obtain ⟨_,_,_,_,hi,hhi⟩ := lower_extremizer (q := 1-q) ⟨by linarith,by linarith⟩
    have l := hlo t ht h0 h2
    have h := hhi (complement t) ct c0 c2
    rw [lo,h4] at l
    rw [hi,c4] at h
    exact ⟨hr.1,hr.2,by linarith,by linarith⟩
  · rintro ⟨ql,qr,zl,zr⟩
    obtain ⟨l,hl,l0,l2,l4,_⟩ := lower_extremizer ⟨ql,qr⟩
    obtain ⟨s,hs,s0,s2,s4,_⟩ := lower_extremizer (q := 1-q) ⟨by linarith,by linarith⟩
    let h := complement s
    have hh : Admissible h := admissible_complement hs
    have h0 : moment 0 h=1/4 := by dsimp [h]; rw [complement_moment hs,tot0,s0]; norm_num
    have h2 : moment 2 h=7/24*q := by dsimp [h]; rw [complement_moment hs,tot2,s2]; ring
    have h4 : moment 4 h=31/160*(1-lower (1-q)) := by dsimp [h]; rw [complement_moment hs,tot4,s4]; ring
    by_cases same : lower q = 1-lower (1-q)
    · have hz : z = lower q := by linarith
      exact ⟨l,hl,l0,l2,by rw [hz,l4]⟩
    · have pos : 0 < 1-lower (1-q)-lower q := by rcases lt_or_gt_of_ne same with hlt|hgt <;> linarith
      let w := (z-lower q)/(1-lower (1-q)-lower q)
      have bounds : w ∈ Icc 0 1 := ⟨div_nonneg (by linarith) pos.le,(div_le_one pos).mpr (by linarith)⟩
      have ident : w*(1-lower (1-q)-lower q)=z-lower q := div_mul_cancel₀ _ pos.ne'
      refine ⟨mix w l h,admissible_mix hl hh bounds,?_,?_,?_⟩
      · rw [mix_moment _ _ hl hh,l0,h0]; ring
      · rw [mix_moment _ _ hl hh,l2,h2]; ring
      · rw [mix_moment _ _ hl hh,l4,h4]; linear_combination 31/160*ident

end D5.S3.Estimation.DecisionRisk.OctaveSelectorMoments
