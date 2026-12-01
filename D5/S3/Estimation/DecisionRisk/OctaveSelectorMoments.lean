/- GID: D5/S3/Estimation/DecisionRisk/OctaveSelectorMoments
   generality: G
   mirror-B: D5/B/S3/Estimation/DecisionRisk/OctaveSelectorMoments
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: At each interior selector mass a quartic bounds the attainable octave moments, giving an exact feasibility test for two-rate decoding under independent bit flips. -/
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


/-- Normalized quadratic moment of the leftmost interval with mass m/2. -/
def qLow (m : ℝ) : ℝ := ((1/2+m/2)^3-(1/2:ℝ)^3)*8/7

/-- Normalized quadratic moment of the rightmost interval with mass m/2. -/
def qHigh (m : ℝ) : ℝ := (1-(1-m/2)^3)*8/7

/-- Squared center of the interval of mass m/2 and quadratic coordinate q. -/
def centerSq (m q : ℝ) : ℝ := 7*q/(12*m)-(m/2)^2/12

/-- Normalized quartic moment of the minimizing interval. -/
def quarticFloor (m q : ℝ) : ℝ :=
  (160/31)*(m/2)*((centerSq m q)^2+(m/2)^2*(centerSq m q)/2+(m/2)^4/80)

/-- The two quadratic bounds and two quartic bounds, all in normalized coordinates. -/
def MomentRegion (m q z : ℝ) : Prop :=
  qLow m ≤ q ∧ q ≤ qHigh m ∧ quarticFloor m q ≤ z ∧ z ≤ 1-quarticFloor (1-m) (1-q)

private theorem q_dual (m : ℝ) : qLow (1-m)=1-qHigh m := by unfold qLow qHigh; ring

private theorem low_mass {m : ℝ} (hm : m ∈ Icc 0 1) {t : Selector}
    (ht : Admissible t) (h0 : moment 0 t=m/2) : 7/24*qLow m ≤ moment 2 t := by
  let b := 1/2+m/2
  have hab : 1/2 ≤ b := by dsimp [b]; linarith [hm.1]
  have hb : b ≤ 1 := by dsimp [b]; linarith [hm.2]
  have h := band_minimizes (1/2) b 0 1 (-b^2) ht
    (by
      intro x hx hh
      have z := pow_le_pow_left₀ (show 0 ≤ x by linarith [hh.1]) hh.2 2
      linarith)
    (by
      intro x hx hh
      have xb : b < x := lt_of_not_ge (fun z => hh ⟨hx.1,z⟩)
      have z := pow_le_pow_left₀ (show 0 ≤ b by linarith) xb.le 2
      linarith)
  rw [h0,band_moment 0 le_rfl hb hab,band_moment 2 le_rfl hb hab] at h
  dsimp [b] at h
  unfold qLow
  linarith

private theorem variable_extremizer {m q : ℝ} (hm : m∈Ioo 0 1)
    (hq : qLow m ≤ q ∧ q ≤ qHigh m) :
    ∃ s : Selector, Admissible s ∧ moment 0 s = m/2 ∧ moment 2 s = 7/24*q ∧
      moment 4 s = 31/160*quarticFloor m q ∧
      ∀ t : Selector, Admissible t → moment 0 t = m/2 → moment 2 t = 7/24*q → moment 4 s ≤ moment 4 t := by
  have hmpos := hm.1
  have dl : 0 < 12*m := by positivity
  have left : (1/2+m/4)^2 ≤ centerSq m q := by
    unfold centerSq; rw [le_sub_iff_add_le,le_div_iff₀ dl]
    have h := hq.1; unfold qLow at h; linarith
  have right : centerSq m q ≤ (1-m/4)^2 := by
    unfold centerSq; rw [sub_le_iff_le_add,div_le_iff₀ dl]
    have h := hq.2; unfold qHigh at h; linarith
  let u := Real.sqrt (centerSq m q)
  have hu2 : u^2 = centerSq m q := Real.sq_sqrt ((sq_nonneg _).trans left)
  have hl : 1/2+m/4 ≤ u := by
    calc _ = Real.sqrt ((1/2+m/4)^2) := (Real.sqrt_sq (by positivity)).symm
         _ ≤ _ := Real.sqrt_le_sqrt left
  have hr : u ≤ 1-m/4 := by
    calc _ ≤ Real.sqrt ((1-m/4)^2) := Real.sqrt_le_sqrt right
         _ = _ := Real.sqrt_sq (by linarith [hm.2])
  let a := u-m/4
  let b := u+m/4
  have ha : 1/2 ≤ a := by dsimp [a]; linarith
  have hb : b ≤ 1 := by dsimp [b]; linarith
  have hab : a ≤ b := by dsimp [a,b]; linarith
  have m0 : moment 0 (band a b)=m/2 := by rw [band_moment 0 ha hb hab]; dsimp [a,b]; ring
  have m2 : moment 2 (band a b)=7/24*q := by
    rw [band_moment 2 ha hb hab]
    have v := hu2
    unfold centerSq at v
    field_simp [hmpos.ne'] at v
    dsimp [a,b]
    linarith
  have m4 : moment 4 (band a b)=31/160*quarticFloor m q := by
    rw [band_moment 4 ha hb hab]
    calc _ = m/2*((u^2)^2+(m/2)^2*u^2/2+(m/2)^4/80) := by dsimp [a,b]; ring
         _ = _ := by rw [hu2]; unfold quarticFloor; ring
  exact ⟨band a b,admissible_band _ _,m0,m2,m4,fun _ ht h0 h2 =>
    quartic_min ha hab ht (h0.trans m0.symm) (h2.trans m2.symm)⟩

/-- Sharp normalized quadratic and quartic coordinates at any prescribed interior selector mass. -/
theorem octave_selector_variable_moments {m : ℝ} (hm : m ∈ Ioo 0 1) (q z : ℝ) :
    (∃ t : Selector, Admissible t ∧ moment 0 t=m/2 ∧ moment 2 t=7/24*q ∧ moment 4 t=31/160*z) ↔
      MomentRegion m q z := by
  obtain ⟨tot0,tot2,tot4⟩ := totals
  have hcm : 1-m ∈ Ioo 0 1 := ⟨by linarith [hm.2],by linarith [hm.1]⟩
  have flip (hr : qLow m ≤ q ∧ q ≤ qHigh m) : qLow (1-m) ≤ 1-q ∧ 1-q ≤ qHigh (1-m) := by
    constructor
    · rw [q_dual]; linarith [hr.2]
    · have h := q_dual (1-m); rw [sub_sub_cancel] at h; linarith [hr.1]
  constructor
  · rintro ⟨t,ht,h0,h2,h4⟩
    have ct := admissible_complement ht
    have c0 : moment 0 (complement t)=(1-m)/2 := by rw [complement_moment ht,tot0,h0]; ring
    have c2 : moment 2 (complement t)=7/24*(1-q) := by rw [complement_moment ht,tot2,h2]; ring
    have c4 : moment 4 (complement t)=31/160*(1-z) := by rw [complement_moment ht,tot4,h4]; ring
    have ql := low_mass ⟨hm.1.le,hm.2.le⟩ ht h0
    have qr := low_mass ⟨hcm.1.le,hcm.2.le⟩ ct c0
    rw [h2] at ql; rw [c2,q_dual] at qr
    have hr : qLow m ≤ q ∧ q ≤ qHigh m := ⟨by linarith,by linarith⟩
    obtain ⟨_,_,_,_,lo,hlo⟩ := variable_extremizer hm hr
    obtain ⟨_,_,_,_,hi,hhi⟩ := variable_extremizer hcm (flip hr)
    have l := hlo t ht h0 h2; have h := hhi (complement t) ct c0 c2
    rw [lo,h4] at l; rw [hi,c4] at h
    exact ⟨hr.1,hr.2,by linarith,by linarith⟩
  · rintro ⟨ql,qr,zl,zr⟩
    obtain ⟨l,hl,l0,l2,l4,_⟩ := variable_extremizer hm ⟨ql,qr⟩
    obtain ⟨s,hs,s0,s2,s4,_⟩ := variable_extremizer hcm (flip ⟨ql,qr⟩)
    let h := complement s
    have hh : Admissible h := admissible_complement hs
    have h0 : moment 0 h=m/2 := by dsimp [h]; rw [complement_moment hs,tot0,s0]; ring
    have h2 : moment 2 h=7/24*q := by dsimp [h]; rw [complement_moment hs,tot2,s2]; ring
    have h4 : moment 4 h=31/160*(1-quarticFloor (1-m) (1-q)) := by dsimp [h]; rw [complement_moment hs,tot4,s4]; ring
    by_cases same : quarticFloor m q = 1-quarticFloor (1-m) (1-q)
    · have hz : z = quarticFloor m q := by linarith
      exact ⟨l,hl,l0,l2,by rw [hz,l4]⟩
    · have pos : 0 < 1-quarticFloor (1-m) (1-q)-quarticFloor m q := by rcases lt_or_gt_of_ne same with hlt|hgt <;> linarith
      let w := (z-quarticFloor m q)/(1-quarticFloor (1-m) (1-q)-quarticFloor m q)
      have bounds : w ∈ Icc 0 1 := ⟨div_nonneg (by linarith) pos.le,(div_le_one pos).mpr (by linarith)⟩
      have ident : w*(1-quarticFloor (1-m) (1-q)-quarticFloor m q)=z-quarticFloor m q := div_mul_cancel₀ _ pos.ne'
      refine ⟨mix w l h,admissible_mix hl hh bounds,?_,?_,?_⟩
      · rw [mix_moment _ _ hl hh,l0,h0]; ring
      · rw [mix_moment _ _ hl hh,l2,h2]; ring
      · rw [mix_moment _ _ hl hh,l4,h4]; linear_combination 31/160*ident

/-- Outer-radius probability when the outgoing bit is one with probability u. -/
def channelRead (η p₀ p₁ u : ℝ) : ℝ := p₀+(p₁-p₀)*(η+(1-2*η)*u)

/-- For 0 ≤ η < 1/2 and 0 < m < 1, the largest slope of an ordered decoder
calibrated to return 1/2 at normalized mass m. -/
def maxWidth (η m : ℝ) : ℝ := (1/2)/(max m (1-m)+η/(1-2*η))

private theorem positive_cap {η m : ℝ} (hη : 0 ≤ η ∧ η < 1/2) (hm : m∈Ioo 0 1) :
    0 < max m (1-m)+η/(1-2*η) := by
  have d : 0 < 1-2*η := by linarith [hη.2]
  exact add_pos_of_pos_of_nonneg (lt_of_lt_of_le hm.1 (le_max_left _ _)) (div_nonneg hη.1 d.le)

private theorem admissible_const {m : ℝ} (hm : m∈Icc 0 1) : Admissible (fun _ => m) :=
  ⟨aestronglyMeasurable_const,Filter.Eventually.of_forall fun _ => hm⟩

private theorem const_moment (k : ℕ) (m : ℝ) :
    moment k (fun _ => m) = moment k (fun _ => 1)*m := by
  simp [moment,integral_mul_const]

private theorem slope_cap {η m p₀ p₁ : ℝ} (hn : 0 ≤ η ∧ η < 1/2) (hm : m∈Ioo 0 1)
    (hl : 0 ≤ p₀) (ho : p₀ ≤ p₁) (hh : p₁ ≤ 1) (hmean : channelRead η p₀ p₁ m=1/2) :
    (1-2*η)*(p₁-p₀) ∈ Icc 0 (maxWidth η m) := by
  let w := (1-2*η)*(p₁-p₀)
  let e := η/(1-2*η)
  have d : 0 < 1-2*η := by linarith [hn.2]
  have we : w*e = η*(p₁-p₀) := by dsimp [w,e]; field_simp [d.ne']
  have first : p₀+w*e+w*m=1/2 := by
    rw [we]; dsimp [w]; rw [← hmean]; unfold channelRead; ring
  have gap : w+2*(w*e)=p₁-p₀ := by rw [we]; dsimp [w]; ring
  refine ⟨mul_nonneg d.le (sub_nonneg.mpr ho),?_⟩
  change w ≤ (1/2)/(max m (1-m)+e)
  apply (le_div_iff₀ (positive_cap hn hm)).mpr
  rcases le_total m (1-m) with h|h
  · rw [max_eq_right h]; linarith
  · rw [max_eq_left h]; linarith

private theorem capacity_decoder {η m : ℝ} (hn : 0 ≤ η ∧ η < 1/2) (hm : m∈Ioo 0 1) :
    ∃ p₀ p₁ : ℝ, 0 ≤ p₀ ∧ p₀ ≤ p₁ ∧ p₁ ≤ 1 ∧
      ∀ u : ℝ, channelRead η p₀ p₁ u=1/2+maxWidth η m*(u-m) := by
  let w := maxWidth η m
  let e := η/(1-2*η)
  have d : 0 < 1-2*η := by linarith [hn.2]
  have epos : 0 ≤ e := div_nonneg hn.1 d.le
  have cap := positive_cap hn hm
  have pos : 0 < w := div_pos (by norm_num) cap
  have coeff : w*(max m (1-m)+e)=1/2 := div_mul_cancel₀ _ cap.ne'
  have lo := mul_le_mul_of_nonneg_left (add_le_add_right (le_max_left m (1-m)) e) pos.le
  have hi := mul_le_mul_of_nonneg_left (add_le_add_right (le_max_right m (1-m)) e) pos.le
  rw [add_comm e (max m (1-m)),coeff] at lo hi
  refine ⟨1/2-w*(m+e),1/2+w*(1-m+e),by linarith,?_,by linarith,?_⟩
  · nlinarith only [pos,mul_nonneg pos.le epos]
  · intro u
    change channelRead η _ _ u=1/2+w*(u-m)
    unfold channelRead; dsimp only [e]; field_simp [d.ne']; ring

private theorem slope_read (η p₀ p₁ m u : ℝ) :
    channelRead η p₀ p₁ u=channelRead η p₀ p₁ m+(1-2*η)*(p₁-p₀)*(u-m) := by
  unfold channelRead; ring

private theorem fixed_decoder {η m : ℝ} (hn : 0 ≤ η ∧ η < 1/2) (hm : m∈Ioo 0 1) (x y : ℝ) :
    (∃ (t : Selector) (p₀ p₁ : ℝ), Admissible t ∧ moment 0 t=m/2 ∧
      0≤p₀ ∧ p₀≤p₁ ∧ p₁≤1 ∧ channelRead η p₀ p₁ m=1/2 ∧
      channelRead η p₀ p₁ (24/7*moment 2 t)=1/2+x ∧ channelRead η p₀ p₁ (160/31*moment 4 t)=1/2+y) ↔
      MomentRegion m (m+x/maxWidth η m) (m+y/maxWidth η m) := by
  let W := maxWidth η m
  have hW : 0<W := div_pos (by norm_num) (positive_cap hn hm)
  constructor
  · rintro ⟨t,p₀,p₁,ht,h0,hl,ho,hh,hmean,hx,hy⟩
    let w := (1-2*η)*(p₁-p₀)
    have hw : w ∈ Icc 0 W := slope_cap hn hm hl ho hh hmean
    have ratio : w/W ∈ Icc 0 1 := ⟨div_nonneg hw.1 hW.le,(div_le_one hW).mpr hw.2⟩
    have hc := admissible_const (show m∈Icc 0 1 from ⟨hm.1.le,hm.2.le⟩)
    have ax : w*(24/7*moment 2 t-m)=x := by rw [slope_read η p₀ p₁ m,hmean] at hx; linarith
    have ay : w*(160/31*moment 4 t-m)=y := by rw [slope_read η p₀ p₁ m,hmean] at hy; linarith
    apply (octave_selector_variable_moments hm _ _).mp
    refine ⟨mix (w/W) (fun _ => m) t,admissible_mix hc ht ratio,?_,?_,?_⟩
    · rw [mix_moment _ _ hc ht,const_moment,totals.1,h0]; ring
    · change moment 2 _=7/24*(m+x/W)
      rw [mix_moment _ _ hc ht,const_moment,totals.2.1]
      field_simp [hW.ne']; linarith only [ax]
    · change moment 4 _=31/160*(m+y/W)
      rw [mix_moment _ _ hc ht,const_moment,totals.2.2]
      field_simp [hW.ne']; linarith only [ay]
  · intro h
    obtain ⟨t,ht,h0,hq,hz⟩ := (octave_selector_variable_moments hm _ _).mpr h
    obtain ⟨p₀,p₁,hl,ho,hh,hread⟩ := capacity_decoder hn hm
    refine ⟨t,p₀,p₁,ht,h0,hl,ho,hh,by rw [hread]; ring,?_,?_⟩
    · rw [hread,hq]; change 1/2+W*(24/7*(7/24*(m+x/W))-m)=1/2+x
      field_simp [hW.ne']; ring
    · rw [hread,hz]; change 1/2+W*(160/31*(31/160*(m+y/W))-m)=1/2+y
      field_simp [hW.ne']; ring

private theorem moment_comparison (k : ℕ) {t : Selector} (ht : Admissible t) :
    0 ≤ moment k t ∧ moment k t ≤ moment 0 t := by
  constructor
  · apply integral_nonneg_of_ae
    filter_upwards [ht.2,inPanel] with x hx hp
    exact mul_nonneg (pow_nonneg (show 0 ≤ x by linarith [hp.1]) k) hx.1
  · apply integral_mono_ae (integrable_mono k ht) (integrable_mono 0 ht)
    filter_upwards [ht.2,inPanel] with x hx hp
    simp only [pow_zero,one_mul]
    simpa using mul_le_mul_of_nonneg_right (pow_le_one₀ (show 0 ≤ x by linarith [hp.1]) hp.2 : x^k ≤ 1) hx.1

/-- An actual ordered two-rate decoder can attain the normalized moment offsets x and y
with a single flipped bit exactly when one mass satisfies the sharp interval inequalities.
Endpoint masses force both offsets to vanish, and the central target is attained at interior mass. -/
theorem noisy_octave_decoder (η x y : ℝ) (hn : 0 ≤ η ∧ η < 1/2) :
    (∃ (t : Selector) (p₀ p₁ : ℝ), Admissible t ∧ 0≤p₀ ∧ p₀≤p₁ ∧ p₁≤1 ∧
      channelRead η p₀ p₁ (2*moment 0 t)=1/2 ∧
      channelRead η p₀ p₁ (24/7*moment 2 t)=1/2+x ∧
      channelRead η p₀ p₁ (160/31*moment 4 t)=1/2+y) ↔
    ∃ m ∈ Ioo (0:ℝ) 1, MomentRegion m (m+x/maxWidth η m) (m+y/maxWidth η m) := by
  constructor
  · rintro ⟨t,p₀,p₁,ht,hl,ho,hh,h0,h2,h4⟩
    let m := 2*moment 0 t
    have hmass : moment 0 t=m/2 := by dsimp [m]; ring
    by_cases hm : m ∈ Ioo (0:ℝ) 1
    · exact ⟨m,hm,(fixed_decoder hn hm x y).mp ⟨t,p₀,p₁,ht,hmass,hl,ho,hh,h0,h2,h4⟩⟩
    · have b₂ := moment_comparison 2 ht
      have b₄ := moment_comparison 4 ht
      have c₂ := moment_comparison 2 (admissible_complement ht)
      have c₄ := moment_comparison 4 (admissible_complement ht)
      rw [complement_moment ht,complement_moment ht,totals.1,totals.2.1] at c₂
      rw [complement_moment ht,complement_moment ht,totals.1,totals.2.2] at c₄
      have endpoints : m ≤ 0 ∨ 1 ≤ m := by
        by_contra! h
        exact hm ⟨h.1,h.2⟩
      have same : 24/7*moment 2 t = m ∧ 160/31*moment 4 t = m := by
        rcases endpoints with left | right
        · constructor <;> linarith [b₂.1,b₂.2,b₄.1,b₄.2]
        · constructor <;> linarith [c₂.1,c₂.2,c₄.1,c₄.2]
      change channelRead η p₀ p₁ m=1/2 at h0
      rw [same.1,h0] at h2
      rw [same.2,h0] at h4
      have hx : x=0 := by linarith
      have hy : y=0 := by linarith
      refine ⟨1/2,⟨by norm_num,by norm_num⟩,?_⟩
      rw [hx,hy,zero_div,add_zero]
      exact (octave_selector_variable_moments (m := 1/2) ⟨by norm_num,by norm_num⟩ _ _).mp
        ⟨fun _ => 1/2,admissible_const ⟨by norm_num,by norm_num⟩,
          by rw [const_moment,totals.1]; ring,
          by rw [const_moment,totals.2.1],
          by rw [const_moment,totals.2.2]⟩
  · rintro ⟨m,hm,h⟩
    obtain ⟨t,p₀,p₁,ht,hmass,hl,ho,hh,h0,h2,h4⟩ := (fixed_decoder hn hm x y).mpr h
    refine ⟨t,p₀,p₁,ht,hl,ho,hh,?_,h2,h4⟩
    rw [hmass]; convert h0 using 2; ring

end D5.S3.Estimation.DecisionRisk.OctaveSelectorMoments
