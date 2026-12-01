/- GID: D5/S3/Estimation/DecisionRisk/OctaveSelectorStability
   generality: G
   mirror-B: D5/B/S3/Estimation/DecisionRisk/OctaveSelectorStability
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A small quartic deficit forces an octave selector close to its interval. -/
import D5.S3.Estimation.DecisionRisk.OctaveSelectorMoments

noncomputable section
namespace D5.S3.Estimation.DecisionRisk.OctaveSelectorStability
open MeasureTheory Set
open D5.S3.Estimation.DecisionRisk.OctaveSelectorMoments


private abbrev μ := (volume : Measure ℝ).restrict panel

private instance panelFinite : IsFiniteMeasure μ := by constructor; simp [μ,panel]

/-- Unnormalised L¹ distance on the measured octave. -/
def discrepancy (a b : ℝ) (t : Selector) : ℝ := ∫ x, |t x - band a b x| ∂μ

private def tent (c r x : ℝ) : ℝ :=
  (Icc (c-r) c).indicator (fun y => y-(c-r)) x +
    (Ioc c (c+r)).indicator (fun y => (c+r)-y) x

private theorem tent_shape (c : ℝ) {r : ℝ} (hr : 0 ≤ r) (x : ℝ) :
    tent c r x = max (r-|x-c|) 0 := by
  unfold tent
  by_cases hl : x < c-r
  · have hn : x ∉ Icc (c-r) c := fun h => hl.not_ge h.1
    have hn' : x ∉ Ioc c (c+r) := fun h => by linarith [h.1]
    rw [indicator_of_notMem hn,indicator_of_notMem hn',abs_of_nonpos (by linarith : x-c ≤ 0),
      max_eq_right (by linarith)]
    ring
  by_cases hm : x ≤ c
  · have hin : x ∈ Icc (c-r) c := ⟨le_of_not_gt hl,hm⟩
    have hout : x ∉ Ioc c (c+r) := fun h => hm.not_gt h.1
    rw [indicator_of_mem hin,indicator_of_notMem hout,abs_of_nonpos (by linarith : x-c ≤ 0),
      max_eq_left (by linarith)]
    ring
  have hleft : x ∉ Icc (c-r) c := fun h => hm h.2
  rw [indicator_of_notMem hleft,abs_of_nonneg (by linarith : 0 ≤ x-c)]
  by_cases h : x ≤ c+r
  · rw [indicator_of_mem (show x ∈ Ioc c (c+r) from ⟨lt_of_not_ge hm,h⟩),max_eq_left (by linarith)]
    ring
  · rw [indicator_of_notMem (show x ∉ Ioc c (c+r) from fun h' => h h'.2),max_eq_right (by linarith)]
    ring

private theorem tent_integrable (c r : ℝ) : Integrable (tent c r) := by
  exact (((continuous_id.sub continuous_const).integrableOn_Icc).integrable_indicator measurableSet_Icc).add
    ((((continuous_const.sub continuous_id).integrableOn_Icc).mono_set Ioc_subset_Icc_self).integrable_indicator measurableSet_Ioc)

private theorem tent_integral (c : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ∫ x, tent c r x = r^2 := by
  let f := (Icc (c-r) c).indicator (fun y : ℝ => y-(c-r))
  let g := (Ioc c (c+r)).indicator (fun y : ℝ => (c+r)-y)
  have hf : Integrable f := (continuous_id.sub continuous_const).integrableOn_Icc.integrable_indicator measurableSet_Icc
  have hg : Integrable g := ((continuous_const.sub continuous_id).integrableOn_Icc.mono_set Ioc_subset_Icc_self).integrable_indicator measurableSet_Ioc
  change (∫ x, f x+g x) = _
  rw [integral_add hf hg]
  dsimp [f,g]
  have hi (u v : ℝ) : IntervalIntegrable (fun x : ℝ => x) volume u v := continuous_id.intervalIntegrable _ _
  have hc (u v val : ℝ) : IntervalIntegrable (fun _ : ℝ => val) volume u v := continuous_const.intervalIntegrable _ _
  rw [integral_indicator measurableSet_Icc,integral_indicator measurableSet_Ioc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : c-r ≤ c),← intervalIntegral.integral_of_le (by linarith : c ≤ c+r),
    intervalIntegral.integral_sub (hi (c-r) c) (hc (c-r) c (c-r)),
    intervalIntegral.integral_sub (hc c (c+r) (c+r)) (hi c (c+r)),
    integral_id,integral_id,intervalIntegral.integral_const,intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  ring

private def near (a b x : ℝ) := min |x-a| |x-b|

private theorem near_continuous (a b : ℝ) : Continuous (near a b) :=
  (continuous_id.sub continuous_const).abs.min (continuous_id.sub continuous_const).abs

private theorem norm_bound {h : ℝ → ℝ} (hh : ∀ᵐ x ∂μ, 0 ≤ h x ∧ h x ≤ 1) :
    ∀ᵐ x ∂μ, ‖h x‖ ≤ 1 := by
  filter_upwards [hh] with x hx
  simpa only [Real.norm_eq_abs,abs_of_nonneg hx.1] using hx.2

private theorem spread {h : ℝ → ℝ} (hm : AEStronglyMeasurable h μ)
    (hh : ∀ᵐ x ∂μ, 0 ≤ h x ∧ h x ≤ 1) (a b : ℝ) :
    (∫ x, h x ∂μ)^2 ≤ 8 * ∫ x, near a b x*h x ∂μ := by
  let D := ∫ x, h x ∂μ
  let r := D/4
  have hr : 0 ≤ r := div_nonneg (integral_nonneg_of_ae (hh.mono fun _ v => v.1)) (by norm_num)
  have hi : Integrable h μ := (integrable_const (1:ℝ)).mono' hm (norm_bound hh)
  have hi' : Integrable (fun x => near a b x*h x) μ :=
    (near_continuous a b).integrableOn_Icc.mul_bdd hm (norm_bound hh)
  have hp (c : ℝ) : ∀ᵐ x : ℝ, 0 ≤ tent c r x :=
    Filter.Eventually.of_forall fun x => by rw [tent_shape c hr]; exact le_max_right _ _
  have hu (c : ℝ) : ∫ x, tent c r x ∂μ ≤ r^2 := by
    rw [← tent_integral c hr]
    exact setIntegral_le_integral (tent_integrable c r) (hp c)
  have hpoint : ∀ᵐ x ∂μ, r*h x ≤ near a b x*h x + tent a r x + tent b r x := by
    filter_upwards [hh] with x hx
    rw [tent_shape a hr,tent_shape b hr]
    have aux (u v : ℝ) :
        r*h x ≤ u*h x + max (r-u) 0 + max (r-v) 0 := by
      by_cases hu : r ≤ u
      · nlinarith [mul_nonneg (sub_nonneg.mpr hu) hx.1,le_max_right (r-u) 0,le_max_right (r-v) 0]
      · nlinarith [mul_nonneg (show 0 ≤ r-u by linarith) (sub_nonneg.mpr hx.2),
          le_max_left (r-u) 0,le_max_right (r-v) 0]
    rcases le_total |x-a| |x-b| with hl|hr'
    · simpa only [near,min_eq_left hl] using aux _ _
    · unfold near
      rw [min_eq_right hr',add_right_comm (_*_) (max _ _) (max _ _)]
      exact aux _ _
  have ha := (tent_integrable a r).restrict (s:=panel)
  have hb := (tent_integrable b r).restrict (s:=panel)
  have hsub := integral_mono_ae (hi.const_mul r) ((hi'.add ha).add hb) hpoint
  have hsum : Integrable (fun x => near a b x*h x + tent a r x) μ := hi'.add ha
  change (∫ x, r*h x ∂μ) ≤ ∫ x, near a b x*h x + tent a r x + tent b r x ∂μ at hsub
  rw [integral_const_mul,integral_add hsum hb,integral_add hi' ha] at hsub
  have bound := add_le_add (hu a) (hu b)
  change r*D ≤ _ at hsub
  dsimp [r,D] at hsub bound
  nlinarith

private theorem edge_identification {a b : ℝ} (ha : a≤1/2)
    {t : Selector} (ht : Admissible t) (mass : moment 0 t=moment 0 (band a b))
    (second : moment 2 t=moment 2 (band a b)) : t=ᵐ[μ] band a b := by
  let B := band a b
  let c := max b (1/2:ℝ)
  let g := fun x : ℝ => (x^2-c^2)*(t x-B x)
  have hb := admissible_band a b
  have it : Integrable t μ := (integrable_const (1:ℝ)).mono' ht.1 (norm_bound ht.2)
  have ib : Integrable B μ := (integrable_const (1:ℝ)).mono' hb.1 (norm_bound hb.2)
  have wt (f : Selector) (hf : Admissible f) : Integrable (fun x : ℝ => x^2*f x) μ :=
    (show Integrable (fun x : ℝ => x^2) μ from (continuous_id.pow 2).integrableOn_Icc).mul_bdd hf.1 (norm_bound hf.2)
  have hfun : g=(fun x => (x^2*t x-x^2*B x)-c^2*(t x-B x)) := by funext x;dsimp [g];ring
  have gi : Integrable g μ := hfun ▸ ((wt _ ht).sub (wt _ hb)).sub ((it.sub ib).const_mul _)
  have low : (∫ x,t x ∂μ)=(∫ x,B x ∂μ) := by simpa [moment,B] using mass
  have hi : (∫ x,x^2*t x ∂μ)=(∫ x,x^2*B x ∂μ) := second
  have zero : ∫ x,g x ∂μ=0 := by
    have h1 : Integrable (fun x => x^2*t x-x^2*B x) μ := (wt _ ht).sub (wt _ hb)
    have h2 : Integrable (fun x => c^2*(t x-B x)) μ := (it.sub ib).const_mul _
    rw [hfun]
    change (∫ x, (x^2*t x-x^2*B x)-c^2*(t x-B x) ∂μ)=0
    rw [integral_sub h1 h2,
      integral_sub (wt _ ht) (wt _ hb),integral_const_mul,integral_sub it ib,low,hi]
    ring
  have panelmem : ∀ᵐ x ∂μ,x∈panel := ae_restrict_mem measurableSet_Icc
  have sign : ∀ᵐ x ∂μ, 0≤g x := by
    filter_upwards [ht.2,panelmem] with x tx xm
    change 1/2≤x ∧ x≤1 at xm
    have xp : 0≤x := by linarith [xm.1]
    by_cases h : x≤b
    · have xc : x≤c := h.trans (le_max_left _ _)
      have xx : x^2≤c^2 := pow_le_pow_left₀ xp xc 2
      simp only [g,B,band,indicator_of_mem (show x∈Icc a b from ⟨ha.trans xm.1,h⟩)]
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr xx) (sub_nonpos.mpr tx.2)
    · have cx : c≤x := max_le (le_of_not_ge h) xm.1
      have cp : 0≤c := le_trans (by norm_num) (le_max_right _ _)
      have xx := pow_le_pow_left₀ cp cx 2
      simp only [g,B,band,indicator_of_notMem (show x∉Icc a b from fun hx => h hx.2),sub_zero]
      exact mul_nonneg (sub_nonneg.mpr xx) tx.1
  have gz := (integral_eq_zero_iff_of_nonneg_ae sign gi).mp zero
  filter_upwards [gz,panelmem,ae_restrict_of_ae (volume.ae_ne c)] with x hx xm ne
  change (x^2-c^2)*(t x-B x)=0 at hx
  have xp : 0≤x := by change 1/2≤x ∧ x≤1 at xm;linarith [xm.1]
  have cp : 0≤c := le_trans (by norm_num) (le_max_right _ _)
  have diff : x^2-c^2≠0 := by
    intro eq
    exact ne ((sq_eq_sq₀ xp cp).mp (sub_eq_zero.mp eq))
  exact sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left diff)


private def score (a b x : ℝ) := (x^2-a^2)*(x^2-b^2)

private theorem score_continuous (a b : ℝ) : Continuous (score a b) := by unfold score; fun_prop

/-- Minimum of the endpoint-distance factor on the positive half-line starting at 1/2
when 1/2 ≤ a ≤ b. The two candidate points are 1/2 and the midpoint. -/
def stabilityWeight (a b : ℝ) : ℝ :=
  let m := (a+b)/2
  min ((1/2+a)*(1/2+b)*(b-1/2)) ((m+a)*(m+b)*((b-a)/2))

private theorem score_distance {a b x : ℝ} (ha : 1/2 ≤ a) (hx : x ∈ panel) (width : a ≤ b) :
    stabilityWeight a b * near a b x ≤ |score a b x| := by
  change 1/2 ≤ x ∧ x ≤ 1 at hx
  let m := (a+b)/2
  let h : ℝ := 1/2
  let g := fun u : ℝ => (u+a)*(u+b)*(b-u)
  have mid : a≤m ∧ m≤b := by dsimp [m]; constructor <;> linarith
  have hm : stabilityWeight a b ≤ g m := by
    have hm' : b-m=(b-a)/2 := by dsimp [m]; ring
    dsimp only [g]
    rw [hm']
    exact min_le_right _ _
  have hl : stabilityWeight a b ≤ g h := min_le_left _ _
  have far : stabilityWeight a b ≤ (x+a)*(x+b)*max |x-a| |x-b| := by
    rcases le_total x m with xm|mx
    · have xs : h≤x := hx.1
      let slope := b^2-(m^2+m*h+h^2)-a*(m+h)
      have chord : g x = g h + (x-h)*slope + (x-h)*(m-x)*(x+h+m+a) := by
        dsimp [g,slope]; ring
      have chordR : g m = g h + (m-h)*slope := by dsimp [g,slope]; ring
      have pos : 0≤(x-h)*(m-x)*(x+h+m+a) := by
        apply mul_nonneg (mul_nonneg (sub_nonneg.mpr xs) (sub_nonneg.mpr xm))
        dsimp [h,m]; linarith [hx.1]
      have gx : stabilityWeight a b ≤ g x := by
        rcases le_total 0 slope with up|down
        · linarith [mul_nonneg (sub_nonneg.mpr xs) up]
        · nlinarith only [hm,chordR,chord,pos,mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr xm) down]
      apply gx.trans
      dsimp only [g]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by linarith [hx.1]) (by linarith [hx.1]))
      exact le_trans (by linarith [neg_le_abs (x-b)]) (le_max_right _ _)
    · have left : m+a≤x+a := by linarith
      have right : m+b≤x+b := by linarith
      have pair := mul_le_mul left right (by linarith [mid.1] : 0≤m+b) (by linarith [hx.1] : 0≤x+a)
      have width' : b-m≤max |x-a| |x-b| :=
        le_trans (by dsimp [m] at mx ⊢; linarith [le_abs_self (x-a)]) (le_max_left _ _)
      exact hm.trans (mul_le_mul pair width' (sub_nonneg.mpr mid.2) (mul_nonneg (by linarith [hx.1]) (by linarith [hx.1])))
  have factor : score a b x = ((x+a)*(x+b))*((x-a)*(x-b)) := by unfold score; ring
  rw [factor,abs_mul,abs_mul (x-a) (x-b),abs_of_nonneg (show 0≤(x+a)*(x+b) from mul_nonneg (by linarith [hx.1]) (by linarith [hx.1]))]
  have nearpos : 0≤near a b x := le_min (abs_nonneg _) (abs_nonneg _)
  calc _ ≤ ((x+a)*(x+b)*max |x-a| |x-b|)*near a b x := mul_le_mul_of_nonneg_right far nearpos
       _ = _ := by
        rcases le_total |x-a| |x-b| with l|r
        · rw [near,min_eq_left l,max_eq_right l]; ring
        · rw [near,min_eq_right r,max_eq_left r]; ring

private theorem pairing {a b x t : ℝ} (hx : x ∈ panel) (ha : 1/2 ≤ a) (hab : a ≤ b)
    (ht : 0 ≤ t ∧ t ≤ 1) :
    |score a b x| * |t-band a b x| = score a b x*(t-band a b x) := by
  change 1/2 ≤ x ∧ x ≤ 1 at hx
  have hx0 : 0 ≤ x := by linarith [hx.1]
  have ha0 : 0 ≤ a := by linarith
  by_cases inside : x ∈ Icc a b
  · have hs : score a b x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr (pow_le_pow_left₀ ha0 inside.1 2))
      (sub_nonpos.mpr (pow_le_pow_left₀ hx0 inside.2 2))
    rw [band,indicator_of_mem inside,abs_of_nonpos hs,abs_of_nonpos (by linarith [ht.2] : t-1≤0)]
    ring
  · have hs : 0 ≤ score a b x := by
      by_cases h : x < a
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ hx0 h.le 2))
          (sub_nonpos.mpr (pow_le_pow_left₀ hx0 (h.le.trans hab) 2))
      · have h' : b < x := lt_of_not_ge (fun z => inside ⟨le_of_not_gt h,z⟩)
        exact mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ ha0 (le_of_not_gt h) 2))
          (sub_nonneg.mpr (pow_le_pow_left₀ (ha0.trans hab) h'.le 2))
    rw [band,indicator_of_notMem inside,sub_zero,abs_of_nonneg ht.1,abs_of_nonneg hs]

private theorem score_read (a b : ℝ) {t : Selector} (ht : Admissible t) :
    ∫ x, score a b x*t x ∂μ = moment 4 t-(a^2+b^2)*moment 2 t+a^2*b^2*moment 0 t := by
  have eq (x : ℝ) : score a b x=1*x^4+(-(a^2+b^2))*x^2+(a^2*b^2) := by unfold score;ring
  simp_rw [eq]
  rw [polynomial_read ht 1 (-(a^2+b^2)) (a^2*b^2)]
  ring

private theorem empty_identification {a b : ℝ} (width : ¬a<b) {t : Selector}
    (ht : Admissible t) (mass : moment 0 t=moment 0 (band a b)) : t=ᵐ[μ] band a b := by
  have hb0 : band a b =ᵐ[μ] (0 : Selector) := by
    have aeNo : ∀ᵐ x : ℝ ∂μ, x≠a := (ae_restrict_of_ae (volume.ae_ne a))
    filter_upwards [aeNo] with x ne
    have out : x∉Icc a b := by intro hx;exact ne (by linarith [hx.1,hx.2])
    simp [band,out]
  have mb : moment 0 (band a b)=0 := by
    simpa [moment] using (integral_congr_ae hb0)
  have mt : (∫ x,t x ∂μ)=0 := by simpa [moment] using mass.trans mb
  have it : Integrable t μ := (integrable_const (1:ℝ)).mono' ht.1 (norm_bound ht.2)
  exact ((integral_eq_zero_iff_of_nonneg_ae (ht.2.mono (fun _ v => v.1)) it).mp mt).trans hb0.symm

private theorem weight_positive {a b : ℝ} (ha : 1/2≤a) (width : a<b) :
    0<stabilityWeight a b := by
  unfold stabilityWeight
  apply lt_min <;> apply mul_pos
  · apply mul_pos <;> linarith
  · linarith
  · apply mul_pos <;> linarith
  · linarith

/-- Strengthens the original quartic stability bound and generalizes it to all real endpoints. -/
theorem selector_quartic_stability_all_endpoints {a b : ℝ}
    {t : Selector} (ht : Admissible t) (mass : moment 0 t = moment 0 (band a b))
    (second : moment 2 t = moment 2 (band a b)) :
    stabilityWeight a b*discrepancy a b t^2/8 ≤ moment 4 t - moment 4 (band a b) := by
  have exactCase (eq : t=ᵐ[μ] band a b) :
      stabilityWeight a b*discrepancy a b t^2/8 ≤ moment 4 t-moment 4 (band a b) := by
    have dist : discrepancy a b t=0 := by
      unfold discrepancy
      have z : (fun x => |t x-band a b x|) =ᵐ[μ] (0 : Selector) :=
        eq.mono fun x hx => by simp [hx]
      simpa using integral_congr_ae z
    have fourth : moment 4 t=moment 4 (band a b) :=
      integral_congr_ae (eq.mono fun x hx => by dsimp; rw [hx])
    rw [dist,fourth]; simp
  by_cases edge : a≤1/2
  · exact exactCase (edge_identification edge ht mass second)
  by_cases width : a<b
  case neg => exact exactCase (empty_identification width ht mass)
  have ha : 1/2≤a := le_of_not_ge edge
  let h := fun x => |t x-band a b x|
  have hi := admissible_band a b
  have hm : AEStronglyMeasurable h μ := (ht.1.sub hi.1).norm
  have hh : ∀ᵐ x ∂μ, 0 ≤ h x ∧ h x ≤ 1 := by
    filter_upwards [ht.2,hi.2] with x tx bx
    exact ⟨abs_nonneg _,abs_le.mpr ⟨by linarith [tx.1,bx.2],by linarith [tx.2,bx.1]⟩⟩
  have lo := spread hm hh a b
  have hnear : Integrable (fun x => near a b x*h x) μ :=
    (near_continuous a b).integrableOn_Icc.mul_bdd hm (norm_bound hh)
  have hscore (s : Selector) (hs : Admissible s) : Integrable (fun x => score a b x*s x) μ :=
    (score_continuous a b).integrableOn_Icc.mul_bdd hs.1 (norm_bound hs.2)
  have hout : ∀ᵐ x ∂μ, x ∈ panel := ae_restrict_mem measurableSet_Icc
  let K := stabilityWeight a b
  have hK : 0≤K := (weight_positive ha width).le
  have hpoint : ∀ᵐ x ∂μ, K*(near a b x*h x) ≤ score a b x*t x-score a b x*band a b x := by
    filter_upwards [hout,ht.2,hh] with x hx tx hx'
    have bound := mul_le_mul_of_nonneg_right (score_distance ha hx width.le) hx'.1
    have equal := pairing hx ha width.le tx
    change |score a b x| * h x = _ at equal
    calc K*(near a b x*h x) = (K*near a b x)*h x := by ring
         _ ≤ |score a b x| *h x := bound
         _ = _ := by rw [equal];ring
  have hs : Integrable (fun x => score a b x*t x-score a b x*band a b x) μ :=
    (hscore t ht).sub (hscore _ hi)
  have hcomp := integral_mono_ae (hnear.const_mul K) hs hpoint
  change (∫ x, K*(near a b x*h x) ∂μ) ≤ ∫ x, score a b x*t x-score a b x*band a b x ∂μ at hcomp
  rw [integral_const_mul,integral_sub (hscore t ht) (hscore _ hi),score_read a b ht,
    score_read a b hi,mass,second] at hcomp
  have weighted := mul_le_mul_of_nonneg_left lo hK
  change stabilityWeight a b*(∫ x, h x ∂μ)^2/8 ≤ _
  dsimp only [K] at weighted hcomp
  linarith

/-- Generalizes quartic equality on a fixed quadratic slice to every real endpoint pair. -/
theorem quartic_equality_iff_all_endpoints {a b : ℝ}
    {t : Selector} (ht : Admissible t) (mass : moment 0 t = moment 0 (band a b))
    (second : moment 2 t = moment 2 (band a b)) :
    moment 4 t = moment 4 (band a b) ↔ t =ᵐ[volume.restrict panel] band a b := by
  constructor
  · intro heq
    by_cases width : a<b
    case neg => exact empty_identification width ht mass
    by_cases edge : a≤1/2
    · exact edge_identification edge ht mass second
    have ha : 1/2<a := lt_of_not_ge edge
    have bound := selector_quartic_stability_all_endpoints ht mass second
    rw [heq,sub_self] at bound
    have coeff := weight_positive ha.le width
    have zero : discrepancy a b t = 0 := by
      by_contra ne
      have := mul_pos coeff (sq_pos_of_ne_zero ne)
      linarith
    have ht' : Integrable t μ := (integrable_const (1:ℝ)).mono' ht.1 (norm_bound ht.2)
    have hb := admissible_band a b
    have hb' : Integrable (band a b) μ := (integrable_const (1:ℝ)).mono' hb.1 (norm_bound hb.2)
    have nonneg : ∀ᵐ x ∂μ, 0 ≤ |t x-band a b x| := Filter.Eventually.of_forall (fun _ => abs_nonneg _)
    have hn := (integral_eq_zero_iff_of_nonneg_ae nonneg (ht'.sub hb').norm).mp zero
    filter_upwards [hn] with x hx
    exact sub_eq_zero.mp (abs_eq_zero.mp hx)
  · intro heq
    exact integral_congr_ae (heq.mono (fun x hx => by dsimp; rw [hx]))

private def strip (a b : ℝ) : Selector := (Ioc a b).indicator (fun _ => 1)

private theorem strip_integral (n : ℕ) {a b : ℝ} (ha : 1/2 ≤ a) (hb : b ≤ 1) (ord : a ≤ b) :
    moment n (strip a b) = (b^(n+1)-a^(n+1))/(n+1) := by
  have h : (fun x : ℝ => x^n*strip a b x) = (Ioc a b).indicator (fun x => x^n) := by
    funext x; by_cases hin : x ∈ Ioc a b <;> simp [strip,hin]
  rw [moment,h,setIntegral_indicator measurableSet_Ioc,panel,Set.inter_eq_right.mpr (show Ioc a b ⊆ Icc (1/2:ℝ) 1 from fun _ hx => ⟨ha.trans hx.1.le,hx.2.trans hb⟩),
    ← intervalIntegral.integral_of_le ord,integral_pow]

private theorem band_equal (a b : ℝ) : band a b =ᵐ[μ] strip a b := by
  have h : Ioc a b =ᵐ[μ] Icc a b := Ioc_ae_eq_Icc
  filter_upwards [h] with x hx
  change (x∈Ioc a b) = (x∈Icc a b) at hx
  simp only [band,strip,indicator_apply,← hx]

private theorem strip_weight (n : ℕ) (a b : ℝ) : Integrable (fun x : ℝ => x^n*strip a b x) μ := by
  have had : AEStronglyMeasurable (strip a b) μ := (measurable_const.indicator measurableSet_Ioc).aestronglyMeasurable
  have bound : ∀ᵐ x ∂μ, ‖strip a b x‖ ≤ (1:ℝ) :=
    Filter.Eventually.of_forall fun x => by by_cases h : x ∈ Ioc a b <;> simp [strip,h]
  exact (show Integrable (fun x : ℝ => x^n) μ from (continuous_id.pow n).integrableOn_Icc).mul_bdd had bound

private abbrev left : ℝ := 25/44
private abbrev right : ℝ := 9/11

/-- The two exchanged boundary widths have ratio 5/6, so their quadratic changes cancel. -/
private def exchange (e : ℝ) : Selector := fun x =>
  strip (left-e) left x + strip (left+e) (right-5*e/6) x + strip right (right+5*e/6) x

private theorem exchange_ok {e : ℝ} (he : 0 ≤ e) :
    Admissible (exchange e) := by
  have ms (a b : ℝ) : AEStronglyMeasurable (strip a b) μ := (measurable_const.indicator measurableSet_Ioc).aestronglyMeasurable
  refine ⟨((ms _ _).add (ms _ _)).add (ms _ _),Filter.Eventually.of_forall fun x => ?_⟩
  dsimp only [exchange,strip]
  simp only [indicator_apply,mem_Ioc]
  split_ifs <;> norm_num at * <;> linarith [show (left:ℝ)=25/44 from rfl,show (right:ℝ)=9/11 from rfl]

private theorem exchange_moment (n : ℕ) {e : ℝ} (he : 0 ≤ e) (cap : e ≤ 3/44) :
    moment n (exchange e) =
      (left^(n+1)-(left-e)^(n+1))/(n+1) +
      ((right-5*e/6)^(n+1)-(left+e)^(n+1))/(n+1) +
      ((right+5*e/6)^(n+1)-right^(n+1))/(n+1) := by
  let f := strip (left-e) left
  let g := strip (left+e) (right-5*e/6)
  let k := strip right (right+5*e/6)
  have eq : (fun x : ℝ => x^n*exchange e x) = fun x => (x^n*f x+x^n*g x)+x^n*k x := by funext x; dsimp [exchange,f,g,k]; ring
  have sub : Integrable (fun x : ℝ => x^n*f x+x^n*g x) μ := (strip_weight n _ _).add (strip_weight n _ _)
  rw [moment,eq,integral_add sub (strip_weight n _ _),integral_add (strip_weight n _ _) (strip_weight n _ _)]
  change moment n f+moment n g+moment n k = _
  dsimp [f,g,k]
  rw [strip_integral n (by dsimp [left]; linarith) (by norm_num [left]) (by linarith),
    strip_integral n (by dsimp [left]; linarith) (by dsimp [right]; linarith) (by dsimp [left,right]; linarith),
    strip_integral n (by norm_num [right]) (by dsimp [right]; linarith) (by linarith)]

private theorem baseline (n : ℕ) :
    moment n (band left right) = (right^(n+1)-left^(n+1))/(n+1) := by
  exact band_moment n (by norm_num [left]) (by norm_num [right]) (by norm_num [left,right])

private theorem exchange_distance {e : ℝ} (he : 0 ≤ e) (cap : e ≤ 3/44) :
    discrepancy left right (exchange e) = 11/3*e := by
  let gap := fun x => strip (left-e) left x + strip left (left+e) x +
    strip (right-5*e/6) right x + strip right (right+5*e/6) x
  have point : (fun x => |exchange e x-band left right x|) =ᵐ[μ] gap := by
    filter_upwards [band_equal left right] with x hx
    rw [hx]
    dsimp [gap,exchange,strip]
    simp only [indicator_apply,mem_Ioc]
    split_ifs <;> norm_num [left,right] at * <;> grind
  have piece (a b : ℝ) : Integrable (strip a b) μ := by simpa only [pow_zero,one_mul] using strip_weight 0 a b
  have cost {a b : ℝ} (ha : 1/2 ≤ a) (hb : b ≤ 1) (ord : a ≤ b) :
      ∫ x, strip a b x ∂μ = b-a := by simpa [moment] using strip_integral 0 ha hb ord
  rw [discrepancy,integral_congr_ae point]
  dsimp only [gap]
  have two : Integrable (fun x => strip (left-e) left x + strip left (left+e) x) μ := (piece _ _).add (piece _ _)
  have three : Integrable (fun x => strip (left-e) left x + strip left (left+e) x + strip (right-5*e/6) right x) μ :=
    two.add (piece _ _)
  rw [integral_add three (piece _ _),integral_add two (piece _ _),integral_add (piece _ _) (piece _ _)]
  rw [cost (by dsimp [left];linarith) (by norm_num [left]) (by linarith),
    cost (by norm_num [left]) (by dsimp [left];linarith) (by linarith),
    cost (by dsimp [right];linarith) (by norm_num [right]) (by linarith),
    cost (by norm_num [right]) (by dsimp [right];linarith) (by linarith)]
  ring

/-- An exact family of admissible rules with matched low moments, linear L¹ distance and quadratic quartic deficit. -/
theorem quadratic_order_attained {e : ℝ} (he : 0 ≤ e) (cap : e ≤ 3/44) :
    ∃ t : Selector, Admissible t ∧ moment 0 t = moment 0 (band (25/44) (9/11)) ∧
      moment 2 t = moment 2 (band (25/44) (9/11)) ∧
      discrepancy (25/44) (9/11) t = 11/3*e ∧
      moment 4 t-moment 4 (band (25/44) (9/11)) = 1525/1936*e^2-25/72*e^4 := by
  refine ⟨exchange e,exchange_ok he,?_,?_,exchange_distance he cap,?_⟩
  all_goals rw [exchange_moment _ he cap,baseline]; norm_num [left,right]; ring


@[deprecated selector_quartic_stability_all_endpoints +typeChanged (since := "2026-12-01")]
theorem selector_quartic_stability {a b : ℝ} (ha : 1/2 ≤ a) (width : a≤b)
    {t : Selector} (ht : Admissible t) (mass : moment 0 t = moment 0 (band a b))
    (second : moment 2 t = moment 2 (band a b)) :
    (a+1/2)*(b+1/2)*(b-a)*discrepancy a b t^2/16 ≤ moment 4 t - moment 4 (band a b) := by
  have hprod : 0 ≤ (a+1/2)*(b+1/2) := mul_nonneg (by linarith) (by linarith)
  have hco : (a+1/2)*(b+1/2)*(b-a)/2 ≤ stabilityWeight a b := by
    unfold stabilityWeight
    apply le_min
    · have h := mul_le_mul_of_nonneg_left (show (b-a)/2 ≤ b-1/2 by linarith) hprod
      linarith only [h]
    · have hshift : (a+1/2)*(b+1/2) ≤ ((a+b)/2+a)*((a+b)/2+b) := by
        apply mul_le_mul <;> linarith
      have h := mul_le_mul_of_nonneg_right hshift (sub_nonneg.mpr width)
      linarith only [h]
  have h := mul_le_mul_of_nonneg_right hco (sq_nonneg (discrepancy a b t))
  linarith only [h, selector_quartic_stability_all_endpoints ht mass second]

set_option linter.unusedVariables false in
@[deprecated quartic_equality_iff_all_endpoints +typeChanged (since := "2026-12-01")]
theorem quartic_equality_iff {a b : ℝ} (ha : 1/2 ≤ a)
    {t : Selector} (ht : Admissible t) (mass : moment 0 t = moment 0 (band a b))
    (second : moment 2 t = moment 2 (band a b)) :
    moment 4 t = moment 4 (band a b) ↔ t =ᵐ[volume.restrict panel] band a b := by
  exact quartic_equality_iff_all_endpoints ht mass second

end D5.S3.Estimation.DecisionRisk.OctaveSelectorStability
