/- GID: D5/S3/Observer/Conditioning/FourLabelledThroatInverse
   generality: G
   mirror-B: D5/B/S3/Observer/Conditioning/FourLabelledThroatInverse
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Two calibrated settings of the labelled throat measurement attain a sharp all-chord inverse bound. -/
import D5.S3.Observer.Conditioning.LabelledThroatAntipodes
import D5.S3.Observer.Conditioning.SharpCalibratedAntipodes

noncomputable section
namespace D5.S3.Observer.Conditioning.FourLabelledThroatInverse

open LabelledThroatAntipodes SharpCalibratedAntipodes

/-- The midpoint expressed in the second detector frame. -/
def rotated (c y : ℝ) : ℝ × ℝ := ((-7*c+24*y)/25,(-24*c-7*y)/25)

/-- Largest of the four like-label endpoint differences per unit chord length.
The midpoint and the half-angle pair together specify an oriented short arc. -/
def fourSecant (chord : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  let (c,y) := chord.1
  let (x,s) := chord.2
  let q := rotated c y
  max (secant c y x s) (secant q.1 q.2 x s)

private theorem unit_rot {c y : ℝ} (h : c^2+y^2=1) :
    (rotated c y).1^2+(rotated c y).2^2=1 := by
  dsimp [rotated]
  linear_combination h

private theorem homogeneous (a u v : ℝ) (ha : a≠0) :
    response (a*u) (a*v)=response u v := by
  unfold response
  rw [show 120*(a*u)*(a*v)=a^2*(120*u*v) by ring,
      show 225*(a*u)^2+289*(a*v)^2=a^2*(225*u^2+289*v^2) by ring,
      abs_mul, abs_of_nonneg (sq_nonneg a)]
  exact mul_div_mul_left _ _ (pow_ne_zero _ ha)

private def both (u v : ℝ) : ℝ :=
  max (response u v) (response (7*u-24*v) (24*u+7*v))

private theorem both_scale (a u v : ℝ) (ha : a≠0) : both (a*u) (a*v)=both u v := by
  unfold both
  rw [show 7*(a*u)-24*(a*v)=a*(7*u-24*v) by ring,
      show 24*(a*u)+7*(a*v)=a*(24*u+7*v) by ring,
      homogeneous _ _ _ ha,homogeneous _ _ _ ha]

private theorem chart_floor (u v : ℝ) (h : u≠0 ∨ v≠0) :
    140/Real.sqrt 4581161 ≤ both u v := by
  by_cases hu : u=0
  · subst u
    have hv : v≠0 := h.resolve_left (by simp)
    have sc := both_scale v 0 1 hv
    simp only [mul_zero,mul_one] at sc
    rw [sc]
    simpa [both,paired] using (sharp_pair_gap none).1
  · have sc := both_scale u 1 (v/u) hu
    rw [mul_one,show u*(v/u)=v by field_simp] at sc
    rw [sc]
    simpa [both,paired,add_comm] using (sharp_pair_gap (some (v/u))).1

private theorem twice_antipode (c y : ℝ) (h : c^2+y^2=1) :
    2*atAntipodes (c,y)=response y (-c) := by
  have e := (same_midpoint_minimum (c,y) 0 1 h (by norm_num) (by norm_num) (by norm_num)).2
  simp only at e
  rw [e, response]
  simp only [abs_mul,abs_neg,neg_sq,abs_of_pos (by norm_num : (0:ℝ)<120)]
  have d : 225*y^2+289*c^2=(900+256*c^2)/4 := by linear_combination 225*h
  rw [d, div_div_eq_mul_div]
  ring

private theorem antipodal_pair (c y : ℝ) (h : c^2+y^2=1) :
    2*fourSecant ((c,y),(0,1))=both y (-c) := by
  let q := rotated c y
  change 2*max (atAntipodes (c,y)) (atAntipodes q)=_
  rw [mul_max_of_nonneg _ _ (by norm_num),twice_antipode _ _ h,twice_antipode _ _ (unit_rot h)]
  unfold both
  congr 1
  change response ((-24*c-7*y)/25) (-((-7*c+24*y)/25))=_
  rw [show (-24*c-7*y)/25=(-1/25)*(7*y-24*(-c)) by ring,
      show -((-7*c+24*y)/25)=(-1/25)*(24*y+7*(-c)) by ring]
  exact homogeneous _ _ _ (by norm_num)

/-- All positive-length short circular chords have this four-output floor,
and an antipodal pair of endpoints attains it for an actual unit midpoint. -/
theorem sharp_four_output_floor (z : (ℝ × ℝ) × (ℝ × ℝ))
    (hm : z.1.1^2+z.1.2^2=1) (hh : z.2.1^2+z.2.2^2=1) (hx : 0≤z.2.1) (hs : 0<z.2.2) :
    70/Real.sqrt 4581161 ≤ fourSecant z ∧
      ∃ p : ℝ × ℝ, p.1^2+p.2^2=1 ∧ fourSecant (p,(0,1))=70/Real.sqrt 4581161 := by
  obtain ⟨⟨c,y⟩,x,s⟩ := z
  change c^2+y^2=1 at hm
  change x^2+s^2=1 at hh
  change 0≤x at hx
  change 0<s at hs
  constructor
  · have nz : y≠0 ∨ -c≠0 := by
      by_contra! he
      simp [he.1,neg_eq_zero.mp he.2] at hm
    have floor := chart_floor y (-c) nz
    rw [←antipodal_pair _ _ hm] at floor
    have order := max_le_max
      (same_midpoint_minimum (c,y) x s hm hh hx hs).1
      (same_midpoint_minimum (rotated c y) x s (unit_rot hm) hh hx hs).1
    change fourSecant ((c,y),(0,1)) ≤ fourSecant ((c,y),(x,s)) at order
    rw [show 140/Real.sqrt 4581161=2*(70/Real.sqrt 4581161) by ring] at floor
    linarith only [floor,order]
  · let t : ℝ := (-6168-3*Real.sqrt 4581161)/2023
    have ht : paired (some t)=140/Real.sqrt 4581161 :=
      ((sharp_pair_gap (some t)).2).mpr (Or.inl rfl)
    let r := Real.sqrt (1+t^2)
    have hr : 0<r := by dsimp [r]; positivity
    have hr2 : r^2=1+t^2 := Real.sq_sqrt (by positivity)
    have m : (-t/r)^2+(1/r)^2=1 := by field_simp; nlinarith only [hr2]
    refine ⟨(-t/r,1/r),m,?_⟩
    have study := antipodal_pair _ _ m
    have changeChart := both_scale (1/r) 1 t (by positivity)
    rw [mul_one,show 1/r*t=-(-t/r) by ring] at changeChart
    rw [changeChart] at study
    have ht' : both 1 t=140/Real.sqrt 4581161 := by simpa [both,paired,add_comm] using ht
    rw [ht',show 140/Real.sqrt 4581161=2*(70/Real.sqrt 4581161) by ring] at study
    exact mul_left_cancel₀ (by norm_num : (2:ℝ)≠0) study

end D5.S3.Observer.Conditioning.FourLabelledThroatInverse
