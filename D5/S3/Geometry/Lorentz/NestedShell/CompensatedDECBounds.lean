/- GID: D5/S3/Geometry/Lorentz/NestedShell/CompensatedDECBounds
   generality: G
   mirror-B: D5/B/S3/Geometry/Lorentz/NestedShell/CompensatedDECBounds
   mirror-E: none(waiver:radius-resolved-two-shell-supremum)
   anchors: []
   utility: none
   digest: Joint sharp curvature budgets of compensated static DEC shell pairs. -/
import D5.S3.Geometry.Lorentz.NestedShell.MassCurvature

noncomputable section
open D5.S3.Geometry.Lorentz.NestedShell.MassCurvature (junction)
open Filter Topology
namespace D5.S3.Geometry.Lorentz.NestedShell.CompensatedDECBounds

/-- Incoming Schwarzschild root at the outer radius after the vacuum gap. -/
def vac (y x : ℝ) := Real.sqrt (1-y+y*x^2)

/-- Static surface DEC, after removing the common positive area factor from σ and pressure. -/
def surfaceDEC (l r : ℝ) : Prop := |(l-r)*(1/(l*r)-1)| ≤ 4*(l-r)

/-- Static reference shells on the ordinary branch. The inner radius sets the length unit. -/
structure Pair (y : ℝ) where
  inner : ℝ
  x : ℝ
  v : ℝ
  nonnegativeCenter : inner ≤ 1
  innerMass : x < inner
  outerMass : v < vac y x
  x_pos : 0 < x
  v_pos : 0 < v
  innerDEC : surfaceDEC inner x
  outerDEC : surfaceDEC (vac y x) v

/-- Exterior ADM mass, in units of the inner radius, along the affine compensated proper-mass path. -/
def energy {y : ℝ} (S : Pair y) (h : ℝ) :=
  junction (1/y) (junction 1 ((1-S.inner^2)/2) (S.inner-S.x+h))
    ((vac y S.x-S.v)/y-h*S.x/vac y S.x)

private theorem vac_pos {y : ℝ} (hy : 0<y) (h1 : y<1) (x : ℝ) : 0<vac y x :=
  Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sub_pos.mpr h1) (mul_nonneg hy.le (sq_nonneg _)))

private theorem vac_sq {y : ℝ} (hy : 0<y) (h1 : y<1) (x : ℝ) : (vac y x)^2=1-y+y*x^2 :=
  Real.sq_sqrt (by nlinarith [mul_nonneg hy.le (sq_nonneg x)])

private theorem dec_iff {l r : ℝ} (hr : 0<r) (hlr : r<l) (hl : l≤1) :
    surfaceDEC l r ↔ 1/5≤l*r := by
  have hp := mul_pos (hr.trans hlr) hr
  have hle : l*r≤1 := (mul_le_of_le_one_right (hr.trans hlr).le (hlr.le.trans hl)).trans hl
  have hnn : 0≤1/(l*r)-1 := sub_nonneg.mpr ((le_div_iff₀ hp).mpr (by simpa using hle))
  rw [surfaceDEC,abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hlr.le) hnn)]
  rw [mul_comm (4:ℝ),mul_le_mul_iff_right₀ (sub_pos.mpr hlr)]
  constructor
  · intro h
    have := (div_le_iff₀ hp).mp (show 1/(l*r)≤5 by linarith)
    linarith
  · intro h
    have := (div_le_iff₀ hp).mpr (show 1≤5*(l*r) by linarith)
    linarith

private def outRoot {y : ℝ} (S : Pair y) (h : ℝ) :=
  vac y (S.x-h)-vac y S.x+S.v+y*h*S.x/vac y S.x

private theorem energy_eq {y : ℝ} (hy : 0<y) (h1 : y<1) (S : Pair y) (h : ℝ) :
    energy S h=(1-(outRoot S h)^2)/(2*y) := by
  have hf : 0<S.inner := S.x_pos.trans S.innerMass
  have hi : junction 1 ((1-S.inner^2)/2) (S.inner-S.x+h) = (1-(S.x-h)^2)/2 := by
    rw [junction, show 1-2*((1-S.inner^2)/2)/1=S.inner^2 by ring,Real.sqrt_sq hf.le];ring
  rw [energy,hi,junction,show 1-2*((1-(S.x-h)^2)/2)/(1/y)=1-y+y*(S.x-h)^2 by field_simp; ring]
  change _ + _ * vac y (S.x-h) - _ = _
  have hw := vac_sq hy h1 (S.x-h)
  have hn := (vac_pos hy h1 S.x).ne'
  unfold outRoot
  field_simp [hy.ne', hn]
  linear_combination (norm:=ring) ((vac y S.x)^2)*hw

private def rootRate {y : ℝ} (S : Pair y) (h : ℝ) :=
  -y*(S.x-h)/vac y (S.x-h)+y*S.x/vac y S.x

private theorem vac_deriv {y : ℝ} (hy : 0<y) (h1 : y<1) (x h : ℝ) :
    HasDerivAt (fun t => vac y (x-t)) (-y*(x-h)/vac y (x-h)) h := by
  have ha := (hasDerivAt_id h).const_sub x
  have hr := (((ha.pow 2).const_mul y).const_add (1-y)).sqrt
    (show 1-y+y*(x-h)^2≠0 by nlinarith [mul_nonneg hy.le (sq_nonneg (x-h))])
  convert hr using 1 <;> simp [vac] ; ring

private theorem energy_derivatives {y : ℝ} (hy : 0<y) (h1 : y<1) (S : Pair y) :
    deriv (energy S) 0=0 ∧ deriv (deriv (energy S)) 0= -(1-y)*S.v/(vac y S.x)^3 := by
  have hroot (h : ℝ) : HasDerivAt (outRoot S) (rootRate S h) h := by
    have hv := vac_deriv hy h1 S.x h
    convert (((hv.sub_const _).add_const S.v).add ((((hasDerivAt_id h).const_mul y).mul_const S.x).div_const (vac y S.x))) using 1 <;> first | rfl | (simp [rootRate])
  have ee : deriv (energy S) = fun t => -(outRoot S t)*(rootRate S t)/y := by
    funext h
    rw [show energy S = _ from funext (energy_eq hy h1 S)]
    convert ((((hroot h).pow 2).const_sub 1).div_const (2*y)).deriv using 1; simp; ring
  have w0 := (vac_pos hy h1 S.x).ne'
  have hs := vac_sq hy h1 S.x
  have hrr : HasDerivAt (rootRate S) (y*(1-y)/(vac y S.x)^3) 0 := by
    have h := (((((hasDerivAt_id (0:ℝ)).const_sub S.x).const_mul (-y)).div (vac_deriv hy h1 S.x 0) (by simpa using w0)).add_const (y*S.x/vac y S.x))
    convert h using 1 <;> try rfl
    simp only [sub_zero,id_eq] 
    field_simp [w0]
    linear_combination (norm:=ring) -hs
  rw [ee]
  constructor
  · have hz : rootRate S 0=0 := by unfold rootRate; simp only [sub_zero]; ring
    change -outRoot S 0*rootRate S 0/y=0
    rw [hz];ring
  · convert (((hroot 0).neg.mul hrr).div_const y).deriv using 1; simp [outRoot,rootRate]; field_simp [hy.ne',w0]; ring


/-- Ratio to the reciprocal-radius difference and its proper-linewidth counterpart. -/
def response {y : ℝ} (S : Pair y) : ℝ × ℝ :=
  let e := -deriv (deriv (energy S)) 0/(1-y)
  (e,e/(S.x*S.v/vac y S.x))

/-- Least possible inner outgoing root in the closure of the two positive-mass DEC constraints. -/
def floorRoot (y : ℝ) := max (1/5) (Real.sqrt (1-(4/5)/y))

/-- Componentwise sharp energy and proper-linewidth budgets at fixed radius ratio. -/
def ceiling (y : ℝ) : ℝ × ℝ :=
  let x := floorRoot y
  let w := vac y x
  (1/w^2,1/(x*w^2))

private theorem floor_facts {y : ℝ} (hy : 0<y) (h1 : y<1) :
    0<floorRoot y ∧ floorRoot y<1 ∧ 1/5≤(vac y (floorRoot y))^2 := by
  have hx : 0 < floorRoot y := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/5) (le_max_left _ _)
  have hx1 : floorRoot y < 1 := by
    apply max_lt (by norm_num)
    rw [Real.sqrt_lt' (by norm_num : 0 < (1:ℝ))]
    have hv : 0<(4/5:ℝ)/y := by positivity
    linarith
  refine ⟨hx,hx1,?_⟩
  rw [vac_sq hy h1]
  have hsq : 1-(4/5)/y ≤ (floorRoot y)^2 := by
    exact (Real.sqrt_le_iff).mp (le_max_right _ _) |>.2
  nlinarith [mul_le_mul_of_nonneg_right hsq hy.le,div_mul_cancel₀ (4/5:ℝ) hy.ne']

-- Eliminating the two positive surface densities gives the two competing floors on x.
private theorem data_bounds {y : ℝ} (hy : 0<y) (h1 : y<1) (S : Pair y) :
    floorRoot y ≤ S.x ∧ vac y (floorRoot y) ≤ vac y S.x := by
  have hx1 := S.innerMass.le.trans S.nonnegativeCenter
  have hw1 : vac y S.x ≤ 1 := by
    apply (Real.sqrt_le_iff).mpr
    constructor
    · norm_num
    · nlinarith [mul_nonneg hy.le (mul_nonneg (sub_nonneg.mpr hx1) (show 0≤1+S.x by linarith [S.x_pos]))]
  have hf := (dec_iff S.x_pos S.innerMass S.nonnegativeCenter).mp S.innerDEC
  have hw := (dec_iff S.v_pos S.outerMass hw1).mp S.outerDEC
  have hwp := vac_pos hy h1 S.x
  have hsq := vac_sq hy h1 S.x
  have hx : floorRoot y ≤ S.x := by
    apply max_le
    · nlinarith [mul_le_mul_of_nonneg_right S.nonnegativeCenter S.x_pos.le]
    · apply (Real.sqrt_le_iff).mpr
      refine ⟨S.x_pos.le,?_⟩
      have hww := mul_le_mul_of_nonneg_left S.outerMass.le hwp.le
      have hr : (1-S.x^2)*y ≤ 4/5 := by nlinarith
      have hr2 := (le_div_iff₀ hy).mpr hr
      linarith
  refine ⟨hx,Real.sqrt_le_sqrt ?_⟩
  have hsf := (floor_facts hy h1).1
  nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsf.le hx 2) hy.le]

private theorem response_eq {y : ℝ} (hy : 0<y) (h1 : y<1) (S : Pair y) :
    response S = (S.v/(vac y S.x)^3,1/(S.x*(vac y S.x)^2)) := by
  rw [response,(energy_derivatives hy h1 S).2]
  have hv := (vac_pos hy h1 S.x).ne'
  have het := (sub_pos.mpr h1).ne'
  ext <;> simp <;> field_simp [hv,het,S.x_pos.ne',S.v_pos.ne'] <;> ring

private theorem bounded {y : ℝ} (hy : 0<y) (h1 : y<1) (S : Pair y) :
    (response S).1 < (ceiling y).1 ∧ (response S).2 ≤ (ceiling y).2 := by
  rw [response_eq hy h1 S,ceiling]
  obtain ⟨hx,hw⟩ := data_bounds hy h1 S
  have h0 := vac_pos hy h1 (floorRoot y)
  have h2 := vac_pos hy h1 S.x
  have hf := (floor_facts hy h1).1
  have hpow := pow_le_pow_left₀ h0.le hw 2
  constructor
  · change S.v/(vac y S.x)^3 < 1/(vac y (floorRoot y))^2
    calc
      _ < vac y S.x/(vac y S.x)^3 := div_lt_div_of_pos_right S.outerMass (by positivity)
      _ = 1/(vac y S.x)^2 := by field_simp
      _ ≤ _ := one_div_le_one_div_of_le (by positivity) hpow
  · apply one_div_le_one_div_of_le (mul_pos hf (pow_pos h0 _))
    exact mul_le_mul hx hpow (sq_nonneg _) S.x_pos.le

-- Both DEC inequalities hold for every positive step, even at the crossover radius.
private def xAt (y t : ℝ) := floorRoot y+t*(1-floorRoot y)

private def vAt (y t : ℝ) :=
  let w := vac y (xAt y t)
  (1-t)*w+t/(5*w)

private def family {y t : ℝ} (hy : 0<y) (h1 : y<1) (ht : 0<t) (ht1 : t<1) : Pair y := by
  obtain ⟨hf,hf1,hfw⟩ := floor_facts hy h1
  have hdiff := sub_pos.mpr hf1
  have hfx : floorRoot y < xAt y t := by unfold xAt; nlinarith [mul_pos ht hdiff]
  have hx := hf.trans hfx
  have hx1 : xAt y t < 1 := by unfold xAt; nlinarith [mul_pos (sub_pos.mpr ht1) hdiff]
  let w := vac y (xAt y t)
  have hwp : 0<w := vac_pos hy h1 _
  have hw1 : w≤1 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by norm_num,?_⟩
    nlinarith [mul_nonneg hy.le (mul_nonneg (sub_nonneg.mpr hx1.le) (show 0≤1+xAt y t by linarith))]
  have hws : 1/5 < w^2 := by
    change _ < (vac y (xAt y t))^2
    rw [vac_sq hy h1]
    rw [vac_sq hy h1] at hfw
    nlinarith [mul_pos hy (mul_pos (sub_pos.mpr hfx) (add_pos hx hf))]
  have hvw : w*vAt y t = (1-t)*w^2+t/5 := by
    change w*((1-t)*w+t/(5*w)) = _
    field_simp [hwp.ne']
  have hdec : 1/5 < w*vAt y t := by
    rw [hvw];nlinarith [mul_pos (sub_pos.mpr ht1) (sub_pos.mpr hws)]
  have hvp : 0 < vAt y t := pos_of_mul_pos_right (by linarith : 0 < w*vAt y t) hwp.le
  have hvw' : vAt y t<w := by
    apply (mul_lt_mul_iff_right₀ hwp).mp
    nlinarith [mul_pos ht (sub_pos.mpr hws)]
  exact {
    inner:=1
    x:=xAt y t
    v:=vAt y t
    nonnegativeCenter:=le_rfl
    innerMass:=hx1
    outerMass:=hvw'
    x_pos:=hx
    v_pos:=hvp
    innerDEC := (dec_iff hx hx1 le_rfl).mpr (by simpa using (le_max_left (1/5:ℝ) _).trans hfx.le)
    outerDEC := (dec_iff hvp hvw' hw1).mpr hdec.le}

/-- The two responses have a common upper bound at a fixed radius ratio. -/
def Fits (y : ℝ) (bound : ℝ × ℝ) :=
  ∀ S : Pair y, deriv (energy S) 0=0 ∧ (response S).1 < bound.1 ∧ (response S).2 ≤ bound.2

/-- The upper corner is attained in the closure along one sequence of strictly massive shell pairs. -/
theorem sharp (y : ℝ) (hy : 0<y) (h1 : y<1) :
    Fits y (ceiling y) ∧ ∃ seq : ℕ → Pair y,
      Tendsto (fun n => response (seq n)) atTop (𝓝 (ceiling y)) := by
  refine ⟨fun S => ⟨(energy_derivatives hy h1 S).1, bounded hy h1 S⟩,?_⟩
  let step : ℕ → ℝ := fun n => (1/2)*(1/((n:ℝ)+1))
  have ht (n : ℕ) : 0<step n := by dsimp [step]; positivity
  have ht1 (n : ℕ) : step n < 1 := by
    dsimp [step]
    have hn : (0:ℝ)≤n := by positivity
    have := (div_le_iff₀ (show 0<(n:ℝ)+1 by positivity)).mpr (show (1:ℝ)≤1*(n+1) by linarith)
    linarith
  have hs : Tendsto step atTop (𝓝 0) := by
    simpa [step] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul (1/2:ℝ)
  refine ⟨fun n => family hy h1 (ht n) (ht1 n),?_⟩
  simp_rw [response_eq hy h1]
  change Tendsto (fun n => (vAt y (step n)/(vac y (xAt y (step n)))^3,
    1/(xAt y (step n)*(vac y (xAt y (step n)))^2))) _ _
  have x0 : xAt y 0 = floorRoot y := by simp [xAt]
  have v0 : vAt y 0 = vac y (floorRoot y) := by simp [vAt,x0]
  have hw : vac y (xAt y 0) ≠ 0 := (vac_pos hy h1 _).ne'
  have hx : xAt y 0 ≠ 0 := by rw [x0]; exact (floor_facts hy h1).1.ne'
  have cx : ContinuousAt (xAt y) 0 := by unfold xAt; fun_prop
  have cw : ContinuousAt (fun t => vac y (xAt y t)) 0 := by unfold vac; fun_prop
  have cv : ContinuousAt (vAt y) 0 := by
    unfold vAt
    fun_prop (disch := positivity)
  have hh := (cv.div (cw.pow 3) (pow_ne_zero _ hw)).prodMk
    ((continuousAt_const (y:=(1:ℝ))).div (cx.mul (cw.pow 2)) (mul_ne_zero hx (pow_ne_zero _ hw)))
  convert hh.tendsto.comp hs using 1
  · rfl
  · congr 1
    change ceiling y=(vAt y 0/(vac y (xAt y 0))^3,1/(xAt y 0*(vac y (xAt y 0))^2))
    rw [x0,v0]
    unfold ceiling
    field_simp [(vac_pos hy h1 (floorRoot y)).ne']

end D5.S3.Geometry.Lorentz.NestedShell.CompensatedDECBounds
