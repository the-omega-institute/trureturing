/- GID: D5/S3/Geometry/WrappedGyroscope/WaistSpinGap
   generality: G
   mirror-B: D5/B/S3/Geometry/WrappedGyroscope/WaistSpinGap
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Matched radii strictly order the one- and two-turn terminal spin angles. -/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic

noncomputable section
namespace D5.S3.Geometry.WrappedGyroscope.WaistSpinGap
open Real

/-- Scalar and absolute vertical components of the one-turn spin product, in half-leg units. -/
def oneSpin (p q : ℝ) : ℝ × ℝ := (cos p*cos q, sin p*sin q)

/-- Half-angle spin product for the two choices of signed right bends. -/
def twoSpin (a b c : ℝ) (same : Bool) : ℝ × ℝ :=
  if same then (cos b*cos (a-c),sin b*|sin (a+c)|)
  else (cos b*cos (a+c),sin b*|sin (a-c)|)

/-- Unsigned spin rotation from the scalar and absolute vertical components. -/
def spinAngle (s : ℝ × ℝ) : ℝ := 2*arctan (s.2/s.1)

/-- On a common circle, the component difference strictly orders the spin angle in
reverse for strictly positive scalar coordinates and nonnegative vertical coordinates. -/
theorem equal_radius_angle_order (s t : ℝ × ℝ) (sx : 0<s.1) (tx : 0<t.1)
    (sy : 0≤s.2) (ty : 0≤t.2) (radius : s.1^2+s.2^2=t.1^2+t.2^2) :
    spinAngle t < spinAngle s ↔ s.1-s.2 < t.1-t.2 := by
  have order (x y u v : ℝ) (hx : 0<x) (hy : 0≤y) (hu : 0<u) (hv : 0≤v)
      (r : x^2+y^2=u^2+v^2) (h : x-y<u-v) : v/u<y/x := by
    have xu : x<u := by
      by_contra! c
      have yv : v<y := by linarith
      nlinarith [sq_le_sq' (by linarith : -x≤u) c, sq_lt_sq' (by linarith : -y<v) yv]
    have vy : v<y := by
      by_contra! c
      nlinarith [sq_lt_sq' (by linarith : -u<x) xu,sq_le_sq' (by linarith : -v≤y) c]
    rw [div_lt_div_iff₀ hu hx]
    exact (mul_lt_mul_of_pos_right vy hx).trans_le (mul_le_mul_of_nonneg_left xu.le hy)
  unfold spinAngle
  rw [mul_lt_mul_iff_right₀ (by norm_num : (0:ℝ)<2), arctan_lt_arctan_iff]
  constructor
  · intro h
    by_contra! le
    rcases le.eq_or_lt with eq | lt
    · have ex : s.1=t.1 := by
        by_contra n
        rcases lt_or_gt_of_ne n with a | a
        · have b : s.2<t.2 := by linarith
          nlinarith [sq_lt_sq' (by linarith : -t.1<s.1) a, sq_lt_sq' (by linarith : -t.2<s.2) b]
        · have b : t.2<s.2 := by linarith
          nlinarith [sq_lt_sq' (by linarith : -s.1<t.1) a, sq_lt_sq' (by linarith : -s.2<t.2) b]
      have ey : s.2=t.2 := by linarith
      rw [ex,ey] at h
      exact (lt_irrefl _ h)
    · exact (not_lt_of_ge (order _ _ _ _ tx ty sx sy radius.symm lt).le) h
  · exact order _ _ _ _ sx sy tx ty radius

private theorem trig_pos {x : ℝ} (l : 0<x) (u : x<π/2) : 0<sin x ∧ 0<cos x := by
  exact ⟨sin_pos_of_pos_of_lt_pi l (by linarith [pi_pos]),cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],u⟩⟩

private theorem half_squares (u : ℝ) :
    2*cos u^2=1+cos (2*u) ∧ 2*sin u^2=1-cos (2*u) := by
  rw [cos_two_mul]
  constructor <;> linarith [sin_sq_add_cos_sq u]

private theorem one_radius (p q : ℝ) :
    2*((oneSpin p q).1^2+(oneSpin p q).2^2)=1+cos (2*p)*cos (2*q) := by
  change 2*((cos p*cos q)^2+(sin p*sin q)^2)=_
  simp only [mul_pow]
  obtain ⟨cp,sp⟩:=half_squares p
  obtain ⟨cq,sq⟩:=half_squares q
  linear_combination (cos q^2)*cp + (sin q^2)*sp +
    ((1+cos (2*p))/2)*cq + ((1-cos (2*p))/2)*sq

private theorem two_radius (a b c : ℝ) (same : Bool) :
    2*((twoSpin a b c same).1^2+(twoSpin a b c same).2^2) =
      1+cos (2*a)*cos (2*b)*cos (2*c)+(if same then 1 else -1)*sin (2*a)*sin (2*c) := by
  have formula (d e : ℝ) :
      2*((cos b*cos d)^2+(sin b*|sin e|)^2) =
        1+(cos (2*d)-cos (2*e))/2+cos (2*b)*(cos (2*d)+cos (2*e))/2 := by
    simp only [mul_pow,sq_abs]
    obtain ⟨cb,sb⟩:=half_squares b
    obtain ⟨cd,_⟩:=half_squares d
    obtain ⟨_,se⟩:=half_squares e
    linear_combination (cos d^2)*cb + (sin e^2)*sb +
      ((1+cos (2*b))/2)*cd + ((1-cos (2*b))/2)*se
  cases same <;> simp only [twoSpin,Bool.false_eq_true,ite_false,ite_true] <;>
    rw [formula] <;> simp only [mul_add,mul_sub,cos_add,cos_sub] <;> ring

private theorem one_endpoint_gt (p q : ℝ) (hp : 0 < p) (hq : 0 < q)
    (hpm : p < π/2) (hqm : q < π/2) :
    cos (2*(p+q)) < cos (2*p)*cos (2*q) := by
  rw [mul_add, cos_add]
  exact sub_lt_self _ (mul_pos (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
    (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)))

private theorem sin_nonpos_large {t : ℝ} (hl : π ≤ t) (hu : t ≤ 2*π) : sin t ≤ 0 := by
  rw [← sin_pi_sub]
  exact sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)

private theorem same_left_bound (a b c : ℝ) (hb : 0 < b) (hc : 0 < c) (htotal : a+b+c < π)
    (h : cos (2*(a+b+c)) <
      cos (2*a)*cos (2*b)*cos (2*c)+sin (2*a)*sin (2*c)) : a < π/2 := by
  by_contra! hlong
  have hsa : sin (2*a) ≤ 0 := sin_nonpos_large (by linarith) (by linarith)
  have hsc : 0 < sin (2*c) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsac : sin (2*(a+c)) ≤ 0 := sin_nonpos_large (by linarith) (by linarith)
  have hsb : 0 < sin (2*b) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hdiff :
      cos (2*a)*cos (2*b)*cos (2*c)+sin (2*a)*sin (2*c)-cos (2*(a+b+c)) =
      (1+cos (2*b))*(sin (2*a)*sin (2*c))+sin (2*(a+c))*sin (2*b) := by
    rw [show a+b+c=(a+c)+b by ring, mul_add, cos_add, mul_add, cos_add]
    ring
  have hprod := mul_nonpos_of_nonneg_of_nonpos
    (show 0 ≤ 1+cos (2*b) by linarith [neg_one_le_cos (2*b)])
    (mul_nonpos_of_nonpos_of_nonneg hsa hsc.le)
  linarith [mul_nonpos_of_nonpos_of_nonneg hsac hsb.le]

private theorem opposite_sum_bound (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hbmax : b < π/2) (htotal : a+b+c < π)
    (h : cos (2*(a+b+c)) <
      cos (2*a)*cos (2*b)*cos (2*c)-sin (2*a)*sin (2*c)) : a+c < π/2 := by
  by_contra! hlong
  let A := a+c
  have hAr : A < π := by dsimp [A]; linarith
  have hCA : cos A ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le (by linarith)
    (by linarith [pi_pos])
  have hsum : 0 < sin (A+b) := sin_pos_of_pos_of_lt_pi (by dsimp [A]; linarith)
    (by dsimp [A]; linarith)
  have hcb : 0 < cos b := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hbmax⟩
  have hsb : 0 < sin b := sin_pos_of_pos_of_lt_pi hb (by linarith)
  have hsa : 0 < sin A := sin_pos_of_pos_of_lt_pi (by dsimp [A]; linarith) hAr
  have complement : 0 < 2*cos b*sin A + sin b*cos A := by
    rw [sin_add] at hsum
    linarith [mul_pos hcb hsa]
  have radius :
      2*((cos b*cos A)^2+(sin b*sin (a-c))^2)-1 =
        cos (2*a)*cos (2*b)*cos (2*c)-sin (2*a)*sin (2*c) := by
    have he := two_radius a b c false
    simp only [twoSpin, Bool.false_eq_true, ite_false, mul_pow, sq_abs] at he ⊢
    dsimp [A]
    linarith
  have diff :
      cos (A+b)^2-((cos b*cos A)^2+(sin b*sin (a-c))^2) =
       sin b*(-cos A)*(2*cos b*sin A+sin b*cos A)+sin b^2*cos (a-c)^2 := by
    rw [cos_add]
    linear_combination (sin b^2)*(sin_sq_add_cos_sq A) -
      sin b^2*(sin_sq_add_cos_sq (a-c))
  have nonnegative : 0 ≤ sin b*(-cos A)*(2*cos b*sin A+sin b*cos A)+sin b^2*cos (a-c)^2 :=
    add_nonneg (mul_nonneg (mul_nonneg hsb.le (neg_nonneg.mpr hCA)) complement.le)
      (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  rw [← radius, show a+b+c=A+b by dsimp [A]; ring, cos_two_mul] at h
  linarith


private theorem middle_bound (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (total : a+b+c < π) (same : Bool)
    (h : cos (2*(a+b+c)) < cos (2*a)*cos (2*b)*cos (2*c) +
      (if same then 1 else -1)*sin (2*a)*sin (2*c)) : b < π/2 := by
  by_contra! hlong
  let A := a+c
  have Apos : 0 < A := by dsimp [A]; linarith
  have Amax : A < π/2 := by dsimp [A]; linarith
  have bmax : b < π := by linarith
  have sinb : 0 < sin b := sin_pos_of_pos_of_lt_pi hb bmax
  have cosb : cos b ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le hlong (by linarith [pi_pos])
  have cosA : 0 < cos A := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], Amax⟩
  have sinA : 0 < sin A := sin_pos_of_pos_of_lt_pi Apos (by linarith [pi_pos])
  have plustarget : cos (2*(a+b+c)) <
      cos (2*a)*cos (2*b)*cos (2*c)+sin (2*a)*sin (2*c) := by
    cases same
    · simp only [Bool.false_eq_true, ite_false] at h
      have s1 : 0 < sin (2*a) := sin_pos_of_pos_of_lt_pi (by linarith) (by dsimp [A] at Amax; linarith)
      have s2 : 0 < sin (2*c) := sin_pos_of_pos_of_lt_pi (by linarith) (by dsimp [A] at Amax; linarith)
      nlinarith [mul_pos s1 s2]
    · simpa using h
  have sumSin : 0 < sin (A+b) := sin_pos_of_pos_of_lt_pi (by linarith) (by dsimp [A]; linarith)
  have bracket : 0 < 2*cos A*sin b+cos b*sin A := by
    rw [sin_add] at sumSin
    linarith [mul_pos cosA sinb]
  have radius := two_radius a b c true
  simp only [twoSpin, ite_true, one_mul, mul_pow, sq_abs] at radius
  change 2*(cos b^2*cos (a-c)^2+sin b^2*sin A^2) =
    1+cos (2*a)*cos (2*b)*cos (2*c)+sin (2*a)*sin (2*c) at radius
  have diff :
      cos (A+b)^2-(cos b^2*cos (a-c)^2+sin b^2*sin A^2) =
      (-cos b)*sin A*(2*cos A*sin b+cos b*sin A)+cos b^2*sin (a-c)^2 := by
    rw [cos_add]
    linear_combination cos b^2*(sin_sq_add_cos_sq A)-cos b^2*(sin_sq_add_cos_sq (a-c))
  have diffNonneg : 0 ≤ (-cos b)*sin A*(2*cos A*sin b+cos b*sin A)+cos b^2*sin (a-c)^2 :=
    add_nonneg (mul_nonneg (mul_nonneg (neg_nonneg.mpr cosb) sinA.le) bracket.le)
      (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  rw [show a+b+c=A+b by dsimp [A]; ring, cos_two_mul] at plustarget
  linarith

private theorem shortTwoEndpoint (a b c : ℝ) (same : Bool)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hL : a+b+c < π/2) :
    cos (2*(a+b+c)) < cos (2*a)*cos (2*b)*cos (2*c) +
      (if same then 1 else -1)*sin (2*a)*sin (2*c) := by
  have ⟨sa, _⟩ := trig_pos ha (by linarith : a < π/2)
  have ⟨sb, cb⟩ := trig_pos hb (by linarith : b < π/2)
  have ⟨sc, _⟩ := trig_pos hc (by linarith : c < π/2)
  have ⟨sac, _⟩ := trig_pos (by linarith : 0 < a+c) (by linarith : a+c < π/2)
  have ⟨_, cL⟩ := trig_pos (by linarith : 0 < a+b+c) hL
  have first : cos (a+b+c) < cos b * cos (a+c) := by
    rw [show a+b+c = b+(a+c) by ring, cos_add]
    exact sub_lt_self _ (mul_pos sb sac)
  have scalar : cos (a+b+c) < (twoSpin a b c same).1 := by
    cases same
    · simpa [twoSpin] using first
    · change cos (a+b+c) < cos b * cos (a-c)
      apply first.trans_le
      apply mul_le_mul_of_nonneg_left _ cb.le
      rw [cos_add, cos_sub]
      linarith [mul_pos sa sc]
  have sq := sq_lt_sq' (by linarith : -(twoSpin a b c same).1 < cos (a+b+c)) scalar
  rw [cos_two_mul]
  linarith [two_radius a b c same, sq_nonneg (twoSpin a b c same).2]

private theorem forcedOnePos (a b c p q : ℝ) (same : Bool)
    (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (lengths : p+q=a+b+c) (angles : p<π/2 ∧ q<π/2)
    (sameEndpoint : cos (2*p)*cos (2*q) = cos (2*a)*cos (2*b)*cos (2*c) +
       (if same then 1 else -1)*sin (2*a)*sin (2*c)) : 0 < p := by
  by_contra! hp
  have hq : 0 < q := by linarith
  have hs : sin (2*p) ≤ 0 :=
    sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith [angles.2])
  have hsq : 0 ≤ sin (2*q) :=
    (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [angles.2])).le
  have h := shortTwoEndpoint a b c same ha hb hc (by linarith [angles.2])
  rw [← sameEndpoint, ← lengths, mul_add, cos_add] at h
  linarith [mul_nonpos_of_nonpos_of_nonneg hs hsq]

/-- For positive three-leg half-lengths, with both one-turn half-lengths below π/2, the explicit spin readings
of either two-turn sign class have a smaller unsigned angle than the endpoint-matched
one-turn reading. All five arguments are half the corresponding angular leg lengths. -/
theorem waist_spin_strict (a b c p q : ℝ) (same : Bool)
    (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (lengths : p+q=a+b+c) (angles : p<π/2 ∧ q<π/2)
    (sameEndpoint : cos (2*p)*cos (2*q) = cos (2*a)*cos (2*b)*cos (2*c) +
       (if same then 1 else -1)*sin (2*a)*sin (2*c)) :
    spinAngle (twoSpin a b c same) < spinAngle (oneSpin p q) := by
  have hp := forcedOnePos a b c p q same ha hb hc lengths angles sameEndpoint
  have hq := forcedOnePos a b c q p same ha hb hc
    (by simpa [add_comm] using lengths) ⟨angles.2, angles.1⟩
    (by simpa only [mul_comm (cos (2*q)) (cos (2*p))] using sameEndpoint)
  have matchRadius : (oneSpin p q).1^2+(oneSpin p q).2^2 =
      (twoSpin a b c same).1^2+(twoSpin a b c same).2^2 := by
    linarith [one_radius p q,two_radius a b c same]
  obtain ⟨pmax,qmax⟩ := angles
  have total : a+b+c < π := by linarith
  have upper := one_endpoint_gt p q hp hq pmax qmax
  rw [lengths,sameEndpoint] at upper
  have bmax := middle_bound a b c ha hb hc total same upper
  have outer : if same then a<π/2 ∧ c<π/2 else a+c<π/2 := by
    cases same
    · simp only [Bool.false_eq_true, ite_false] at upper ⊢
      apply opposite_sum_bound a b c ha hb hc bmax total
      linarith only [upper]
    · simp only [ite_true,one_mul] at upper ⊢
      constructor
      · exact same_left_bound a b c hb hc total upper
      · apply same_left_bound c b a hb ha (by linarith)
        convert upper using 1 <;> ring_nf
  have acmax : a<π/2 ∧ c<π/2 := by
    cases same <;> simp only [Bool.false_eq_true,ite_false,ite_true] at outer
    · constructor <;> linarith
    · exact outer
  have ⟨sp,cp⟩ := trig_pos hp pmax
  have ⟨sq,cq⟩ := trig_pos hq qmax
  have ⟨sa,ca⟩ := trig_pos ha acmax.1
  have ⟨sb,cb⟩ := trig_pos hb bmax
  have ⟨sc,cc⟩ := trig_pos hc acmax.2
  have sac : 0<sin (a+c) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [acmax.1,acmax.2])
  have cm : 0<cos (a-c) := cos_pos_of_mem_Ioo ⟨by linarith [acmax.2],by linarith [acmax.1]⟩
  have baseline : (oneSpin p q).1-(oneSpin p q).2=cos (a+b+c) := by
    change cos p*cos q-sin p*sin q=_
    rw [←cos_add,lengths]
  apply (equal_radius_angle_order _ _ (mul_pos cp cq) _
    (mul_nonneg sp.le sq.le) _ matchRadius).2
  · rw [baseline,show a+b+c=b+(a+c) by ring,cos_add]
    cases same
    · change _ < cos b*cos (a+c)-sin b*|sin (a-c)|
      have lower : -sin (a+c)<sin (a-c) := by
        rw [sin_add,sin_sub]
        nlinarith [mul_pos sa cc]
      have upper : sin (a-c)<sin (a+c) := by
        rw [sin_add,sin_sub]
        nlinarith [mul_pos ca sc]
      nlinarith [mul_pos sb (sub_pos.mpr (abs_lt.mpr ⟨lower,upper⟩))]
    · change _ < cos b*cos (a-c)-sin b*|sin (a+c)|
      rw [abs_of_pos sac,cos_sub,cos_add]
      nlinarith [mul_pos (mul_pos cb sa) sc]
  · cases same
    · have cac : 0<cos (a+c) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],outer⟩
      exact mul_pos cb cac
    · exact mul_pos cb cm
  · cases same <;> simp only [twoSpin,ite_false,ite_true,Bool.false_eq_true] <;> positivity

end D5.S3.Geometry.WrappedGyroscope.WaistSpinGap
