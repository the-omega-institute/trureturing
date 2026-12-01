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
reverse throughout the closed positive-scalar quadrant with nonnegative vertical component. -/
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

/-- For positive half-legs in the local spin quadrants, the explicit spin readings
of either two-turn sign class have a smaller unsigned angle than the endpoint-matched
one-turn reading. All five arguments are half the corresponding angular leg lengths. -/
theorem waist_spin_strict (a b c p q : ℝ) (same : Bool)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hp : 0<p) (hq : 0<q)
    (lengths : p+q=a+b+c) (angles : p<π/2 ∧ q<π/2 ∧ b<π/2 ∧
      (if same then a<π/2 ∧ c<π/2 else a+c<π/2))
    (sameEndpoint : cos (2*p)*cos (2*q) = cos (2*a)*cos (2*b)*cos (2*c) +
       (if same then 1 else -1)*sin (2*a)*sin (2*c)) :
    spinAngle (twoSpin a b c same) < spinAngle (oneSpin p q) := by
  have matchRadius : (oneSpin p q).1^2+(oneSpin p q).2^2 =
      (twoSpin a b c same).1^2+(twoSpin a b c same).2^2 := by
    linarith [one_radius p q,two_radius a b c same]
  obtain ⟨pmax,qmax,bmax,outer⟩ := angles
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
