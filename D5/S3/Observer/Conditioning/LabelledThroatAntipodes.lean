/- GID: D5/S3/Observer/Conditioning/LabelledThroatAntipodes
   generality: G
   mirror-B: D5/B/S3/Observer/Conditioning/LabelledThroatAntipodes
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The least labelled throat secant at each fixed midpoint is attained at its antipodal endpoints. -/
import Mathlib.Tactic

noncomputable section
namespace D5.S3.Observer.Conditioning.LabelledThroatAntipodes

/-- One signed label of the calibrated throat reading after the common offset is removed. -/
def port (a b : ℝ) : ℝ := 15*|b|/(34+16*a)

/-- Difference of one fixed output label at the two endpoints of a chord. -/
def gap (c y x s : ℝ) : ℝ :=
  |port (c*x-y*s) (y*x+c*s) - port (c*x+y*s) (y*x-c*s)|

/-- Maximum difference across like labels, divided by the endpoint chord length.
Negating both midpoint components selects the second label at the same endpoints. -/
def secant (c y x s : ℝ) : ℝ := max (gap c y x s) (gap (-c) (-y) x s)/(2*s)

private theorem reflect_y (c y x s : ℝ) : gap c (-y) x s = gap c y x s := by
  simp only [gap,port, neg_mul]
  rw [show -(y*x)+c*s = -(y*x-c*s) by ring,
      show -(y*x)-c*s = -(y*x+c*s) by ring, abs_neg, abs_neg]
  rw [sub_neg_eq_add, ← sub_eq_add_neg]
  exact abs_sub_comm _ _

private theorem reflect (c y x s : ℝ) : secant |c| |y| x s = secant c y x s := by
  simp only [secant, reflect_y]
  rcases abs_choice c with hc | hc <;> rcases abs_choice y with hy | hy <;>
    rw [hc,hy] <;> simp only [neg_neg,reflect_y,max_comm]

private theorem on_circle {c y x s : ℝ} (hm : c^2+y^2=1) (hh : x^2+s^2=1) :
    (c*x-y*s)^2+(y*x+c*s)^2=1 ∧ (c*x+y*s)^2+(y*x-c*s)^2=1 := by
  constructor <;> linear_combination (x^2+s^2)*hm + hh

private theorem edges {a b : ℝ} (h : a^2+b^2=1) : -1≤a ∧ a≤1 := by
  constructor <;> nlinarith only [h,sq_nonneg b,sq_nonneg (a+1),sq_nonneg (a-1)]

private theorem oriented {c y x s : ℝ} (hm : c^2+y^2=1) (hh : x^2+s^2=1)
    (hc : 0≤c) (hy : 0≤y) (hx : 0≤x) (hs : 0<s) :
    240*y*c/(900+256*c^2) ≤ gap c y x s/(2*s) := by
  let A := 34+16*(c*x-y*s)
  let B := 34+16*(c*x+y*s)
  let D₀ := 900+256*c^2
  obtain ⟨ep,em⟩ := on_circle hm hh
  obtain ⟨ep₁,ep₂⟩ := edges ep
  obtain ⟨em₁,em₂⟩ := edges em
  have a : 0<A := by dsimp [A]; linarith
  have b : 0<B := by dsimp [B]; linarith
  have d : 0<D₀ := by dsimp [D₀]; positivity
  have c₁ := (edges hm).2
  have x₁ := (edges hh).2
  have y₁ : y≤1 := (edges (by linarith : y^2+c^2=1)).2
  have s₁ : s≤1 := (edges (by linarith : s^2+x^2=1)).2
  have den : A*B=D₀+1088*c*x+256*x^2 := by
    dsimp [A,B,D₀]
    linear_combination 256*(x^2-1)*hm - 256*y^2*hh
  have rates : (y*x)^2-(c*s)^2=x^2-c^2 := by
    linear_combination x^2*hm-c^2*hh
  have plus : 0≤y*x+c*s := by positivity
  have det (v : ℝ) : 15*|y*x+c*s|/A-15*v/B =
      (15*|y*x+c*s| *B-15*v*A)/(A*B) := by field_simp
  change 240*y*c/D₀ ≤ |15*|y*x+c*s|/A-15*|y*x-c*s|/B|/(2*s)
  rw [det,abs_div,abs_of_pos (mul_pos a b),div_div]
  by_cases hcx : c≤x
  · have xy : c*s≤y*x := by
      have hsq : c^2≤x^2 := sq_le_sq₀ hc hx |>.mpr hcx
      nlinarith only [rates,hsq,mul_nonneg hc hs.le,mul_nonneg hy hx,
        sq_nonneg (c*s-y*x)]
    rw [abs_of_nonneg plus,abs_of_nonneg (sub_nonneg.mpr xy)]
    have numerator : 15*(y*x+c*s)*B-15*(y*x-c*s)*A=30*s*(34*c+16*x) := by
      dsimp [A,B]; linear_combination 480*s*x*hm
    rw [numerator,abs_of_nonneg (by positivity : 0≤30*s*(34*c+16*x))]
    have ab : A*B≤2500 := by
      have ha : A≤50 := by dsimp [A]; linarith
      have hb : B≤50 := by dsimp [B]; linarith
      linarith [mul_le_mul ha hb b.le (by norm_num : (0:ℝ)≤50)]
    have floor : 240*y*c/D₀ ≤ (4/15)*c := by
      apply (div_le_iff₀ d).mpr
      have hj := mul_le_mul_of_nonneg_right y₁ hc
      dsimp [D₀]; nlinarith only [hj,mul_nonneg hc (sq_nonneg c)]
    apply floor.trans
    apply (le_div_iff₀ (by positivity : 0<A*B*(2*s))).mpr
    have lower := mul_le_mul_of_nonneg_left ab (mul_nonneg hc hs.le)
    nlinarith only [lower,mul_le_mul_of_nonneg_right hcx hs.le,mul_nonneg hc hs.le]
  · have xy : y*x≤c*s := by
      have hsq : x^2≤c^2 := sq_le_sq₀ hx hc |>.mpr (le_of_not_ge hcx)
      nlinarith only [rates,hsq,mul_nonneg hc hs.le,mul_nonneg hy hx,
        sq_nonneg (c*s-y*x)]
    rw [abs_of_nonneg plus,abs_of_nonpos (sub_nonpos.mpr xy)]
    have numerator : 15*(y*x+c*s)*B-15*(-(y*x-c*s))*A=30*y*(34*x+16*c) := by
      dsimp [A,B]; linear_combination 480*c*y*hh
    rw [numerator,abs_of_nonneg (by positivity : 0≤30*y*(34*x+16*c))]
    have coeff : 0≤30600-8704*c^2-4096*c*x := by
      nlinarith only [sq_le_sq₀ hc (by norm_num : (0:ℝ)≤1) |>.mpr c₁,
        mul_le_mul c₁ x₁ hx (by norm_num : (0:ℝ)≤1)]
    have factor : 16*c*(A*B) ≤ (34*x+16*c)*D₀ := by
      rw [den]; dsimp [D₀]; nlinarith only [mul_nonneg hx coeff]
    have shrink : 16*c*(A*B)*s ≤ 16*c*(A*B) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left s₁ (by positivity : 0≤16*c*(A*B))
    apply (div_le_div_iff₀ d (by positivity : 0<A*B*(2*s))).mpr
    nlinarith only [mul_le_mul_of_nonneg_left (shrink.trans factor) hy]

private theorem antipode {c y : ℝ} (hm : c^2+y^2=1) :
    secant c y 0 1 = 240 * |y| *|c|/(900+256*c^2) := by
  have y₁ := edges (by linarith : y^2+c^2=1)
  have a : 0<34-16*y := by linarith
  have b : 0<34+16*y := by linarith
  have den : (34-16*y)*(34+16*y)=900+256*c^2 := by linear_combination -256*hm
  have cal (c' y' : ℝ) (ha : 0<34-16*y') (hb : 0<34+16*y') :
      gap c' y' 0 1 = 480 * |y'| *|c'|/((34-16*y')*(34+16*y')) := by
    simp only [gap, port,mul_zero,mul_one,zero_sub,zero_add,abs_neg,mul_neg,←sub_eq_add_neg]
    rw [show 15*|c'|/(34-16*y')-15*|c'|/(34+16*y')=
        480*y'*|c'|/((34-16*y')*(34+16*y')) by field_simp; ring]
    rw [abs_div,abs_of_pos (mul_pos ha hb),abs_mul,abs_mul,abs_abs,abs_of_pos (by norm_num : (0:ℝ)<480)]
  rw [secant,cal c y a b,cal (-c) (-y) (by linarith) (by linarith)]
  simp only [abs_neg,mul_neg,sub_neg_eq_add,←sub_eq_add_neg]
  rw [mul_comm (34+16*y) (34-16*y),max_self,den]; ring

/-- Antipodal divided difference registered at the supplied midpoint. -/
def atAntipodes (p : ℝ × ℝ) : ℝ := secant p.1 p.2 0 1

/-- Among positive-length short chords with the same midpoint, the endpoint
antipodes attain the smallest calibrated labelled divided difference. -/
theorem same_midpoint_minimum (p : ℝ × ℝ) (x s : ℝ) (hm : p.1^2+p.2^2=1) (hh : x^2+s^2=1)
    (hx : 0≤x) (hs : 0<s) :
    atAntipodes p ≤ secant p.1 p.2 x s ∧
      atAntipodes p = 240 * |p.2| * |p.1|/(900+256*p.1^2) := by
  obtain ⟨c,y⟩ := p
  change c^2+y^2=1 at hm
  change secant c y 0 1 ≤ secant c y x s ∧ secant c y 0 1 = _
  refine ⟨?_,antipode hm⟩
  have m : |c|^2+|y|^2=1 := by simpa only [sq_abs] using hm
  rw [antipode hm,←reflect c y x s]
  have lo := oriented m hh (abs_nonneg c) (abs_nonneg y) hx hs
  rw [sq_abs] at lo
  exact lo.trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))

end D5.S3.Observer.Conditioning.LabelledThroatAntipodes
