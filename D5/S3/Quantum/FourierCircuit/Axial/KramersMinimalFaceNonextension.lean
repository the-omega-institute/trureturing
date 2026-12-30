/- GID: D5/S3/Quantum/FourierCircuit/Axial/KramersMinimalFaceNonextension
   generality: G
   mirror-B: D5/B/S3/Quantum/FourierCircuit/Axial/KramersMinimalFaceNonextension
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: The actual endpoint Bloch projection constrains asymmetric minimal-face extension. -/
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

noncomputable section
set_option autoImplicit false
open Matrix
open scoped Matrix BigOperators
namespace D5.S3.Quantum.FourierCircuit.Axial.KramersMinimalFaceNonextension
abbrev V := Fin 3 → ℝ

private theorem endpoint_bound (x y z : V)
    (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) (hz : z ⬝ᵥ z = 1) :
    (z ⬝ᵥ x + z ⬝ᵥ y)^2 ≤ 2+2*(x ⬝ᵥ y) := by
  have hc := Finset.sum_mul_sq_le_sq_mul_sq (R := ℝ) (Finset.univ : Finset (Fin 3)) z (x+y)
  simp only [pow_two] at hc
  change (z ⬝ᵥ (x+y))*(z ⬝ᵥ (x+y)) ≤ (z ⬝ᵥ z)*((x+y) ⬝ᵥ (x+y)) at hc
  rw [hz,one_mul,dotProduct_add,add_dotProduct,dotProduct_add,dotProduct_add,hx,hy,dotProduct_comm y x] at hc
  nlinarith only [hc]

/-- Actual endpoint unit Bloch columns: the squared change of the third
projection on the sum of the first two axes is at most twice the midpoint
deficit of the first edge. This does not require invertibility. -/
theorem endpoint_projection_gap (xl yl zl xh yh zh : V) (p : ℝ)
    (hxl : xl ⬝ᵥ xl=1) (hyl : yl ⬝ᵥ yl=1) (hzl : zl ⬝ᵥ zl=1)
    (hxh : xh ⬝ᵥ xh=1) (hyh : yh ⬝ᵥ yh=1) (hzh : zh ⬝ᵥ zh=1)
    (hm : xl ⬝ᵥ yl + xh ⬝ᵥ yh = -2*p) :
    ((zh ⬝ᵥ xh + zh ⬝ᵥ yh - (zl ⬝ᵥ xl + zl ⬝ᵥ yl))/2)^2 ≤ 2*(1-p) := by
  have hl := endpoint_bound xl yl zl hxl hyl hzl
  have hh := endpoint_bound xh yh zh hxh hyh hzh
  nlinarith only [hl,hh,hm,sq_nonneg (zh ⬝ᵥ xh + zh ⬝ᵥ yh + (zl ⬝ᵥ xl + zl ⬝ᵥ yl))]

/-- The asymmetric chamber cannot have physical unit endpoint columns obeying
the midpoint and signed chord gaps. The two positive magnitudes are the
chord variance roots, with their strict enclosure supplied by the scalar
chart. -/
theorem asymmetric_projection_obstruction
    (xl yl zl xh yh zh : V) (p a b e f : ℝ)
    (hxl : xl ⬝ᵥ xl=1) (hyl : yl ⬝ᵥ yl=1) (hzl : zl ⬝ᵥ zl=1)
    (hxh : xh ⬝ᵥ xh=1) (hyh : yh ⬝ᵥ yh=1) (hzh : zh ⬝ᵥ zh=1)
    (hm : xl ⬝ᵥ yl + xh ⬝ᵥ yh = -2*p)
    (ha : zh ⬝ᵥ xh - zl ⬝ᵥ xl = 2*e*a)
    (hb : zh ⬝ᵥ yh - zl ⬝ᵥ yl = 2*f*b)
    (he : e^2=1) (hf : f^2=1)
    (hp : 97/100≤p) (ha' : 581/1000<a) (hb0 : 0<b) (hb' : b<67/200) : False := by
  have h := endpoint_projection_gap xl yl zl xh yh zh p hxl hyl hzl hxh hyh hzh hm
  have hx : (zh ⬝ᵥ xh + zh ⬝ᵥ yh - (zl ⬝ᵥ xl+zl ⬝ᵥ yl))/2=e*a+f*b := by
    linarith only [ha,hb]
  rw [hx] at h
  have hab : 123/500 < a-b := by linarith
  have hab' : (123/500:ℝ)^2 < (a-b)^2 := by
    nlinarith only [hab,mul_pos (sub_pos.mpr hab) (show 0<a-b+123/500 by linarith)]
  have hs : e=1 ∨ e= -1 := by
    have hh : (e-1)*(e+1)=0 := by nlinarith only [he]
    rcases mul_eq_zero.mp hh with h|h
    · left; linarith
    · right; linarith
  have ht : f=1 ∨ f= -1 := by
    have hh : (f-1)*(f+1)=0 := by nlinarith only [hf]
    rcases mul_eq_zero.mp hh with h|h
    · left; linarith
    · right; linarith
  have hab0 : 0<a*b := mul_pos (by linarith) hb0
  rcases hs with he'|he' <;> rcases ht with hf'|hf' <;>
    rw [he',hf'] at h <;> nlinarith only [h,hp,hab',hab0]

#print axioms endpoint_projection_gap
#print axioms asymmetric_projection_obstruction

private theorem asymmetric_root_bounds (r t s g a b : ℝ)
    (hr : 0<r) (ht : 3≤t) (hs : 0<s) (hr' : r≤1/3)
    (hg : 0<g) (hg2 : g^2=3)
    (hrt : 941/1000≤r*t)
    (hdet : r*t + r*s + t*s + 2*r*t*s ≤ 1)
    (ha : 0<a) (_hb : 0<b)
    (hqa : a^4+2*(3+2*g*(r+s)+3*r*s)*a^2=3*(1-r*s)^2)
    (hqb : b^4+2*(3+2*g*(t+s)+3*t*s)*b^2=3*(1-t*s)^2) :
    581/1000<a ∧ b<67/200 := by
  have hglo : 173/100<g := by nlinarith only [hg,hg2]
  have hghi : g<7/4 := by nlinarith only [hg,hg2]
  have hts : 3*s≤t*s := mul_le_mul_of_nonneg_right ht hs.le
  have hps : (941/1000)*s≤r*t*s := mul_le_mul_of_nonneg_right hrt hs.le
  have hrs0 : 0<r*s := mul_pos hr hs
  have hs' : s<1/80 := by linarith only [hdet,hrt,hts,hps,hrs0]
  have hrs' : r*s<1/240 := by
    calc
      r*s ≤ (1/3)*s := mul_le_mul_of_nonneg_right hr' hs.le
      _ < 1/240 := by linarith
  have hA : 3+2*g*(r+s)+3*r*s<169/40 := by
    have hh := mul_lt_mul_of_pos_right hghi (show 0<r+s by linarith)
    nlinarith only [hh,hr',hs',hrs']
  have hAl : 0<3+2*g*(r+s)+3*r*s := by
    nlinarith only [mul_pos hg (show 0<r+s by linarith),hrs0]
  have hB : 669/50<3+2*g*(t+s)+3*t*s := by
    have hh := mul_lt_mul_of_pos_right hglo (show 0<t+s by linarith)
    nlinarith only [hh,ht,hs,mul_pos (show 0<t by linarith) hs]
  have hts0 : 0<t*s := mul_pos (by linarith) hs
  have hts1 : t*s≤1 := by
    linarith only [hdet,hrt,hrs0,mul_pos (show 0<r*t by linarith) hs]
  constructor
  · by_contra! h
    have ha2 : a^2≤(581/1000:ℝ)^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr h) (show 0≤a+581/1000 by linarith)]
    have ha4 : a^4≤(581/1000:ℝ)^4 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr ha2) (show 0≤a^2+(581/1000:ℝ)^2 by positivity)]
    have hh := mul_le_mul hA.le ha2 (sq_nonneg a) (show 0≤(169/40:ℝ) by norm_num)
    have hp := mul_lt_mul_of_pos_right hrs' (show 0<2-r*s-1/240 by linarith)
    nlinarith only [ha4,hh,hqa,hp]
  · by_contra! h
    have hb2 : (67/200:ℝ)^2≤b^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr h) (show 0≤b+67/200 by linarith)]
    have hh := mul_le_mul hB.le hb2 (by norm_num : 0≤(67/200:ℝ)^2)
      (show 0≤3+2*g*(t+s)+3*t*s by linarith)
    have hc := mul_nonneg hts0.le (show 0≤2-t*s by linarith)
    nlinarith only [hh,hc,hqb,sq_nonneg (b^2)]

/-- A full asymmetric minimal-anchor scalar chamber cannot lift to the
physical endpoint columns, with the middle Gram determinant condition and
both actual positive variance-root relations supplied. -/
theorem asymmetric_minimal_face_no_extension
    (xl yl zl xh yh zh : V) (p a b e f r t s g : ℝ)
    (hxl : xl ⬝ᵥ xl=1) (hyl : yl ⬝ᵥ yl=1) (hzl : zl ⬝ᵥ zl=1)
    (hxh : xh ⬝ᵥ xh=1) (hyh : yh ⬝ᵥ yh=1) (hzh : zh ⬝ᵥ zh=1)
    (hm : xl ⬝ᵥ yl + xh ⬝ᵥ yh = -2*p)
    (ha : zh ⬝ᵥ xh - zl ⬝ᵥ xl = 2*e*a)
    (hb : zh ⬝ᵥ yh - zl ⬝ᵥ yl = 2*f*b)
    (he : e^2=1) (hf : f^2=1)
    (hp : 0<p) (hp2 : p^2=r*t)
    (hr : 0<r) (ht : 3≤t) (hs : 0<s) (hr' : r≤1/3)
    (hg : 0<g) (hg2 : g^2=3)
    (hrt : 941/1000≤r*t)
    (hdet : r*t + r*s + t*s + 2*r*t*s ≤ 1)
    (ha0 : 0<a) (hb0 : 0<b)
    (hqa : a^4+2*(3+2*g*(r+s)+3*r*s)*a^2=3*(1-r*s)^2)
    (hqb : b^4+2*(3+2*g*(t+s)+3*t*s)*b^2=3*(1-t*s)^2) : False := by
  have hrt1 : r*t≤1 := by
    linarith only [hdet,mul_pos hr hs,mul_pos (show 0<t by linarith) hs,
      mul_pos (show 0<r*t by linarith) hs]
  have hp1 : p≤1 := by nlinarith only [hp2,hrt1,hp]
  have hp' : 97/100≤p := by nlinarith only [hp2,hrt,hp]
  have ⟨ha',hb'⟩ := asymmetric_root_bounds r t s g a b hr ht hs hr' hg hg2 hrt hdet ha0 hb0 hqa hqb
  exact asymmetric_projection_obstruction xl yl zl xh yh zh p a b e f hxl hyl hzl hxh hyh hzh hm ha hb he hf hp' ha' hb0 hb'

#print axioms asymmetric_minimal_face_no_extension


private theorem combination_energy (x y z : V) (a b c : ℝ)
    (hx : x ⬝ᵥ x=1) (hy : y ⬝ᵥ y=1) (hz : z ⬝ᵥ z=1) :
    0≤a^2+b^2+c^2+2*a*b*(x ⬝ᵥ y)+2*a*c*(x ⬝ᵥ z)+2*b*c*(y ⬝ᵥ z) := by
  let v := a • x+b • y+c • z
  have h : 0≤v ⬝ᵥ v := Finset.sum_nonneg (fun i _ => mul_self_nonneg (v i))
  dsimp only [v] at h
  simp only [add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,hx,hy,hz] at h
  rw [dotProduct_comm y x,dotProduct_comm z x,dotProduct_comm z y] at h
  simp only [smul_eq_mul] at h
  nlinarith only [h]

/-- The rank-one midpoint chamber constraint follows from the actual endpoint
columns, without using a separate positive-semidefinite matrix premise. -/
theorem midpoint_shape_bound
    (xl yl zl xh yh zh : V) (u v w : ℝ)
    (hu : 0<u) (hv : 0<v) (hw : 0<w)
    (hxl : xl ⬝ᵥ xl=1) (hyl : yl ⬝ᵥ yl=1) (hzl : zl ⬝ᵥ zl=1)
    (hxh : xh ⬝ᵥ xh=1) (hyh : yh ⬝ᵥ yh=1) (hzh : zh ⬝ᵥ zh=1)
    (hm : xl ⬝ᵥ yl + xh ⬝ᵥ yh = -2*u*v)
    (hm2 : xl ⬝ᵥ zl + xh ⬝ᵥ zh = -2*u*w)
    (hm3 : yl ⬝ᵥ zl + yh ⬝ᵥ zh = -2*v*w) :
    u^2*v^2 + u^2*w^2 + v^2*w^2 + 2*u^2*v^2*w^2 ≤ 1 := by
  let a := u*(1+v^2)*(1+w^2)
  let b := v*(1+u^2)*(1+w^2)
  let c := w*(1+u^2)*(1+v^2)
  let n := u*a+v*b+w*c
  have hn : 0<n := by dsimp [n,a,b,c]; positivity
  have hL := combination_energy xl yl zl a b c hxl hyl hzl
  have hH := combination_energy xh yh zh a b c hxh hyh hzh
  have q : 0≤a^2+b^2+c^2-2*a*b*u*v-2*a*c*u*w-2*b*c*v*w := by
    have h1 := congrArg (fun x : ℝ => a*b*x) hm
    have h2 := congrArg (fun x : ℝ => a*c*x) hm2
    have h3 := congrArg (fun x : ℝ => b*c*x) hm3
    nlinarith only [h1,h2,h3,hL,hH]
  have hfactor : a^2+b^2+c^2-2*a*b*u*v-2*a*c*u*w-2*b*c*v*w =
      n*(1-u^2*v^2-u^2*w^2-v^2*w^2-2*u^2*v^2*w^2) := by
    dsimp [n,a,b,c]
    ring
  rw [hfactor] at q
  have hh := nonneg_of_mul_nonneg_right q hn
  linarith only [hh]

/-- Actual endpoint Gram and variance relations alone obstruct every positive
extension in the explicit asymmetric near-saturation chamber. -/
theorem actual_asymmetric_minimal_face_no_extension
    (xl yl zl xh yh zh : V) (u v w a b e f g : ℝ)
    (hu : 0<u) (hv : 0<v) (hw : 0<w)
    (hxl : xl ⬝ᵥ xl=1) (hyl : yl ⬝ᵥ yl=1) (hzl : zl ⬝ᵥ zl=1)
    (hxh : xh ⬝ᵥ xh=1) (hyh : yh ⬝ᵥ yh=1) (hzh : zh ⬝ᵥ zh=1)
    (hm : xl ⬝ᵥ yl + xh ⬝ᵥ yh = -2*u*v)
    (hm2 : xl ⬝ᵥ zl + xh ⬝ᵥ zh = -2*u*w)
    (hm3 : yl ⬝ᵥ zl + yh ⬝ᵥ zh = -2*v*w)
    (ha : zh ⬝ᵥ xh - zl ⬝ᵥ xl = 2*e*a)
    (hb : zh ⬝ᵥ yh - zl ⬝ᵥ yl = 2*f*b)
    (he : e^2=1) (hf : f^2=1)
    (ht : 3≤v^2) (hr' : u^2≤1/3)
    (hg : 0<g) (hg2 : g^2=3)
    (hrt : 941/1000≤u^2*v^2)
    (ha0 : 0<a) (hb0 : 0<b)
    (hqa : a^4+2*(3+2*g*(u^2+w^2)+3*u^2*w^2)*a^2=3*(1-u^2*w^2)^2)
    (hqb : b^4+2*(3+2*g*(v^2+w^2)+3*v^2*w^2)*b^2=3*(1-v^2*w^2)^2) : False := by
  have hdet := midpoint_shape_bound xl yl zl xh yh zh u v w hu hv hw
    hxl hyl hzl hxh hyh hzh hm hm2 hm3
  apply asymmetric_minimal_face_no_extension xl yl zl xh yh zh (u*v) a b e f (u^2) (v^2) (w^2) g
    hxl hyl hzl hxh hyh hzh (by linarith only [hm]) ha hb he hf (mul_pos hu hv)
    (by ring) (sq_pos_of_pos hu) ht (sq_pos_of_pos hw) hr' hg hg2 hrt hdet ha0 hb0 hqa hqb

#print axioms midpoint_shape_bound
#print axioms actual_asymmetric_minimal_face_no_extension

end D5.S3.Quantum.FourierCircuit.Axial.KramersMinimalFaceNonextension
