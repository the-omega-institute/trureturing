/- GID: D5/S3/Quantum/FourierCircuit/TightTraceSlab
   generality: I
   mirror-B: D5/B/S3/Quantum/FourierCircuit/TightTraceSlab
   mirror-E: none(waiver:conditional-physical-schur-bell-slab)
   anchors: []
   utility: none
   digest: Exact centered Schur moments and the extreme/central proper cross-matrix test exclude a narrow trace slab. -/
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

set_option maxHeartbeats 200000
namespace D5.S3.Quantum.FourierCircuit.TightTraceSlab

/-- The slab's spectral inequalities bound the displacement of its central eigenvalue. -/
theorem epsilon_bound (r a e : ℝ)
    (hr : 2/3 < r) (hr2 : r^2 < 44709/100000)
    (ha : (r-1/1000)/2 ≤ a) (_he : 0 ≤ e)
    (h : e*(a-1/1000) ≤ (14/5)*r^2-5/4+(1/1000)^2/3) :
    e < 57/10000 := by
  have hA : 0 < (a-1/1000) := by linarith
  by_contra! hn
  have q := mul_le_mul_of_nonneg_right hn hA.le
  have q' : (57/10000 : ℝ)*((2/3-1/1000)/2-1/1000) <
      (57/10000 : ℝ)*(a-1/1000) := by linarith
  linarith

/-- The Schur weighted second moment controls the mass on the central coordinate. -/
theorem central_weight_bound (r x w : ℝ)
    (hr : 2/3 < r) (hr2 : r^2 < 44709/100000)
    (hx : |x| < 67/10000) (_hw : 0 ≤ w)
    (h : w*(r^2-x^2) ≤ (14/9)*r^2-(5/6)^2+(5/27)*(1/1000)^2) :
    w < 24/10000 := by
  have hr' : (2/3 : ℝ)^2 < r^2 := by
    nlinarith [mul_pos (show 0 < r-2/3 by linarith) (show 0 < r+2/3 by linarith)]
  have hx' : x^2 < (67/10000 : ℝ)^2 := by
    obtain ⟨hlo,hhi⟩ := abs_lt.mp hx
    nlinarith [mul_pos (show 0 < (67/10000 : ℝ)-x by linarith)
      (show 0 < (67/10000 : ℝ)+x by linarith)]
  have hA : 0 < r^2-x^2 := by linarith
  by_contra! hn
  have q := mul_le_mul_of_nonneg_right hn hA.le
  have q' : (24/10000 : ℝ)*((2/3)^2-(67/10000)^2) <
      (24/10000 : ℝ)*(r^2-x^2) := by linarith
  linarith

/-- Central mass and the linear Schur moment force both extreme weights positive and large. -/
theorem extreme_weight_bound (r a e β x wm w0 wp : ℝ)
    (hr : 2/3 < r) (ha : a=r-e) (hE : 0 ≤ e) (he : e < 57/10000)
    (hβ : |β| ≤ 1/1000) (hx : x=β-e)
    (hw0 : 0 ≤ w0) (h0 : w0 < 24/10000)
    (hn : wm+w0+wp=1) (hm : -a*wm+x*w0+r*wp=5/9*β) :
    4935/10000 < wm ∧ 4935/10000 < wp := by
  have hb := abs_le.mp hβ
  have hxl : -(67/10000 : ℝ) ≤ x := by linarith [hb.1]
  have hxu : x ≤ (67/10000 : ℝ) := by linarith [hb.2]
  have hxwlo : -(67/10000 : ℝ)*(24/10000) ≤ x*w0 := by
    have p := mul_le_mul_of_nonneg_right hxl hw0
    linarith
  have hxwhi : x*w0 ≤ (67/10000 : ℝ)*(24/10000) := by
    have p := mul_le_mul_of_nonneg_right hxu hw0
    linarith
  have hp : (a+r)*wp=a*(1-w0)-x*w0+5/9*β := by
    linear_combination hm+a*hn
  have hm' : (a+r)*wm=r*(1-w0)+x*w0-5/9*β := by
    linear_combination -hm+r*hn
  have hpos : 0 ≤ a+r := by linarith
  have hrw : r*(1-w0-2*(4935/10000)) ≥ (2/3 : ℝ)*(1-24/10000-2*(4935/10000)) := by
    have h1 : 0 ≤ 1-w0-2*(4935/10000 : ℝ) := by linarith
    have h2 := mul_le_mul_of_nonneg_right hr.le h1
    linarith
  have hew : e*(1-w0-4935/10000) ≤ (57/10000 : ℝ)*(1-4935/10000) := by
    have t := mul_nonneg hE hw0
    nlinarith
  constructor
  · by_contra! hb'
    have t := mul_le_mul_of_nonneg_left hb' hpos
    nlinarith [mul_nonneg hE (show 0 ≤ (4935/10000 : ℝ) by norm_num)]
  · by_contra! hb'
    have t := mul_le_mul_of_nonneg_left hb' hpos
    have p : a*(1-w0)-(a+r)*(4935/10000) =
        r*(1-w0-2*(4935/10000))-e*(1-w0-4935/10000) := by rw [ha]; ring
    linarith

/-- Robust lower trace pairing with the extreme coordinates swapped antisymmetrically and the central coordinate fixed. -/
theorem proper_pairing_bound (r a e w0 wm wp p q z v : ℝ)
    (hr : 2/3 < r) (ha : a=r-e) (he : e < 57/10000)
    (h0 : w0 < 24/10000)
    (hm : 4935/10000 < wm) (hp : 4935/10000 < wp)
    (hv : 0 ≤ v) (hv2 : v^2=wm*wp)
    (hP : 5/6+a ≤ p) (hQ : q ≤ 5/6-a)
    (hz : 833/1000 < z) :
    2 < (9/5)*v*(p-q)+z*(1-(9/5)*w0) := by
  have hv' : (4935/10000 : ℝ) < v := by
    by_contra! h
    have t : v^2 ≤ (4935/10000 : ℝ)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ v+4935/10000 by positivity)]
    have u : (4935/10000 : ℝ)^2 < wm*wp := by
      have p1 := mul_lt_mul_of_pos_right hm (show 0 < wp by linarith)
      have p2 := mul_lt_mul_of_pos_left hp (show 0 < (4935/10000 : ℝ) by norm_num)
      linarith
    linarith
  have hD : (2*(2/3-57/10000) : ℝ) < p-q := by linarith
  have hF : (9956/10000 : ℝ) < 1-(9/5)*w0 := by linarith
  have t1 := mul_lt_mul_of_pos_right hv' (show 0 < p-q by linarith)
  have t2 := mul_lt_mul_of_pos_left hD (show 0 < (4935/10000 : ℝ) by norm_num)
  have t3 := mul_lt_mul_of_pos_right hz (show 0 < 1-(9/5)*w0 by linarith)
  have t4 := mul_lt_mul_of_pos_left hF (show 0 < (833/1000 : ℝ) by norm_num)
  linarith

/-- A concrete matrix Bell test with the two extreme entries opposed cannot pass. -/
theorem actual_matrix_test_impossible (M : Matrix (Fin 3) (Fin 3) ℝ)
    (r a e w0 wm wp p q z v s : ℝ)
    (hr : 2/3 < r) (ha : a=r-e) (he : e < 57/10000)
    (h0 : w0 < 24/10000)
    (hm : 4935/10000 < wm) (hp : 4935/10000 < wp)
    (hv : 0 ≤ v) (hv2 : v^2=wm*wp)
    (hP : 5/6+a ≤ p) (hQ : q ≤ 5/6-a) (hz : 833/1000 < z)
    (hs : s^2=1)
    (h02 : M 0 2= -s*(9/5)*v*p)
    (h20 : M 2 0= -s*(9/5)*v*q)
    (h11 : M 1 1=z*(1-(9/5)*w0))
    (hBell : -s*M 0 2+s*M 2 0+M 1 1 ≤ 2) : False := by
  have h := proper_pairing_bound r a e w0 wm wp p q z v hr ha he h0 hm hp hv hv2 hP hQ hz
  rw [h02,h20,h11] at hBell
  have eq : -s*(-s*(9/5)*v*p)+s*(-s*(9/5)*v*q)= (9/5)*v*(p-q) := by
    calc
      _ = s^2*((9/5)*v*(p-q)) := by ring
      _ = _ := by rw [hs,one_mul]
  linarith

/-- Spectral lower bound from the centered variance and Schur moment. -/
theorem spectral_lower_bound (r β N : ℝ) (hr : 0 ≤ r)
    (hβ : |β| ≤ 1/1000)
    (hnlo : 5/4-(9/5)*r^2 ≤ N) (hnhi : N ≤ r^2+β^2/3) :
    2/3 < r := by
  have hb := abs_le.mp hβ
  have hbs : β^2 ≤ (1/1000 : ℝ)^2 := by
    nlinarith [mul_nonneg (show 0 ≤ (1/1000 : ℝ)-β by linarith)
      (show 0 ≤ (1/1000 : ℝ)+β by linarith)]
  by_contra! h
  have hrs : r^2 ≤ (2/3 : ℝ)^2 := by
    nlinarith [mul_nonneg (show 0 ≤ (2/3 : ℝ)-r by linarith) (show 0 ≤ (2/3 : ℝ)+r by linarith)]
  linarith

/-- Exact rational upper spectral window obtained from the radical cap. -/
theorem spectral_upper_bound (r g : ℝ) (hg : 0 ≤ g)
    (hg2 : (g+13/12-1/2000)^2=5/2-3/1000)
    (hcap : r^2 ≤ (5/6)^2-g^2) :
    r^2 < 44709/100000 := by
  have ht : (49735/100000 : ℝ) < g := by
    by_contra! h
    have prod := mul_nonneg (show 0 ≤ (49735/100000 : ℝ)-g by linarith)
      (show 0 ≤ g+49735/100000+2*(13/12-1/2000) by linarith)
    nlinarith
  have hsq : (49735/100000 : ℝ)^2 < g^2 := by
    nlinarith [mul_pos (show 0 < g-49735/100000 by linarith)
      (show 0 < g+49735/100000 by linarith)]
  linarith

/-- The physical matrix's extreme factors are bounded by their one-sided eigenvalue factors. -/
theorem actual_factor_bounds (r a x p q z : ℝ)
    (ha : 0 ≤ a) (har : a ≤ r) (hr : r < 5/6)
    (hx : |x| < 67/10000)
    (hp : 0 ≤ p) (_hq : 0 ≤ q) (hz : 0 ≤ z)
    (hp2 : p^2=(5/6+a)*(5/6+r))
    (hq2 : q^2=(5/6-a)*(5/6-r))
    (hz2 : z^2=(5/6)^2-x^2) :
    5/6+a ≤ p ∧ q ≤ 5/6-a ∧ 833/1000 < z := by
  have hnP := mul_nonneg (show 0 ≤ (5/6 : ℝ)+a by linarith) (show 0 ≤ r-a by linarith)
  have hnQ := mul_nonneg (show 0 ≤ (5/6 : ℝ)-a by linarith) (show 0 ≤ r-a by linarith)
  obtain ⟨xl,xh⟩ := abs_lt.mp hx
  have hx2 : x^2 < (67/10000 : ℝ)^2 := by
    nlinarith [mul_pos (show 0 < (67/10000 : ℝ)-x by linarith)
      (show 0 < (67/10000 : ℝ)+x by linarith)]
  constructor
  · by_contra! h
    nlinarith [mul_pos (show 0 < 5/6+a-p by linarith) (show 0 < 5/6+a+p by linarith)]
  constructor
  · by_contra! h
    nlinarith [mul_pos (show 0 < q-(5/6-a) by linarith) (show 0 < q+(5/6-a) by linarith)]
  · by_contra! h
    nlinarith [mul_nonneg (show 0 ≤ (833/1000 : ℝ)-z by linarith)
      (show 0 ≤ (833/1000 : ℝ)+z by linarith)]

/-- Synthetic native endpoint for the actual extreme/central matrix test:
the spectral window, norm and Schur moment inequalities force failure.
The frame factorization, Bell test supply and geometric spectral inequalities
are explicit premises rather than asserted here. -/
theorem slab_matrix_no_go (M : Matrix (Fin 3) (Fin 3) ℝ)
    (r a e β x N g wm w0 wp p q z v s : ℝ)
    (hr : 0 ≤ r) (hrhigh : r < 5/6)
    (hβ : |β| ≤ 1/1000)
    (ha : a=r-e) (he : 0 ≤ e) (hasort : -a ≤ x) (hx : x=β-e)
    (hg : 0 ≤ g) (hg2 : (g+13/12-1/2000)^2=5/2-3/1000)
    (hcap : r^2 ≤ (5/6)^2-g^2)
    (hnlo : 5/4-(9/5)*r^2 ≤ N)
    (hnhi : N ≤ r^2+β^2/3)
    (hnfine : N ≤ r^2-r*e+e^2-β*e+β^2/3)
    (hwm : 0 ≤ wm) (hw0 : 0 ≤ w0) (hwp : 0 ≤ wp)
    (hW : wm+w0+wp=1)
    (hmean : -a*wm+x*w0+r*wp=5/9*β)
    (hN : N=(9/5)*((5/6)^2-(a^2*wm+x^2*w0+r^2*wp)))
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hz : 0 ≤ z) (hv : 0 ≤ v)
    (hp2 : p^2=(5/6+a)*(5/6+r))
    (hq2 : q^2=(5/6-a)*(5/6-r))
    (hz2 : z^2=(5/6)^2-x^2) (hv2 : v^2=wm*wp)
    (hs : s^2=1)
    (h02 : M 0 2= -s*(9/5)*v*p)
    (h20 : M 2 0= -s*(9/5)*v*q)
    (h11 : M 1 1=z*(1-(9/5)*w0))
    (hBell : -s*M 0 2+s*M 2 0+M 1 1 ≤ 2) : False := by
  have hrlo := spectral_lower_bound r β N hr hβ hnlo hnhi
  have hr2 := spectral_upper_bound r g hg hg2 hcap
  obtain ⟨hbl,hbu⟩ := abs_le.mp hβ
  have ha' : (r-1/1000)/2 ≤ a := by linarith
  have hapos : 0 ≤ a := by linarith
  have har : a ≤ r := by linarith
  have hb2 : β^2 ≤ (1/1000 : ℝ)^2 := by
    nlinarith [mul_nonneg (show 0 ≤ (1/1000 : ℝ)-β by linarith)
      (show 0 ≤ (1/1000 : ℝ)+β by linarith)]
  have heineq : e*(a-1/1000) ≤ (14/5)*r^2-5/4+(1/1000)^2/3 := by
    have hEeq : e*a=r*e-e^2 := by rw [ha]; ring
    nlinarith only [hnlo,hnfine,hb2,hEeq,mul_nonneg he (show 0 ≤ β+1/1000 by linarith)]
  have heb := epsilon_bound r a e hrlo hr2 ha' he heineq
  have hxb : |x| < 67/10000 := by
    apply abs_lt.mpr
    constructor <;> linarith
  have harg : 0 ≤ r^2-a^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr har) (show 0 ≤ r+a by linarith)]
  have hmass : w0*(r^2-x^2) ≤ (14/9)*r^2-(5/6)^2+(5/27)*(1/1000)^2 := by
    have hId : r^2-(a^2*wm+x^2*w0+r^2*wp) =
      wm*(r^2-a^2)+w0*(r^2-x^2) := by linear_combination -r^2*hW
    nlinarith only [hId,hN,hnhi,hb2,mul_nonneg hwm harg]
  have hw0b := central_weight_bound r x w0 hrlo hr2 hxb hw0 hmass
  obtain ⟨hwmb,hwpb⟩ := extreme_weight_bound r a e β x wm w0 wp hrlo ha he heb hβ hx hw0 hw0b hW hmean
  obtain ⟨hp',hq',hz'⟩ := actual_factor_bounds r a x p q z hapos har hrhigh hxb hp hq hz hp2 hq2 hz2
  exact actual_matrix_test_impossible M r a e w0 wm wp p q z v s hrlo ha heb hw0b hwmb hwpb hv hv2 hp' hq' hz' hs h02 h20 h11 hBell

#print axioms spectral_lower_bound
#print axioms spectral_upper_bound
#print axioms actual_factor_bounds
#print axioms slab_matrix_no_go

#print axioms epsilon_bound
#print axioms central_weight_bound
#print axioms extreme_weight_bound
#print axioms proper_pairing_bound
#print axioms actual_matrix_test_impossible
end D5.S3.Quantum.FourierCircuit.TightTraceSlab
