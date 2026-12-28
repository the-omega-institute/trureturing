/- GID: D5/S3/Quantum/FourierCircuit/KramersTwoPhaseGap
   generality: I
   mirror-B: D5/B/S3/Quantum/FourierCircuit/KramersTwoPhaseGap
   mirror-E: none(waiver:actual-two-phase-handedness-gap)
   anchors: []
   utility: none
   digest: Exact sign classification and stronger handedness bound for two mean-compatible physical cubic phase comparisons. -/
import D5.S3.Quantum.FourierCircuit.KramersPhaseRankCriterion
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace D5.S3.Quantum.FourierCircuit.KramersTwoPhaseGap
theorem one_same (a b c e x1 x2 x3 y1 y2 y3 L K : ℝ)
    (hL : 0 < L) (hx : x1=x2) (hy : 2*c=y3)
    (hsx : x1+x2+x3=0) (hsy : y1+y2+y3=0)
    (hxx : 3*x3^2+(x1-x2)^2=3*L)
    (hyy : 3*y3^2+(y1-y2)^2=3*K)
    (hxy : 3*x3*y3+(x1-x2)*(y1-y2)=0)
    (hn : a^2+b^2+c^2+e^2=4)
    (ha : (a+x1)^2+b^2=6) (hf : (c+y1)^2+e^2=6) :
    26/3 ≤ L+K := by
  have hx3 : x3^2=L := by rw [hx] at hxx; nlinarith
  have hxne : x3≠0 := by intro hh; rw [hh] at hx3; nlinarith
  have hy3 : y3=0 := by
    rw [hx,sub_self,zero_mul,add_zero] at hxy
    exact (mul_eq_zero.mp hxy).resolve_left (mul_ne_zero (by norm_num) hxne)
  have hc : c=0 := by linarith
  have hy2 : y2= -y1 := by linarith
  have hysq : 4*y1^2=3*K := by rw [hy3,hy2] at hyy; nlinarith
  have he : e^2=6-3*K/4 := by rw [hc] at hf; nlinarith
  have hP : a^2+b^2=3*K/4-2 := by rw [hc] at hn; nlinarith
  have hx1 : 4*x1^2=L := by
    have h₀ : x3= -2*x1 := by linarith
    rw [h₀] at hx3
    nlinarith
  have hcross : 8*a*x1=32-3*K-L := by nlinarith
  have hsq : (32-3*K-L)^2 ≤ 4*L*(3*K-8) := by
    rw [←hcross]
    have hh : L*(3*K-8)=4*x1^2*(4*(a^2+b^2)) := by rw [←hx1]; congr 1; linarith
    rw [show 4*L*(3*K-8)=4*(L*(3*K-8)) by ring,hh]
    nlinarith only [mul_nonneg (sq_nonneg x1) (sq_nonneg b)]
  nlinarith only [hsq,sq_nonneg (4*K-20-(L+K))]

theorem both_flip (a b c e x1 x2 x3 y1 y2 y3 L K : ℝ)
    (hx : 2*a=x3) (hy : 2*c=y3)
    (hsx : x1+x2+x3=0) (hsy : y1+y2+y3=0)
    (hxx : 3*x3^2+(x1-x2)^2=3*L)
    (hyy : 3*y3^2+(y1-y2)^2=3*K)
    (hn : a^2+b^2+c^2+e^2=4)
    (ha : (a+x1)^2+b^2=6) (hf : (c+y1)^2+e^2=6) :
    32/3 ≤ L+K := by
  have hX : 4*(a+x1)^2=(x1-x2)^2 := by
    have h : x2= -2*a-x1 := by linarith
    rw [h]; ring
  have hY : 4*(c+y1)^2=(y1-y2)^2 := by
    have h : y2= -2*c-y1 := by linarith
    rw [h]; ring
  rw [←hx] at hxx
  rw [←hy] at hyy
  nlinarith [sq_nonneg a,sq_nonneg c]

theorem two_phase_bound (a b c e x1 x2 x3 y1 y2 y3 L K : ℝ)
    (hL : 0 < L) (hK : 0 < K)
    (hsx : x1+x2+x3=0) (hsy : y1+y2+y3=0)
    (hxx : 3*x3^2+(x1-x2)^2=3*L)
    (hyy : 3*y3^2+(y1-y2)^2=3*K)
    (hxy : 3*x3*y3+(x1-x2)*(y1-y2)=0)
    (hn : a^2+b^2+c^2+e^2=4)
    (ha1 : (a+x1)^2+b^2=6) (hf1 : (c+y1)^2+e^2=6)
    (ha2 : (a+x2)^2+b^2=6) (hf2 : (c+y2)^2+e^2=6) :
    26/3 ≤ L+K := by
  have hx : x1=x2 ∨ 2*a=x3 := by
    have h : (x1-x2)*(2*a+x1+x2)=0 := by nlinarith
    rcases mul_eq_zero.mp h with h|h
    · left; linarith
    · right; linarith
  have hy : y1=y2 ∨ 2*c=y3 := by
    have h : (y1-y2)*(2*c+y1+y2)=0 := by nlinarith
    rcases mul_eq_zero.mp h with h|h
    · left; linarith
    · right; linarith
  rcases hx with hx|hx <;> rcases hy with hy|hy
  · rw [hx,hy,sub_self,sub_self,zero_mul,add_zero] at hxy
    rw [hx,sub_self] at hxx
    rw [hy,sub_self] at hyy
    have hxne : x3≠0 := by intro h; rw [h] at hxx; nlinarith
    have hyne : y3≠0 := by intro h; rw [h] at hyy; nlinarith
    exact False.elim ((mul_ne_zero (mul_ne_zero (by norm_num) hxne) hyne) hxy)
  · exact one_same _ _ _ _ _ _ _ _ _ _ _ _ hL hx hy hsx hsy hxx hyy hxy hn ha1 hf1
  · have hxy' : 3*y3*x3+(y1-y2)*(x1-x2)=0 := by nlinarith only [hxy]
    have h := one_same c e a b y1 y2 y3 x1 x2 x3 K L hK hy hx hsy hsx hyy hxx hxy' (by linarith) hf1 ha1
    linarith
  · have h := both_flip _ _ _ _ _ _ _ _ _ _ _ _ hx hy hsx hsy hxx hyy hn ha1 hf1
    linarith
theorem ellipse_frame (u v r s p q j k : ℝ)
    (hu : u^2+v^2=1) (hr : r^2+s^2=3) (ho : u*r+v*s=0) :
    3*(p*u+q*v)^2+(p*r+q*s)^2=3*(p^2+q^2) ∧
    3*(j*u+k*v)^2+(j*r+k*s)^2=3*(j^2+k^2) ∧
    3*(p*u+q*v)*(j*u+k*v)+(p*r+q*s)*(j*r+k*s)=3*(p*j+q*k) := by
  let t := u*s-v*r
  have ht : t^2=3 := by
    dsimp [t]
    calc
      _=(u^2+v^2)*(r^2+s^2)-(u*r+v*s)^2 := by ring
      _=3 := by rw [hu,hr,ho]; norm_num
  have hR : r= -t*v := by
    dsimp [t]
    linear_combination u*ho-r*hu
  have hS : s=t*u := by
    dsimp [t]
    linear_combination v*ho-s*hu
  rw [hR,hS]
  refine ⟨?_,?_,?_⟩
  · calc
      _=3*(p*u+q*v)^2+t^2*(q*u-p*v)^2 := by ring
      _=3*(p^2+q^2)*(u^2+v^2) := by rw [ht]; ring
      _=_ := by rw [hu]; ring
  · calc
      _=3*(j*u+k*v)^2+t^2*(k*u-j*v)^2 := by ring
      _=3*(j^2+k^2)*(u^2+v^2) := by rw [ht]; ring
      _=_ := by rw [hu]; ring
  · calc
      _=3*(p*u+q*v)*(j*u+k*v)+t^2*(q*u-p*v)*(k*u-j*v) := by ring
      _=3*(p*j+q*k)*(u^2+v^2) := by rw [ht]; ring
      _=_ := by rw [hu]; ring
open scoped ComplexConjugate
open D5.S3.Quantum.FourierCircuit.KramersAffineYObstruction
open D5.S3.Quantum.FourierCircuit.KramersNearMaximalMean
open D5.S3.Quantum.FourierCircuit.KramersRelativeMeanEllipse
open D5.S3.Quantum.FourierCircuit.KramersFullRelativeModes
open D5.S3.Quantum.FourierCircuit.KramersPhaseRankCriterion
open LaurentOne

theorem mean_alpha_eval_any (U V : Incident) (h : ℂ) (hh : Complex.normSq h=1) :
    (gateMeanAlpha U V).eval h =
    ((rawM U V).re+2*(ellipseX (covMode U) (covMode V)*h).re)^2+
      (mean (relB U V))^2-6 := by
  rw [gateMeanAlpha,RealGate.eval_shift,LaurentOne.normGate_eval _ _ hh]
  simp [polyMeanA,LaurentOne.eval,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,
    Complex.add_re,Complex.add_im,Complex.conj_re,Complex.conj_im]
  ring

theorem mean_beta_eval_any (U V : Incident) (h : ℂ) (hh : Complex.normSq h=1) :
    (gateMeanBeta U V).eval h =
    ((rawM U V).im+2*(ellipseY (covMode U) (covMode V)*h).re)^2+
      (mean (relD U V))^2-6 := by
  rw [gateMeanBeta,RealGate.eval_shift,LaurentOne.normGate_eval _ _ hh]
  simp [polyMeanF,LaurentOne.eval,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,
    Complex.add_re,Complex.add_im,Complex.conj_re,Complex.conj_im]
  ring

theorem actual_two_mean_phase_gap (U V : Incident) (h1 h2 : ℂ)
    (h1u : Complex.normSq h1=1) (h2u : Complex.normSq h2=1)
    (h1c : h1^3=relativeKappa U V) (h2c : h2^3=relativeKappa U V)
    (hne : h1≠h2)
    (ha1 : (gateMeanAlpha U V).eval h1=0)
    (hf1 : (gateMeanBeta U V).eval h1=0)
    (ha2 : (gateMeanAlpha U V).eval h2=0)
    (hf2 : (gateMeanBeta U V).eval h2=0) :
    -11/24 ≤ (covMode U).im*(covMode V).im := by
  let h3 := -(h1+h2)
  have hc := third_unit_cubic_root h1 h2 (relativeKappa U V) h1u h1c h2c hne
  change h3^3=relativeKappa U V ∧ Complex.normSq h3=1 ∧ h1+h2+h3=0 at hc
  obtain ⟨_,h3u,hzero⟩ := hc
  let X := ellipseX (covMode U) (covMode V)
  let Y := ellipseY (covMode U) (covMode V)
  let a := (rawM U V).re
  let b := mean (relB U V)
  let c := (rawM U V).im
  let e := mean (relD U V)
  let L := axisL (covMode U) (covMode V)
  let K := axisK (covMode U) (covMode V)
  let x := fun h : ℂ => 2*(X*h).re
  let y := fun h : ℂ => 2*(Y*h).re
  rw [mean_alpha_eval_any U V h1 h1u] at ha1
  rw [mean_alpha_eval_any U V h2 h2u] at ha2
  rw [mean_beta_eval_any U V h1 h1u] at hf1
  rw [mean_beta_eval_any U V h2 h2u] at hf2
  change (a+x h1)^2+b^2-6=0 at ha1
  change (a+x h2)^2+b^2-6=0 at ha2
  change (c+y h1)^2+e^2-6=0 at hf1
  change (c+y h2)^2+e^2-6=0 at hf2
  have hn0 := actual_intercept_mean_norm U V
  change a^2+b^2+e^2+c^2=4 at hn0
  have hn : a^2+b^2+c^2+e^2=4 := by linarith
  have hL : 0<L := by
    by_contra! hh
    have hX : X=0 := by
      apply Complex.normSq_eq_zero.mp
      change 4*Complex.normSq X≤0 at hh
      nlinarith [Complex.normSq_nonneg X]
    have hx : x h1=0 := by simp [x,hX]
    rw [hx] at ha1
    nlinarith [sq_nonneg c,sq_nonneg e]
  have hK : 0<K := by
    by_contra! hh
    have hY : Y=0 := by
      apply Complex.normSq_eq_zero.mp
      change 4*Complex.normSq Y≤0 at hh
      nlinarith [Complex.normSq_nonneg Y]
    have hy : y h1=0 := by simp [y,hY]
    rw [hy] at hf1
    nlinarith [sq_nonneg a,sq_nonneg b]
  have hu1 : h1.re^2+h1.im^2=1 := by simpa [Complex.normSq_apply,pow_two] using h1u
  have hu2 : h2.re^2+h2.im^2=1 := by simpa [Complex.normSq_apply,pow_two] using h2u
  have hu3 : h3.re^2+h3.im^2=1 := by simpa [Complex.normSq_apply,pow_two] using h3u
  have hzr := congrArg Complex.re hzero
  have hzi := congrArg Complex.im hzero
  simp [Complex.add_re,Complex.add_im] at hzr hzi
  have hr3 : h3.re= -(h1.re+h2.re) := by linarith
  have hi3 : h3.im= -(h1.im+h2.im) := by linarith
  have hdiff : (h1.re-h2.re)^2+(h1.im-h2.im)^2=3 := by
    rw [hr3,hi3] at hu3
    nlinarith only [hu1,hu2,hu3]
  have hdot : h3.re*(h1.re-h2.re)+h3.im*(h1.im-h2.im)=0 := by
    rw [hr3,hi3]
    nlinarith only [hu1,hu2]
  have ⟨hxx0,hyy0,hxy0⟩ := ellipse_frame h3.re h3.im (h1.re-h2.re) (h1.im-h2.im)
    (2*X.re) (-2*X.im) (2*Y.re) (-2*Y.im) hu3 hdiff hdot
  have hXX : L=(2*X.re)^2+(-2*X.im)^2 := by
    change 4*Complex.normSq X=_
    simp [Complex.normSq_apply,pow_two]; ring
  have hYY : K=(2*Y.re)^2+(-2*Y.im)^2 := by
    change 4*Complex.normSq Y=_
    simp [Complex.normSq_apply,pow_two]; ring
  have hXY : (2*X.re)*(2*Y.re)+(-2*X.im)*(-2*Y.im)=0 := by
    have hh := ellipse_orthogonal (covMode U) (covMode V) (covMode_unit U) (covMode_unit V)
    change (X*conj Y).re=0 at hh
    simp [Complex.mul_re,Complex.conj_re,Complex.conj_im] at hh
    nlinarith only [hh]
  have hxsum : x h1+x h2+x h3=0 := by
    dsimp [x]
    simp [Complex.mul_re]
    rw [hr3,hi3]
    ring
  have hysum : y h1+y h2+y h3=0 := by
    dsimp [y]
    simp [Complex.mul_re]
    rw [hr3,hi3]
    ring
  have hxx : 3*(x h3)^2+(x h1-x h2)^2=3*L := by
    dsimp [x]; simp [Complex.mul_re]
    rw [hXX]
    nlinarith only [hxx0]
  have hyy : 3*(y h3)^2+(y h1-y h2)^2=3*K := by
    dsimp [y]; simp [Complex.mul_re]
    rw [hYY]
    nlinarith only [hyy0]
  have hxy : 3*x h3*y h3+(x h1-x h2)*(y h1-y h2)=0 := by
    rw [hXY] at hxy0
    dsimp [x,y]; simp [Complex.mul_re]
    nlinarith only [hxy0]
  have hbound := two_phase_bound a b c e (x h1) (x h2) (x h3) (y h1) (y h2) (y h3)
    L K hL hK hxsum hysum hxx hyy hxy hn (by linarith) (by linarith) (by linarith) (by linarith)
  have hLL := axisL_formula _ _ (covMode_unit U) (covMode_unit V)
  have hKK := axisK_formula _ _ (covMode_unit U) (covMode_unit V)
  change L=_ at hLL
  change K=_ at hKK
  linarith

end D5.S3.Quantum.FourierCircuit.KramersTwoPhaseGap
