/- GID: D5/S3/Quantum/FourierCircuit/KramersThirdPhaseGap
   generality: I
   mirror-B: D5/B/S3/Quantum/FourierCircuit/KramersThirdPhaseGap
   mirror-E: none(waiver:actual-cubic-third-phase-gap)
   anchors: []
   utility: none
   digest: Sharp rational third-phase residual gap and simultaneous flip classification. -/
import D5.S3.Quantum.FourierCircuit.KramersTwoPhaseGap
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace D5.S3.Quantum.FourierCircuit.KramersThirdPhaseGap

theorem same_flip_third (a b c e x1 x2 x3 y1 y2 y3 L K : ℝ)
    (hL : 0 < L) (hx : x1=x2) (hy : 2*c=y3)
    (hsx : x1+x2+x3=0) (hsy : y1+y2+y3=0)
    (hxx : 3*x3^2+(x1-x2)^2=3*L)
    (hyy : 3*y3^2+(y1-y2)^2=3*K)
    (hxy : 3*x3*y3+(x1-x2)*(y1-y2)=0)
    (hn : a^2+b^2+c^2+e^2=4)
    (ha : (a+x1)^2+b^2=6) (hf : (c+y1)^2+e^2=6) :
    39/16 < |(a+x3)^2+b^2-6| ∨ 39/16 < |(c+y3)^2+e^2-6| := by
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
  have hX : x3= -2*x1 := by linarith
  have hx1 : 4*x1^2=L := by rw [hX] at hx3; nlinarith
  have hR : (a+x3)^2+b^2-6=3*L/2+9*K/4-24 := by rw [hX]; nlinarith
  by_contra! H
  have hK : K≤13/4 := by
    have hh := (abs_le.mp H.2).1
    rw [hc,hy3] at hh
    nlinarith
  have hLK : L≤141/8-3*K/2 := by
    have hh := (abs_le.mp H.1).2
    rw [hR] at hh
    linarith
  have hYoung : 6 ≤ 11/3*(a^2+b^2)+11/32*L := by
    nlinarith only [ha,hx1,sq_nonneg (8*a-3*x1),sq_nonneg b]
  linarith

theorem both_flip_critical (a b c e x1 x2 x3 y1 y2 y3 L K : ℝ)
    (hL : 0 < L) (hK : 0 < K) (hL16 : L ≤ 16) (hK16 : K ≤ 16)
    (hx : 2*a=x3) (hy : 2*c=y3)
    (hsx : x1+x2+x3=0) (hsy : y1+y2+y3=0)
    (hxx : 3*x3^2+(x1-x2)^2=3*L)
    (hyy : 3*y3^2+(y1-y2)^2=3*K)
    (hxy : 3*x3*y3+(x1-x2)*(y1-y2)=0)
    (hn : a^2+b^2+c^2+e^2=4)
    (ha : (a+x1)^2+b^2=6) (hf : (c+y1)^2+e^2=6) :
    L=16 ∧ K=16 ∧ a^2=2 ∧ c^2=2 ∧ b=0 ∧ e=0 ∧
      (a+x3)^2+b^2-6=12 ∧ (c+y3)^2+e^2-6=12 := by
  have hX : 4*(a+x1)^2=(x1-x2)^2 := by
    have h : x2= -2*a-x1 := by linarith
    rw [h]; ring
  have hY : 4*(c+y1)^2=(y1-y2)^2 := by
    have h : y2= -2*c-y1 := by linarith
    rw [h]; ring
  have hM : x3^2+y3^2=4*(a^2+c^2) := by rw [←hx,←hy]; ring
  have heq : 3*(L+K)-4*(x3^2+y3^2)=32 := by
    nlinarith only [hxx,hyy,hX,hY,ha,hf,hn,hM]
  have hpq0 : K*x3^2+L*y3^2=L*K := by
    have hh : 3*x3*y3= -((x1-x2)*(y1-y2)) := by linarith
    have hsq : (3*x3*y3)^2=((x1-x2)*(y1-y2))^2 := by rw [hh,neg_sq]
    have hmul : (x1-x2)^2*(y1-y2)^2=(3*L-3*x3^2)*(3*K-3*y3^2) := by
      rw [show (x1-x2)^2=3*L-3*x3^2 by linarith,
        show (y1-y2)^2=3*K-3*y3^2 by linarith]
    have hc : 9*x3^2*y3^2=(3*L-3*x3^2)*(3*K-3*y3^2) := by
      calc
        _=(3*x3*y3)^2 := by ring
        _=((x1-x2)*(y1-y2))^2 := hsq
        _=(x1-x2)^2*(y1-y2)^2 := by ring
        _=_ := hmul
    nlinarith only [hc]
  let p := x3^2/L
  let q := y3^2/K
  have hp : L*p=x3^2 := by dsimp [p]; field_simp [ne_of_gt hL]
  have hq : K*q=y3^2 := by dsimp [q]; field_simp [ne_of_gt hK]
  have hpq : p+q=1 := by
    dsimp [p,q]
    field_simp [ne_of_gt hL,ne_of_gt hK]
    nlinarith only [hpq0]
  have hbnd : L*(1-p)≤8 := by nlinarith only [ha,hX,hxx,hp,sq_nonneg b]
  have hend : K*(1-q)≤8 := by nlinarith only [hf,hY,hyy,hq,sq_nonneg e]
  have heq' : L*(3-4*p)+K*(3-4*q)=32 := by nlinarith only [heq,hp,hq]
  have hpl : 1/4<p := by
    by_contra! h
    have hq' : 3/4≤q := by linarith
    have hnon := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hK) (show 3-4*q≤0 by linarith)
    nlinarith only [heq',hbnd,hnon,hL]
  have hql : 1/4<q := by
    by_contra! h
    have hp' : 3/4≤p := by linarith
    have hnon := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hL) (show 3-4*p≤0 by linarith)
    nlinarith only [heq',hend,hnon,hK]
  have hlp : 0<3-4*p := by linarith
  have hkq : 0<3-4*q := by linarith
  have hsum : (16-L)*(3-4*p)+(16-K)*(3-4*q)=0 := by nlinarith only [hpq,heq']
  have hLz : 16-L=0 := by
    by_contra hne
    have hpos : 0<16-L := lt_of_le_of_ne (sub_nonneg.mpr hL16) (Ne.symm hne)
    linarith [mul_pos hpos hlp,mul_nonneg (sub_nonneg.mpr hK16) (le_of_lt hkq)]
  have hKz : 16-K=0 := by
    by_contra hne
    have hpos : 0<16-K := lt_of_le_of_ne (sub_nonneg.mpr hK16) (Ne.symm hne)
    linarith [mul_pos hpos hkq,mul_nonneg (sub_nonneg.mpr hL16) (le_of_lt hlp)]
  have hLe : L=16 := by linarith
  have hKe : K=16 := by linarith
  have hpe : p=1/2 := by rw [hLe] at hbnd; rw [hKe] at hend; linarith
  have hqe : q=1/2 := by linarith
  rw [hLe,hpe] at hp
  rw [hKe,hqe] at hq
  have hA : a^2=2 := by rw [←hx] at hp; nlinarith
  have hC : c^2=2 := by rw [←hy] at hq; nlinarith
  have hB : b=0 := by nlinarith [sq_nonneg b,sq_nonneg e]
  have hE : e=0 := by nlinarith [sq_nonneg b,sq_nonneg e]
  refine ⟨hLe,hKe,hA,hC,hB,hE,?_,?_⟩
  · rw [←hx,hB]; nlinarith only [hA]
  · rw [←hy,hE]; nlinarith only [hC]

theorem third_gap (a b c e x1 x2 x3 y1 y2 y3 L K : ℝ)
    (hL : 0 < L) (hK : 0 < K) (hL16 : L≤16) (hK16 : K≤16)
    (hsx : x1+x2+x3=0) (hsy : y1+y2+y3=0)
    (hxx : 3*x3^2+(x1-x2)^2=3*L)
    (hyy : 3*y3^2+(y1-y2)^2=3*K)
    (hxy : 3*x3*y3+(x1-x2)*(y1-y2)=0)
    (hn : a^2+b^2+c^2+e^2=4)
    (ha1 : (a+x1)^2+b^2=6) (hf1 : (c+y1)^2+e^2=6)
    (ha2 : (a+x2)^2+b^2=6) (hf2 : (c+y2)^2+e^2=6) :
    39/16 < |(a+x3)^2+b^2-6| ∨ 39/16 < |(c+y3)^2+e^2-6| := by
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
  · exact same_flip_third _ _ _ _ _ _ _ _ _ _ _ _ hL hx hy hsx hsy hxx hyy hxy hn ha1 hf1
  · have hxy' : 3*y3*x3+(y1-y2)*(x1-x2)=0 := by nlinarith only [hxy]
    have h := same_flip_third c e a b y1 y2 y3 x1 x2 x3 K L hK hy hx hsy hsx hyy hxx hxy' (by linarith) hf1 ha1
    exact h.symm
  · have h := both_flip_critical _ _ _ _ _ _ _ _ _ _ _ _ hL hK hL16 hK16 hx hy hsx hsy hxx hyy hxy hn ha1 hf1
    left
    rw [h.2.2.2.2.2.2.1,abs_of_nonneg (by norm_num : (0:ℝ)≤12)]
    norm_num


open scoped ComplexConjugate
open D5.S3.Quantum.FourierCircuit.KramersAffineYObstruction
open D5.S3.Quantum.FourierCircuit.KramersNearMaximalMean
open D5.S3.Quantum.FourierCircuit.KramersRelativeMeanEllipse
open D5.S3.Quantum.FourierCircuit.KramersFullRelativeModes
open D5.S3.Quantum.FourierCircuit.KramersPhaseRankCriterion
open LaurentOne

open D5.S3.Quantum.FourierCircuit.KramersTwoPhaseGap

theorem actual_third_phase_gap (U V : Incident) (h1 h2 k : ℂ)
    (h1u : Complex.normSq h1=1) (h2u : Complex.normSq h2=1)
    (h1c : h1^3=k) (h2c : h2^3=k)
    (hne : h1≠h2)
    (ha1 : (gateMeanAlpha U V).eval h1=0)
    (hf1 : (gateMeanBeta U V).eval h1=0)
    (ha2 : (gateMeanAlpha U V).eval h2=0)
    (hf2 : (gateMeanBeta U V).eval h2=0) :
    39/16 < |(gateMeanAlpha U V).eval (-(h1+h2))| ∨
      39/16 < |(gateMeanBeta U V).eval (-(h1+h2))| := by
  let h3 := -(h1+h2)
  have hc := third_unit_cubic_root h1 h2 k h1u h1c h2c hne
  change h3^3=k ∧ Complex.normSq h3=1 ∧ h1+h2+h3=0 at hc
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
  have hL16 : L≤16 := axisL_le_sixteen _ _ (covMode_unit U) (covMode_unit V)
  have hK16 : K≤16 := axisK_le_sixteen _ _ (covMode_unit U) (covMode_unit V)
  have hbound := third_gap a b c e (x h1) (x h2) (x h3) (y h1) (y h2) (y h3)
    L K hL hK hL16 hK16 hxsum hysum hxx hyy hxy hn (by linarith) (by linarith)
    (by linarith) (by linarith)
  change 39/16 < |(gateMeanAlpha U V).eval h3| ∨ 39/16 < |(gateMeanBeta U V).eval h3|
  rw [mean_alpha_eval_any U V h3 h3u,mean_beta_eval_any U V h3 h3u]
  exact hbound


/-- Critical scalar simultaneous flips are incompatible with actual incident data. -/
theorem critical_axes_no_rawM_two (U V : Incident)
    (hL : axisL (covMode U) (covMode V)=16)
    (hK : axisK (covMode U) (covMode V)=16) :
    (rawM U V).re^2 ≠ 2 := by
  have hl := axisL_formula _ _ (covMode_unit U) (covMode_unit V)
  have hk := axisK_formula _ _ (covMode_unit U) (covMode_unit V)
  rw [hL] at hl
  rw [hK] at hk
  have hST : (covMode U).im*(covMode V).im=1 := by linarith
  have hu : (covMode U).re^2+(covMode U).im^2=1 := by
    simpa [Complex.normSq_apply,pow_two] using covMode_unit U
  have hv : (covMode V).re^2+(covMode V).im^2=1 := by
    simpa [Complex.normSq_apply,pow_two] using covMode_unit V
  have hC : covariance U=0 := by
    change (covMode U).re=0
    nlinarith [sq_nonneg ((covMode U).im-(covMode V).im),sq_nonneg (covMode V).re]
  have hE : covariance V=0 := by
    change (covMode V).re=0
    nlinarith [sq_nonneg ((covMode U).im-(covMode V).im),sq_nonneg (covMode U).re]
  have hmU := actual_mean_covariance U
  have hmV := actual_mean_covariance V
  rw [hC] at hmU
  rw [hE] at hmV
  have hux : mean U.x=0 := by nlinarith [sq_nonneg (mean U.y)]
  have huy : mean U.y=0 := by nlinarith [sq_nonneg (mean U.x)]
  have hvx : mean V.x=0 := by nlinarith [sq_nonneg (mean V.y)]
  have hvy : mean V.y=0 := by nlinarith [sq_nonneg (mean V.x)]
  have ⟨htU,hsU⟩ := actual_mean_gates U
  have ⟨htV,hsV⟩ := actual_mean_gates V
  rw [hux] at htU
  rw [huy] at hsU
  rw [hvx] at htV
  rw [hvy] at hsV
  have hraw : (rawM U V).re=U.t*V.t+U.s*V.s := by
    change ((⟨U.t,-U.s⟩ : ℂ)*(⟨V.t,V.s⟩ : ℂ)+
      conj (⟨mean U.x,mean U.y⟩ : ℂ)*(⟨mean V.x,mean V.y⟩ : ℂ)).re=_
    rw [hux,huy,hvx,hvy]
    simp [Complex.mul_re,Complex.conj_re,Complex.conj_im]
  have ht : (U.t*V.t)^2=1 := by rw [mul_pow,htU,htV]; norm_num
  have hs : (U.s*V.s)^2=1 := by rw [mul_pow,hsU,hsV]; norm_num
  intro h
  rw [hraw] at h
  have hz : (U.t*V.t)*(U.s*V.s)=0 := by nlinarith only [h,ht,hs]
  rcases mul_eq_zero.mp hz with hz|hz
  · rw [hz] at ht; norm_num at ht
  · rw [hz] at hs; norm_num at hs


theorem actual_distinct_phase_axis_repeat (U V : Incident) (h1 h2 k : ℂ)
    (h1u : Complex.normSq h1=1) (h2u : Complex.normSq h2=1)
    (h1c : h1^3=k) (h2c : h2^3=k)
    (hne : h1≠h2)
    (ha1 : (gateMeanAlpha U V).eval h1=0)
    (hf1 : (gateMeanBeta U V).eval h1=0)
    (ha2 : (gateMeanAlpha U V).eval h2=0)
    (hf2 : (gateMeanBeta U V).eval h2=0) :
    (ellipseX (covMode U) (covMode V)*h1).re = (ellipseX (covMode U) (covMode V)*h2).re ∨
      (ellipseY (covMode U) (covMode V)*h1).re = (ellipseY (covMode U) (covMode V)*h2).re := by
  let h3 := -(h1+h2)
  have hc := third_unit_cubic_root h1 h2 k h1u h1c h2c hne
  change h3^3=k ∧ Complex.normSq h3=1 ∧ h1+h2+h3=0 at hc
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
  have hL16 : L≤16 := axisL_le_sixteen _ _ (covMode_unit U) (covMode_unit V)
  have hK16 : K≤16 := axisK_le_sixteen _ _ (covMode_unit U) (covMode_unit V)
  by_contra! hh
  have hxne : x h1 ≠ x h2 := by
    intro h
    dsimp [x] at h
    exact hh.1 (by linarith)
  have hyne : y h1 ≠ y h2 := by
    intro h
    dsimp [y] at h
    exact hh.2 (by linarith)
  have hx : 2*a=x h3 := by
    have h : (x h1-x h2)*(2*a+x h1+x h2)=0 := by nlinarith only [ha1,ha2]
    have h' := (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hxne)
    linarith
  have hy : 2*c=y h3 := by
    have h : (y h1-y h2)*(2*c+y h1+y h2)=0 := by nlinarith only [hf1,hf2]
    have h' := (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hyne)
    linarith
  have hcrit := both_flip_critical a b c e (x h1) (x h2) (x h3) (y h1) (y h2) (y h3)
    L K hL hK hL16 hK16 hx hy hxsum hysum hxx hyy hxy hn (by linarith) (by linarith)
  exact critical_axes_no_rawM_two U V hcrit.1 hcrit.2.1 hcrit.2.2.1

#print axioms same_flip_third
#print axioms both_flip_critical
#print axioms actual_third_phase_gap
#print axioms critical_axes_no_rawM_two
#print axioms actual_distinct_phase_axis_repeat
end D5.S3.Quantum.FourierCircuit.KramersThirdPhaseGap

