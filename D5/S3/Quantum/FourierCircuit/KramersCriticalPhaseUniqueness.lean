/- GID: D5/S3/Quantum/FourierCircuit/KramersCriticalPhaseUniqueness
   generality: I
   mirror-B: D5/B/S3/Quantum/FourierCircuit/KramersCriticalPhaseUniqueness
   mirror-E: none(waiver:actual-critical-phase-uniqueness)
   anchors: []
   utility: none
   digest: Exact uniform uniqueness of a mean-compatible phase on any supplied unit cubic if either actual physical covariance is in a rational critical band. -/
import D5.S3.Quantum.FourierCircuit.KramersThirdPhaseGap
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace D5.S3.Quantum.FourierCircuit.KramersCriticalPhaseUniqueness

private theorem square_diff_bound (a b : ℝ) (ha : |a| ≤ 2) (hb : |b| ≤ 2)
    (hd : |a-b| ≤ 1/200) : |a^2-b^2| ≤ 1/50 := by
  have hsum : |a+b|≤4 := by linarith [abs_add_le a b]
  rw [show a^2-b^2=(a-b)*(a+b) by ring,abs_mul]
  calc
    _ ≤ (1/200:ℝ) * |a+b| := mul_le_mul_of_nonneg_right hd (abs_nonneg _)
    _ ≤ 1/50 := by linarith

private theorem sq_bound (x r : ℝ) (hr : 0≤r) (h : |x|≤r) : x^2≤r^2 := by
  rw [←sq_abs x]
  nlinarith only [mul_nonneg (sub_nonneg.mpr h) (show 0≤r+|x| by positivity)]

private theorem square_strict_lower (x r : ℝ) (hr : 0≤r) (h : r< |x|) : r^2<x^2 := by
  rw [←sq_abs x]
  nlinarith only [mul_pos (sub_pos.mpr h) (show 0< |x| +r by linarith)]

private theorem product_square_lower (x y E p q : ℝ)
    (hp : 0<p) (hq : 0<q) (hx : p<x^2) (hy : p<y^2)
    (he : q<E^2) : q*p*p<(E*x*y)^2 := by
  have h1 : p*p<x^2*p := mul_lt_mul_of_pos_right hx hp
  have h2 : x^2*p<x^2*y^2 := mul_lt_mul_of_pos_left hy (by linarith)
  have h3 : q*(p*p)<q*(x^2*y^2) := mul_lt_mul_of_pos_left (h1.trans h2) hq
  have h4 : q*(x^2*y^2)<E^2*(x^2*y^2) :=
    mul_lt_mul_of_pos_right he (mul_pos (by linarith) (by linarith))
  nlinarith only [h3.trans h4]

/-- The two-phase repeat/flip mean equations in a near-critical physical
intercept force an impossible covariance identity.  The hypotheses use
only rational margins, with no division by a physical covariance. -/
theorem near_critical_scalar_no_repeat_flip
    (A B D A0 B0 C0 D0 x y E J r I L K : ℝ)
    (hn : A^2+B^2+D^2=4)
    (ha : |A|≤2) (hb : |B|≤2) (hd : |D|≤2)
    (ha0 : |A0|≤2) (hb0 : |B0|≤2) (hc0 : |C0|≤1/200) (hd0 : |D0|≤2)
    (hac : |A-A0|≤1/200) (hbc : |B-B0|≤1/200) (hdc : |D-D0|≤1/200)
    (hprod : |B0*D0|=|A0*C0|) (hxy : |x^2-y^2|=|A0*C0|)
    (hM1 : A0^2+C0^2=4-2*(x^2+y^2)) (hM2 : B0^2+D0^2=2*(x^2+y^2))
    (hx : x^2≤1) (hy : y^2≤1) (heJ : E^2+J^2=1)
    (hcov : x^2+y^2+2*E*x*y=E^2)
    (hr : |r|≤1/1000) (hI : 99/100≤ |I|)
    (hAx : K=8*(1+r*E+I*J) ∨ K=8*(1-r*E+I*J))
    (hKL : |K-L|≤1/50) (hK : K=8-4*D^2/3)
    (hEq : A^2*L=(4*D^2/3+(K-L)/4)^2) : False := by
  let v := D^2
  let u := (K-L)/4
  have hv0 : 0≤v := sq_nonneg _
  have hv4 : v≤4 := by dsimp [v]; nlinarith only [hn,sq_nonneg A,sq_nonneg B]
  have hK8 : K≤8 := by dsimp [v] at hv0; linarith
  have hK0 : 0≤K := by dsimp [v] at hv4; linarith
  have hu : |u|≤1/200 := by
    dsimp [u]
    rw [abs_div,show |(4:ℝ)|=4 by norm_num]
    linarith
  have hAc : |A^2-A0^2|≤1/50 := square_diff_bound _ _ ha ha0 hac
  have hBc : |B^2-B0^2|≤1/50 := square_diff_bound _ _ hb hb0 hbc
  have hDc : |D^2-D0^2|≤1/50 := square_diff_bound _ _ hd hd0 hdc
  have hp0 : |A0*C0|≤1/100 := by
    rw [abs_mul]
    have h := mul_le_mul_of_nonneg_right ha0 (abs_nonneg C0)
    linarith
  have hsmall : B^2≤1/20 ∨ D^2≤1/20 := by
    by_contra! h
    have hb' : (1/100:ℝ)<B0^2 := by linarith [(abs_le.mp hBc).2]
    have hd' : (1/100:ℝ)<D0^2 := by linarith [(abs_le.mp hDc).2]
    have hb'' : (1/10:ℝ)< |B0| := by
      by_contra! hn'
      have h := sq_bound _ _ (by norm_num : 0≤(1/10:ℝ)) hn'
      linarith
    have hd'' : (1/10:ℝ)< |D0| := by
      by_contra! hn'
      have h := sq_bound _ _ (by norm_num : 0≤(1/10:ℝ)) hn'
      linarith
    have hpro : (1/100:ℝ)< |B0| *|D0| := by
      nlinarith only [mul_lt_mul_of_pos_right hb'' (show 0< |D0| by linarith),
        mul_lt_mul_of_pos_left hd'' (by norm_num : 0<(1/10:ℝ))]
    rw [←abs_mul,hprod] at hpro
    linarith
  have hE : |E|≤1 := by
    by_contra! he
    nlinarith only [square_strict_lower _ _ (by norm_num : 0≤(1:ℝ)) he,sq_nonneg J,heJ]
  have hrE : |r*E|≤1/1000 := by
    rw [abs_mul]
    have h := mul_le_mul_of_nonneg_left hE (abs_nonneg r)
    linarith
  have hIJ : |I*J|≤v/6+1/1000 := by
    have hv6 : 0≤v/6 := by positivity
    rcases hAx with hh|hh
    · have h : I*J= -(v/6)+ -(r*E) := by dsimp [v]; linarith
      rw [h]
      have h' := abs_add_le (-(v/6)) (-(r*E))
      rw [abs_neg,abs_neg,abs_of_nonneg hv6] at h'
      linarith
    · have h : I*J= -(v/6)+r*E := by dsimp [v]; linarith
      rw [h]
      have h' := abs_add_le (-(v/6)) (r*E)
      rw [abs_neg,abs_of_nonneg hv6] at h'
      linarith
  have hJ : (99/100:ℝ) * |J|≤v/6+1/1000 := by
    have h := mul_le_mul_of_nonneg_right hI (abs_nonneg J)
    rw [abs_mul] at hIJ
    linarith
  rcases hsmall with hbsmall|hdsmall
  · have hP : A^2≤4 := by linarith [sq_nonneg B,sq_nonneg D]
    have hterm1 : B^2*K≤(1/20:ℝ)*8 := by
      have h := mul_le_mul_of_nonneg_right hbsmall hK0
      linarith
    have hterm2 : |A^2*(K-L)|≤4*(1/50:ℝ) := by
      rw [abs_mul,abs_of_nonneg (sq_nonneg A)]
      have h := mul_le_mul_of_nonneg_left hKL (sq_nonneg A)
      linarith
    have hu2 : u^2≤(1/200:ℝ)^2 := sq_bound _ _ (by norm_num) hu
    have hvu : |v*u|≤4*(1/200:ℝ) := by
      rw [abs_mul,abs_of_nonneg hv0]
      have h := mul_le_mul_of_nonneg_left hu hv0
      linarith
    have heq' : A^2*L=(4*v/3+u)^2 := by simpa [v,u] using hEq
    have hw : (4-v)*(8-4*v/3)-16*v^2/9 = B^2*K + A^2*(K-L) + 8*v*u/3+u^2 := by
      have hnk : (A^2+B^2+v-4)*K=0 := by rw [show A^2+B^2+v=4 by simpa [v] using hn]; ring
      have hkprod : (4-v)*(K-(8-4*v/3))=0 := by rw [show K=8-4*v/3 by simpa [v] using hK]; ring
      nlinarith only [hnk,hkprod,heq']
    have hwupper : (4-v)*(8-4*v/3)-16*v^2/9<1 := by
      have ha' := (abs_le.mp hterm2).2
      have hvu' := (abs_le.mp hvu).2
      linarith [hw,hterm1,hu2]
    have hwlower : -1<(4-v)*(8-4*v/3)-16*v^2/9 := by
      have ha' := (abs_le.mp hterm2).1
      have hvu' := (abs_le.mp hvu).1
      linarith [hw,mul_nonneg (sq_nonneg B) hK0,sq_nonneg u]
    have hv2 : 2<v := by
      by_contra! hv2'
      have h := mul_nonneg (sub_nonneg.mpr hv2') (show 0≤v+2 by linarith)
      nlinarith only [h,hv2',hwupper]
    have hv24 : v<12/5 := by
      by_contra! hv24'
      have h := mul_nonneg (sub_nonneg.mpr hv24') (show 0≤v+12/5 by linarith)
      nlinarith only [h,hv24',hwlower]
    have hmlo : 49/50<x^2+y^2 := by
      dsimp [v] at hv2
      linarith [hM2,(abs_le.mp hDc).2,(abs_le.mp hBc).2,sq_nonneg B]
    have hmhi : x^2+y^2<5/4 := by
      dsimp [v] at hv24
      linarith [hM2,(abs_le.mp hDc).1,(abs_le.mp hBc).1]
    have hdiff : |x^2-y^2|≤1/100 := by rw [hxy]; exact hp0
    have hxx : 12/25<x^2 := by linarith [(abs_le.mp hdiff).1]
    have hyy : 12/25<y^2 := by linarith [(abs_le.mp hdiff).2]
    have hJ' : |J|≤5/12 := by linarith
    have hEE : 4/5<E^2 := by nlinarith only [heJ,sq_bound _ _ (by norm_num : 0≤(5/12:ℝ)) hJ']
    have hprod2 := product_square_lower x y E (12/25) (4/5) (by norm_num) (by norm_num) hxx hyy hEE
    have hbound : |E*x*y|≤2/5 := by
      apply abs_le.mpr
      constructor <;> nlinarith only [hcov,hmlo,hmhi,hEE,heJ,sq_nonneg J]
    nlinarith only [hprod2,sq_bound _ _ (by norm_num : 0≤(2/5:ℝ)) hbound]
  · have hvsmall : v≤1/20 := hdsmall
    have hL7 : 7<L := by dsimp [v] at hvsmall; linarith [(abs_le.mp hKL).2]
    have hcros : |4*v/3+u|≤3/40 := by
      have hvabs : |4*v/3|=4*v/3 := abs_of_nonneg (by positivity)
      linarith [abs_add_le (4*v/3) u]
    have hAsq : A^2<1/1000 := by
      have heq' : A^2*L=(4*v/3+u)^2 := by simpa [v,u] using hEq
      have h := sq_bound _ _ (by norm_num : 0≤(3/40:ℝ)) hcros
      have hh := mul_nonneg (sq_nonneg A) (show 0≤L-7 by linarith)
      nlinarith only [heq',h,hh]
    have hAabs : |A|≤1/25 := by
      by_contra! hh
      nlinarith only [hAsq,square_strict_lower _ _ (by norm_num : 0≤(1/25:ℝ)) hh]
    have hA0abs : |A0|≤1/20 := by
      have hh := abs_add_le (A0-A) A
      rw [show A0-A+A=A0 by ring,abs_sub_comm A0 A] at hh
      linarith
    have hmlo : 199/100<x^2+y^2 := by
      nlinarith only [hM1,sq_bound _ _ (by norm_num : 0≤(1/20:ℝ)) hA0abs,
        sq_bound _ _ (by norm_num : 0≤(1/200:ℝ)) hc0]
    have hxx : 99/100<x^2 := by linarith
    have hyy : 99/100<y^2 := by linarith
    have hJ' : |J|≤1/50 := by linarith
    have hEE : 99/100<E^2 := by nlinarith only [heJ,sq_bound _ _ (by norm_num : 0≤(1/50:ℝ)) hJ']
    have hprod2 := product_square_lower x y E (99/100) (99/100) (by norm_num) (by norm_num) hxx hyy hEE
    have hbound : |E*x*y|≤3/5 := by
      apply abs_le.mpr
      constructor <;> nlinarith only [hcov,hmlo,hx,hy,hEE,heJ,sq_nonneg J]
    nlinarith only [hprod2,sq_bound _ _ (by norm_num : 0≤(3/5:ℝ)) hbound]


private theorem abs_le_of_sq_le (x r : ℝ) (hr : 0≤r) (h : x^2≤r^2) : |x|≤r := by
  by_contra! hh
  exact (not_lt_of_ge h) (square_strict_lower x r hr hh)

private theorem sign_approx (t a : ℝ) (h : t^2+a^2=1) :
    ∃ t0 : ℝ, t0^2=1 ∧ |t-t0|≤a^2 := by
  have hta : |t|^2+a^2=1 := by rwa [sq_abs]
  have ht1 : |t|≤1 := abs_le_of_sq_le _ _ (by norm_num) (by nlinarith only [h,sq_nonneg a])
  have hbound : 1-|t|≤a^2 := by
    nlinarith only [hta,mul_nonneg (abs_nonneg t) (sub_nonneg.mpr ht1)]
  rcases le_total 0 t with ht|ht
  · refine ⟨1,by norm_num,?_⟩
    rw [abs_of_nonneg ht] at hbound ht1
    rw [abs_of_nonpos (sub_nonpos.mpr ht1)]
    linarith
  · refine ⟨-1,by norm_num,?_⟩
    rw [abs_of_nonpos ht] at hbound ht1
    rw [abs_of_nonneg (by linarith : 0≤t-(-1))]
    linarith

private theorem near_critical_means (a b t s r : ℝ)
    (hr : |r|≤1/1000) (hc : a^2+b^2+2*r*a*b=r^2)
    (ht : t^2+a^2=1) (hs : s^2+b^2=1) :
    |a|≤1/500 ∧ |b|≤1/500 ∧ ∃ t0 s0 : ℝ, t0^2=1 ∧ s0^2=1 ∧
      |t-t0|≤1/250000 ∧ |s-s0|≤1/250000 := by
  have hab : |2*a*b|≤a^2+b^2 := by
    apply abs_le.mpr
    constructor
    · nlinarith only [sq_nonneg (a+b)]
    · nlinarith only [sq_nonneg (a-b)]
  have hrab : |2*r*a*b|≤(a^2+b^2)/1000 := by
    rw [show 2*r*a*b=r*(2*a*b) by ring,abs_mul]
    calc
      _ ≤ (1/1000:ℝ)*|2*a*b| := mul_le_mul_of_nonneg_right hr (abs_nonneg _)
      _ ≤ _ := by linarith
  have hrad := sq_bound r (1/1000) (by norm_num) hr
  have hmass : (999/1000:ℝ)*(a^2+b^2)≤(1/1000:ℝ)^2 :=
    by linarith [hc,(abs_le.mp hrab).1]
  have hA : |a|≤1/500 := abs_le_of_sq_le _ _ (by norm_num) (by nlinarith only [hmass,sq_nonneg b])
  have hB : |b|≤1/500 := abs_le_of_sq_le _ _ (by norm_num) (by nlinarith only [hmass,sq_nonneg a])
  obtain ⟨t0,ht0,htd⟩ := sign_approx t a ht
  obtain ⟨s0,hs0,hsd⟩ := sign_approx s b hs
  refine ⟨hA,hB,t0,s0,ht0,hs0,?_,?_⟩
  · linarith [sq_bound _ _ (by norm_num : 0≤(1/500:ℝ)) hA]
  · linarith [sq_bound _ _ (by norm_num : 0≤(1/500:ℝ)) hB]

private theorem term_bound (u v e : ℝ) (hu : |u|≤e) (hv : |v|≤1) :
    |u*v|≤e := by
  rw [abs_mul]
  have h := mul_le_mul_of_nonneg_left hv (abs_nonneg u)
  linarith

private theorem intercept_diff_bound (a b c d p q m n : ℝ)
    (ha : |a|≤1/250000) (hb : |b|≤1/250000)
    (hc : |c|≤1/500) (hd : |d|≤1/500)
    (hp : |p|≤1) (hq : |q|≤1) (hm : |m|≤1) (hn : |n|≤1) :
    |a*p+b*q+c*m+d*n|≤1/200 := by
  have h1 := term_bound a p _ ha hp
  have h2 := term_bound b q _ hb hq
  have h3 := term_bound c m _ hc hm
  have h4 := term_bound d n _ hd hn
  have h5 := abs_add_le (a*p) (b*q)
  have h6 := abs_add_le (a*p+b*q) (c*m)
  have h7 := abs_add_le (a*p+b*q+c*m) (d*n)
  linarith only [h1,h2,h3,h4,h5,h6,h7]

private theorem criticalized_data (a b t s x y T S r : ℝ)
    (hr : |r|≤1/1000) (hc : a^2+b^2+2*r*a*b=r^2)
    (ht : t^2+a^2=1) (hs : s^2+b^2=1) (hT : T^2+x^2=1) (hS : S^2+y^2=1) :
    let A := t*T+s*S+a*x+b*y
    let C := t*S-s*T+a*y-b*x
    let B := -T*a+S*b+t*x-s*y
    let D := S*a+T*b-s*x-t*y
    ∃ A0 B0 C0 D0 : ℝ,
      |A0|≤2 ∧ |B0|≤2 ∧ |C0|≤2 ∧ |D0|≤2 ∧
      |A-A0|≤1/200 ∧ |B-B0|≤1/200 ∧ |C-C0|≤1/200 ∧ |D-D0|≤1/200 ∧
      |B0*D0|=|A0*C0| ∧ |x^2-y^2|=|A0*C0| ∧
      A0^2+C0^2=4-2*(x^2+y^2) ∧ B0^2+D0^2=2*(x^2+y^2) := by
  dsimp
  obtain ⟨ha,hb,t0,s0,ht0,hs0,htd,hsd⟩ := near_critical_means a b t s r hr hc ht hs
  have hx : |x|≤1 := abs_le_of_sq_le _ _ (by norm_num) (by nlinarith only [hT,sq_nonneg T])
  have hy : |y|≤1 := abs_le_of_sq_le _ _ (by norm_num) (by nlinarith only [hS,sq_nonneg S])
  have hT' : |T|≤1 := abs_le_of_sq_le _ _ (by norm_num) (by nlinarith only [hT,sq_nonneg x])
  have hS' : |S|≤1 := abs_le_of_sq_le _ _ (by norm_num) (by nlinarith only [hS,sq_nonneg y])
  let A0 := t0*T+s0*S
  let C0 := t0*S-s0*T
  let B0 := t0*x-s0*y
  let D0 := -s0*x-t0*y
  have hM1 : A0^2+C0^2=4-2*(x^2+y^2) := by
    dsimp [A0,C0]
    calc
      _ = (t0^2+s0^2)*(T^2+S^2) := by ring
      _ = _ := by rw [ht0,hs0]; linarith
  have hM2 : B0^2+D0^2=2*(x^2+y^2) := by
    dsimp [B0,D0]
    calc
      _ = (t0^2+s0^2)*(x^2+y^2) := by ring
      _ = _ := by rw [ht0,hs0]; ring
  have hp : A0*C0=t0*s0*(x^2-y^2) := by
    dsimp [A0,C0]
    calc
      _ = (t0^2-s0^2)*T*S+t0*s0*(S^2-T^2) := by ring
      _ = _ := by rw [ht0,hs0,show S^2-T^2=x^2-y^2 by linarith]; ring
  have hq : B0*D0= -(t0*s0*(x^2-y^2)) := by
    dsimp [B0,D0]
    calc
      _ = (s0^2-t0^2)*x*y-t0*s0*(x^2-y^2) := by ring
      _ = _ := by rw [ht0,hs0]; ring
  have ht0' : |t0|=1 := by
    rcases (sq_eq_one_iff.mp ht0) with h|h <;> rw [h] <;> norm_num
  have hs0' : |s0|=1 := by
    rcases (sq_eq_one_iff.mp hs0) with h|h <;> rw [h] <;> norm_num
  have hA0 : |A0|≤2 := abs_le_of_sq_le _ _ (by norm_num) (by nlinarith only [hM1,sq_nonneg C0,sq_nonneg x,sq_nonneg y])
  have hC0 : |C0|≤2 := abs_le_of_sq_le _ _ (by norm_num) (by nlinarith only [hM1,sq_nonneg A0,sq_nonneg x,sq_nonneg y])
  have hB0 : |B0|≤2 := abs_le_of_sq_le _ _ (by norm_num) (by nlinarith only [hM2,sq_nonneg D0,hT,hS,sq_nonneg T,sq_nonneg S])
  have hD0 : |D0|≤2 := abs_le_of_sq_le _ _ (by norm_num) (by nlinarith only [hM2,sq_nonneg B0,hT,hS,sq_nonneg T,sq_nonneg S])
  refine ⟨A0,B0,C0,D0,hA0,hB0,hC0,hD0,?_,?_,?_,?_,?_,?_,hM1,hM2⟩
  · convert intercept_diff_bound (t-t0) (s-s0) a b T S x y htd hsd ha hb hT' hS' hx hy using 1
    dsimp [A0]; congr 1; ring
  · convert intercept_diff_bound (t-t0) (s-s0) a b x (-y) (-T) S htd hsd ha hb hx (by simpa using hy) (by simpa using hT') hS' using 1
    dsimp [B0]; congr 1; ring
  · convert intercept_diff_bound (t-t0) (s-s0) a b S (-T) y (-x) htd hsd ha hb hS' (by simpa using hT') hy (by simpa using hx) using 1
    dsimp [C0]; congr 1; ring
  · convert intercept_diff_bound (t-t0) (s-s0) a b (-y) (-x) S T htd hsd ha hb (by simpa using hy) (by simpa using hx) hS' hT' using 1
    dsimp [D0]; congr 1; ring
  · rw [hq,hp,abs_neg]
  · rw [hp,abs_mul,abs_mul,ht0',hs0',one_mul,one_mul]

private theorem repeat_flip_equations (a b c e x1 x2 x3 y1 y2 y3 L K : ℝ)
    (hL : 0<L) (hK : 0<K) (hx : x1=x2)
    (hsx : x1+x2+x3=0) (hsy : y1+y2+y3=0)
    (hxx : 3*x3^2+(x1-x2)^2=3*L)
    (hyy : 3*y3^2+(y1-y2)^2=3*K)
    (hxy : 3*x3*y3+(x1-x2)*(y1-y2)=0)
    (hn : a^2+b^2+c^2+e^2=4)
    (ha1 : (a+x1)^2+b^2-6=0)
    (hf1 : (c+y1)^2+e^2-6=0)
    (hf2 : (c+y2)^2+e^2-6=0) :
    c=0 ∧ K=8-4*e^2/3 ∧ a^2*L=(4*e^2/3+(K-L)/4)^2 := by
  have hx3 : x3^2=L := by rw [hx] at hxx; nlinarith
  have hxne : x3≠0 := by intro hh; rw [hh] at hx3; nlinarith
  have hy3 : y3=0 := by
    rw [hx,sub_self,zero_mul,add_zero] at hxy
    exact (mul_eq_zero.mp hxy).resolve_left (mul_ne_zero (by norm_num) hxne)
  have hy2 : y2= -y1 := by linarith
  have hysq : 4*y1^2=3*K := by rw [hy3,hy2] at hyy; nlinarith
  have hyne : y1≠0 := by intro hh; rw [hh] at hysq; nlinarith
  rw [hy2] at hf2
  have hcy : c*y1=0 := by nlinarith only [hf1,hf2]
  have hc : c=0 := (mul_eq_zero.mp hcy).resolve_right hyne
  rw [hc] at hf1 hn
  have he : K=8-4*e^2/3 := by nlinarith only [hysq,hf1]
  have hX : x3= -2*x1 := by linarith
  have hx1 : 4*x1^2=L := by rw [hX] at hx3; nlinarith
  have hcross : 2*a*x1=4*e^2/3+(K-L)/4 := by nlinarith only [ha1,hx1,he,hn]
  have hsquare := congrArg (fun z : ℝ => z^2) hcross
  have hprod := congrArg (fun z : ℝ => a^2*z) hx1
  exact ⟨hc,he,by nlinarith only [hsquare,hprod]⟩

open scoped Quaternion ComplexConjugate
open D5.S3.Quantum.FourierCircuit.KramersAffineYObstruction
open D5.S3.Quantum.FourierCircuit.KramersNearMaximalMean
open D5.S3.Quantum.FourierCircuit.KramersRelativeMeanEllipse
open D5.S3.Quantum.FourierCircuit.KramersFullRelativeModes
open D5.S3.Quantum.FourierCircuit.KramersPhaseRankCriterion
open D5.S3.Quantum.FourierCircuit.KramersTwoPhaseGap
open D5.S3.Quantum.FourierCircuit.KramersThirdPhaseGap
open LaurentOne

/-- In the uniform near-zero covariance band of the first actual
incident, two distinct phases on any common cubic cannot both pass
the two literal mean gates. -/
theorem actual_near_critical_two_phase_first (U V : Incident) (h1 h2 k : ℂ)
    (hcrit : |covariance U| ≤ 1/1000)
    (h1u : Complex.normSq h1=1) (h2u : Complex.normSq h2=1)
    (h1c : h1^3=k) (h2c : h2^3=k)
    (hne : h1≠h2)
    (ha1 : (gateMeanAlpha U V).eval h1=0)
    (hf1 : (gateMeanBeta U V).eval h1=0)
    (ha2 : (gateMeanAlpha U V).eval h2=0)
    (hf2 : (gateMeanBeta U V).eval h2=0) : False := by
  have hrepeat := actual_distinct_phase_axis_repeat U V h1 h2 k h1u h2u h1c h2c hne ha1 hf1 ha2 hf2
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
  let r := (covMode U).re
  let I := (covMode U).im
  let E := (covMode V).re
  let J := (covMode V).im
  have hUunit : r^2+I^2=1 := by simpa [r,I,Complex.normSq_apply,pow_two] using covMode_unit U
  have hVunit : E^2+J^2=1 := by simpa [E,J,Complex.normSq_apply,pow_two] using covMode_unit V
  have hr : |r|≤1/1000 := hcrit
  have hI : 99/100≤|I| := by
    by_contra! hh
    nlinarith only [hUunit,sq_bound _ _ (by norm_num : 0≤(99/100:ℝ)) hh.le,
      sq_bound _ _ (by norm_num : 0≤(1/1000:ℝ)) hr]
  have hLf : L=8*(1+r*E+I*J) := axisL_formula _ _ (covMode_unit U) (covMode_unit V)
  have hKf : K=8*(1-r*E+I*J) := axisK_formula _ _ (covMode_unit U) (covMode_unit V)
  have hE : |E|≤1 := abs_le_of_sq_le _ _ (by norm_num) (by nlinarith only [hVunit,sq_nonneg J])
  have hrE := term_bound r E _ hr hE
  have hKL : |K-L|≤1/50 := by
    rw [show K-L= -16*(r*E) by linarith [hLf,hKf],abs_mul,show |(-16:ℝ)|=16 by norm_num]
    linarith
  have hcovU := actual_mean_covariance U
  change (mean U.x)^2+(mean U.y)^2+2*r*mean U.x*mean U.y=r^2 at hcovU
  have hcovV := actual_mean_covariance V
  change (mean V.x)^2+(mean V.y)^2+2*E*mean V.x*mean V.y=E^2 at hcovV
  have ⟨htU0,hsU0⟩ := actual_mean_gates U
  have ⟨htV0,hsV0⟩ := actual_mean_gates V
  have htU : U.t^2+(mean U.x)^2=1 := by linarith
  have hsU : U.s^2+(mean U.y)^2=1 := by linarith
  have htV : V.t^2+(mean V.x)^2=1 := by linarith
  have hsV : V.s^2+(mean V.y)^2=1 := by linarith
  have hVx : (mean V.x)^2≤1 := by nlinarith only [htV,sq_nonneg V.t]
  have hVy : (mean V.y)^2≤1 := by nlinarith only [hsV,sq_nonneg V.s]
  have hrawA : a=U.t*V.t+U.s*V.s+mean U.x*mean V.x+mean U.y*mean V.y := by
    change ((⟨U.t,-U.s⟩ : ℂ)*(⟨V.t,V.s⟩ : ℂ)+conj (⟨mean U.x,mean U.y⟩ : ℂ)*(⟨mean V.x,mean V.y⟩ : ℂ)).re=_
    simp [Complex.mul_re,Complex.conj_re,Complex.conj_im]
    ring
  have hrawC : c=U.t*V.s-U.s*V.t+mean U.x*mean V.y-mean U.y*mean V.x := by
    change ((⟨U.t,-U.s⟩ : ℂ)*(⟨V.t,V.s⟩ : ℂ)+conj (⟨mean U.x,mean U.y⟩ : ℂ)*(⟨mean V.x,mean V.y⟩ : ℂ)).im=_
    simp [Complex.mul_im,Complex.conj_re,Complex.conj_im]
    ring
  have hrawB : b= -V.t*mean U.x+V.s*mean U.y+U.t*mean V.x-U.s*mean V.y := relative_mean_imI U V
  have hrawD : e= V.s*mean U.x+V.t*mean U.y-U.s*mean V.x-U.t*mean V.y := relative_mean_imJ U V
  obtain ⟨A0,B0,C0,D0,hA0,hB0,hC0,hD0,hAc,hBc,hCc,hDc,hprod0,hxy0,hM1,hM2⟩ :=
    criticalized_data (mean U.x) (mean U.y) U.t U.s (mean V.x) (mean V.y) V.t V.s r hr hcovU htU hsU htV hsV
  rw [←hrawA] at hAc
  rw [←hrawB] at hBc
  rw [←hrawC] at hCc
  rw [←hrawD] at hDc
  have ha : |a|≤2 := abs_le_of_sq_le _ _ (by norm_num) (by nlinarith only [hn,sq_nonneg b,sq_nonneg c,sq_nonneg e])
  have hb : |b|≤2 := abs_le_of_sq_le _ _ (by norm_num) (by nlinarith only [hn,sq_nonneg a,sq_nonneg c,sq_nonneg e])
  have hc : |c|≤2 := abs_le_of_sq_le _ _ (by norm_num) (by nlinarith only [hn,sq_nonneg a,sq_nonneg b,sq_nonneg e])
  have he : |e|≤2 := abs_le_of_sq_le _ _ (by norm_num) (by nlinarith only [hn,sq_nonneg a,sq_nonneg b,sq_nonneg c])
  rcases hrepeat with hsame|hsame
  · have hx : x h1=x h2 := by dsimp [x]; rw [hsame]
    obtain ⟨hcz,hKe,hEq⟩ := repeat_flip_equations a b c e (x h1) (x h2) (x h3) (y h1) (y h2) (y h3) L K hL hK hx hxsum hysum hxx hyy hxy hn ha1 hf1 hf2
    rw [hcz,zero_sub,abs_neg] at hCc
    exact near_critical_scalar_no_repeat_flip a b e A0 B0 C0 D0 (mean V.x) (mean V.y) E J r I L K
      (by rw [hcz] at hn; linarith) ha hb he hA0 hB0 hCc hD0 hAc hBc hDc hprod0 hxy0 hM1 hM2 hVx hVy hVunit hcovV hr hI
      (Or.inr hKf) hKL hKe hEq
  · have hy : y h1=y h2 := by dsimp [y]; rw [hsame]
    have hxy' : 3*y h3*x h3+(y h1-y h2)*(x h1-x h2)=0 := by nlinarith only [hxy]
    obtain ⟨haz,hLe,hEq⟩ := repeat_flip_equations c e a b (y h1) (y h2) (y h3) (x h1) (x h2) (x h3) K L hK hL hy hysum hxsum hyy hxx hxy' (by linarith only [hn]) hf1 ha1 ha2
    rw [haz,zero_sub,abs_neg] at hAc
    have hprod' : |D0*B0|=|C0*A0| := by rw [mul_comm D0 B0,mul_comm C0 A0,hprod0]
    have hxy' : |(mean V.x)^2-(mean V.y)^2|=|C0*A0| := by rw [mul_comm C0 A0,hxy0]
    exact near_critical_scalar_no_repeat_flip c e b C0 D0 A0 B0 (mean V.x) (mean V.y) E J r I K L
      (by rw [haz] at hn; linarith) hc he hb hC0 hD0 hAc hB0 hCc hDc hBc hprod' hxy' (by linarith only [hM1]) (by linarith only [hM2]) hVx hVy hVunit hcovV hr hI
      (Or.inl hLf) (by rwa [abs_sub_comm]) hLe hEq


/-- Reversal of an ordered incident pair conjugates the phase, and
preserves both mean gate residuals. -/
theorem gateMeanAlpha_swap (U V : Incident) (h : ℂ) (hu : Complex.normSq h=1) :
    (gateMeanAlpha V U).eval (conj h)=(gateMeanAlpha U V).eval h := by
  have hu' : Complex.normSq (conj h)=1 := by rwa [Complex.normSq_conj]
  rw [mean_alpha_eval_any V U _ hu',mean_alpha_eval_any U V h hu]
  have hX : ellipseX (covMode V) (covMode U) = conj (ellipseX (covMode U) (covMode V)) := by
    unfold ellipseX
    simp [mul_comm]
  rw [hX,←map_mul,Complex.conj_re]
  have hraw : (rawM V U).re=(rawM U V).re := by
    change ((⟨V.t,-V.s⟩ : ℂ)*(⟨U.t,U.s⟩ : ℂ)+conj (⟨mean V.x,mean V.y⟩ : ℂ)*(⟨mean U.x,mean U.y⟩ : ℂ)).re=
      ((⟨U.t,-U.s⟩ : ℂ)*(⟨V.t,V.s⟩ : ℂ)+conj (⟨mean U.x,mean U.y⟩ : ℂ)*(⟨mean V.x,mean V.y⟩ : ℂ)).re
    simp [Complex.mul_re,Complex.conj_re,Complex.conj_im]; ring
  have hB : mean (relB V U)= -mean (relB U V) := by
    unfold relB
    rw [relative_mean_imI,relative_mean_imI]
    ring
  rw [hraw,hB,neg_sq]

theorem gateMeanBeta_swap (U V : Incident) (h : ℂ) (hu : Complex.normSq h=1) :
    (gateMeanBeta V U).eval (conj h)=(gateMeanBeta U V).eval h := by
  have hu' : Complex.normSq (conj h)=1 := by rwa [Complex.normSq_conj]
  rw [mean_beta_eval_any V U _ hu',mean_beta_eval_any U V h hu]
  have hY : ellipseY (covMode V) (covMode U) = -conj (ellipseY (covMode U) (covMode V)) := by
    unfold ellipseY
    simp [sub_eq_add_neg,add_comm]
  rw [hY,neg_mul,←map_mul,Complex.neg_re,Complex.conj_re]
  have hraw : (rawM V U).im= -(rawM U V).im := by
    change ((⟨V.t,-V.s⟩ : ℂ)*(⟨U.t,U.s⟩ : ℂ)+conj (⟨mean V.x,mean V.y⟩ : ℂ)*(⟨mean U.x,mean U.y⟩ : ℂ)).im=
      -((⟨U.t,-U.s⟩ : ℂ)*(⟨V.t,V.s⟩ : ℂ)+conj (⟨mean U.x,mean U.y⟩ : ℂ)*(⟨mean V.x,mean V.y⟩ : ℂ)).im
    simp [Complex.mul_im,Complex.conj_re,Complex.conj_im]; ring
  have hD : mean (relD V U)= -mean (relD U V) := by
    unfold relD
    rw [relative_mean_imJ,relative_mean_imJ]
    ring
  rw [hraw,hD,neg_sq]
  ring

/-- Actual mean-compatible phases are unique on any common cubic
when either physical incident is in the closed critical band. This
includes zero covariance, with no rational relativeKappa hypothesis. -/
theorem actual_near_critical_two_phase_either (U V : Incident) (h1 h2 k : ℂ)
    (hcrit : |covariance U| ≤ 1/1000 ∨ |covariance V| ≤ 1/1000)
    (h1u : Complex.normSq h1=1) (h2u : Complex.normSq h2=1)
    (h1c : h1^3=k) (h2c : h2^3=k)
    (hne : h1≠h2)
    (ha1 : (gateMeanAlpha U V).eval h1=0)
    (hf1 : (gateMeanBeta U V).eval h1=0)
    (ha2 : (gateMeanAlpha U V).eval h2=0)
    (hf2 : (gateMeanBeta U V).eval h2=0) : False := by
  rcases hcrit with hU|hV
  · exact actual_near_critical_two_phase_first U V h1 h2 k hU h1u h2u h1c h2c hne ha1 hf1 ha2 hf2
  · have hh1 : Complex.normSq (conj h1)=1 := by rwa [Complex.normSq_conj]
    have hh2 : Complex.normSq (conj h2)=1 := by rwa [Complex.normSq_conj]
    have hk1 : (conj h1)^3=conj k := by rw [←map_pow,h1c]
    have hk2 : (conj h2)^3=conj k := by rw [←map_pow,h2c]
    have hne' : conj h1≠conj h2 := by
      intro h
      apply hne
      have he := congrArg (fun z : ℂ => conj z) h
      simpa using he
    exact actual_near_critical_two_phase_first V U (conj h1) (conj h2) (conj k) hV hh1 hh2 hk1 hk2 hne'
      (by rw [gateMeanAlpha_swap U V h1 h1u,ha1])
      (by rw [gateMeanBeta_swap U V h1 h1u,hf1])
      (by rw [gateMeanAlpha_swap U V h2 h2u,ha2])
      (by rw [gateMeanBeta_swap U V h2 h2u,hf2])

end D5.S3.Quantum.FourierCircuit.KramersCriticalPhaseUniqueness
