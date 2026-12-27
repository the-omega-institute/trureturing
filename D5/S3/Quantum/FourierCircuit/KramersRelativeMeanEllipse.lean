/- GID: D5/S3/Quantum/FourierCircuit/KramersRelativeMeanEllipse
   generality: I
   mirror-B: D5/B/S3/Quantum/FourierCircuit/KramersRelativeMeanEllipse
   mirror-E: none(waiver:exact-relative-mean-ellipse)
   anchors: []
   utility: none
   digest: Exact relative mean-plane polarization ellipse and universal covariance separation for actual normalized physical incident data. -/
import D5.S3.Quantum.FourierCircuit.KramersNearMaximalMean

noncomputable section
open scoped ComplexConjugate
set_option autoImplicit false
namespace D5.S3.Quantum.FourierCircuit.KramersRelativeMeanEllipse
open D5.S3.Quantum.FourierCircuit.KramersAffineYObstruction
open D5.S3.Quantum.FourierCircuit.KramersNearMaximalMean

/-- Actual complex covariance and handedness of one physical incident. -/
def covMode (U : Incident) : ℂ := conj (mode U.x)*mode U.y
/-- Actual relative centered phase between the two first real modes. -/
def relMode (U V : Incident) : ℂ := conj (mode U.x)*mode V.x
/-- Horizontal and vertical ellipse coefficient. -/
def ellipseX (d f : ℂ) : ℂ := 1+conj d*f
def ellipseY (d f : ℂ) : ℂ := f-conj d
def axisL (d f : ℂ) : ℝ := 4*Complex.normSq (ellipseX d f)
def axisK (d f : ℂ) : ℝ := 4*Complex.normSq (ellipseY d f)

theorem covMode_unit (U : Incident) : Complex.normSq (covMode U)=1 := by
  have ⟨hp,hq⟩ := actual_mode_gates U
  rw [covMode,Complex.normSq_mul,Complex.normSq_conj,hp,hq,mul_one]

theorem relMode_unit (U V : Incident) : Complex.normSq (relMode U V)=1 := by
  have hp := (actual_mode_gates U).1
  have hq := (actual_mode_gates V).1
  rw [relMode,Complex.normSq_mul,Complex.normSq_conj,hp,hq,mul_one]

/-- The exact two semiaxes squared, in terms of complex covariance and
relative handedness. -/
theorem axisL_formula (d f : ℂ) (hd : Complex.normSq d=1)
    (hf : Complex.normSq f=1) :
    axisL d f=8*(1+d.re*f.re+d.im*f.im) := by
  unfold axisL ellipseX
  rw [Complex.normSq_add,Complex.normSq_mul,Complex.normSq_conj,hd,hf]
  simp [Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

theorem axisK_formula (d f : ℂ) (hd : Complex.normSq d=1)
    (hf : Complex.normSq f=1) :
    axisK d f=8*(1-d.re*f.re+d.im*f.im) := by
  unfold axisK ellipseY
  rw [Complex.normSq_sub,Complex.normSq_conj,hd,hf]
  simp [Complex.mul_re]
  ring

/-- For unit covariance modes the ellipse coefficients are orthogonal
over the reals. -/
theorem ellipse_orthogonal (d f : ℂ) (hd : Complex.normSq d=1)
    (hf : Complex.normSq f=1) :
    (ellipseX d f*conj (ellipseY d f)).re=0 := by
  simp [Complex.normSq_apply] at hd hf
  simp [ellipseX,ellipseY,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im]
  linear_combination d.re*hf-f.re*hd

private theorem unit_mul_cov (p q : ℂ) (hp : Complex.normSq p=1) :
    p*(conj p*q)=q := by
  rw [← mul_assoc,Complex.mul_conj,hp]
  norm_num

/-- The prior literal centered relative mean, now expressed using only
the covariance modes and one unit relative phase. -/
theorem centered_relative_ellipse (U V : Incident) :
    centeredRelative U V =
      ⟨2*(ellipseX (covMode U) (covMode V)*relMode U V).re,
       2*(ellipseY (covMode U) (covMode V)*relMode U V).re⟩ := by
  let p := mode U.x
  let q := mode U.y
  let r := mode V.x
  let l := mode V.y
  let d := covMode U
  let f := covMode V
  let h := relMode U V
  have hp := (actual_mode_gates U).1
  have hr := (actual_mode_gates V).1
  have eq : q=p*d := by symm; exact unit_mul_cov p q hp
  have el : l=r*f := by symm; exact unit_mul_cov r l hr
  have hh : h=conj p*r := rfl
  change conj (p+Complex.I*q)*(r+Complex.I*l)+(p-Complex.I*q)*conj (r-Complex.I*l)=_
  rw [eq,el]
  change _ = (⟨2*(ellipseX d f*h).re,2*(ellipseY d f*h).re⟩ : ℂ)
  rw [hh]
  apply Complex.ext <;>
    simp [ellipseX,ellipseY,Complex.mul_re,Complex.mul_im,
      Complex.conj_re,Complex.conj_im] <;> ring

end D5.S3.Quantum.FourierCircuit.KramersRelativeMeanEllipse


open scoped ComplexConjugate
namespace D5.S3.Quantum.FourierCircuit.KramersRelativeMeanEllipse
open D5.S3.Quantum.FourierCircuit.KramersAffineYObstruction
open D5.S3.Quantum.FourierCircuit.KramersNearMaximalMean

/-- Exact weighted support bound squared for the ellipse, including
degenerate coefficients and arbitrary real nonnegative weights. -/
theorem ellipse_weighted_support_sq (d f h : ℂ) (hd : Complex.normSq d=1)
    (hf : Complex.normSq f=1) (hh : Complex.normSq h=1)
    (k m : ℝ) :
    (k* |2*(ellipseX d f*h).re| + m * |2*(ellipseY d f*h).re|)^2 ≤
      k^2*axisL d f+m^2*axisK d f := by
  let x := (ellipseX d f*h).re
  let y := (ellipseX d f*h).im
  let u := (ellipseY d f*h).re
  let v := (ellipseY d f*h).im
  have hhc : h*conj h=1 := by rw [Complex.mul_conj,hh]; norm_num
  have he : (ellipseX d f*h)*conj (ellipseY d f*h) =
      ellipseX d f*conj (ellipseY d f) := by
    rw [map_mul]
    calc
      _ = (ellipseX d f*conj (ellipseY d f))*(h*conj h) := by ring
      _ = _ := by rw [hhc,mul_one]
  have ho := congrArg Complex.re he
  rw [ellipse_orthogonal d f hd hf] at ho
  simp [Complex.mul_re,Complex.conj_re,Complex.conj_im] at ho
  have ho' : x*u+y*v=0 := by
    dsimp [x,y,u,v]
    simp [Complex.mul_re,Complex.mul_im]
    nlinarith [ho]
  have habs : |x| * |u|=|y| * |v| := by
    rw [← abs_mul,← abs_mul]
    rw [show x*u= -(y*v) by linarith [ho'],abs_neg]
  have hN1 : Complex.normSq (ellipseX d f*h)=Complex.normSq (ellipseX d f) := by
    rw [Complex.normSq_mul,hh,mul_one]
  have hN2 : Complex.normSq (ellipseY d f*h)=Complex.normSq (ellipseY d f) := by
    rw [Complex.normSq_mul,hh,mul_one]
  have hL : axisL d f=4*(x^2+y^2) := by
    unfold axisL
    rw [← hN1]
    simp [Complex.normSq_apply,pow_two,x,y]
  have hK : axisK d f=4*(u^2+v^2) := by
    unfold axisK
    rw [← hN2]
    simp [Complex.normSq_apply,pow_two,u,v]
  change (k* |2*x| + m * |2*u|)^2≤k^2*axisL d f+m^2*axisK d f
  rw [abs_mul,abs_mul,show |(2:ℝ)|=2 by norm_num]
  calc
    _ = 4*(k^2* |x| ^2+m^2* |u| ^2+2*k*m*(|x| * |u|)) := by ring
    _ = 4*(k^2*x^2+m^2*u^2+2*k*m*(|y| * |v|)) := by rw [sq_abs,sq_abs,habs]
    _ ≤ 4*(k^2*(x^2+y^2)+m^2*(u^2+v^2)) := by
      have hy : (k* |y|)^2=k^2*y^2 := by rw [mul_pow,sq_abs]
      have hv : (m* |v|)^2=m^2*v^2 := by rw [mul_pow,sq_abs]
      nlinarith [sq_nonneg (k* |y|-m* |v|)]
    _ = _ := by rw [hL,hK]; ring

/-- The literal centered relative mean obeys the exact weighted ellipse
support, with physical covariance axes. -/
theorem actual_ellipse_support_sq (U V : Incident) (k m : ℝ) :
    (k* |(centeredRelative U V).re| + m * |(centeredRelative U V).im|)^2 ≤
      k^2*axisL (covMode U) (covMode V)+m^2*axisK (covMode U) (covMode V) := by
  rw [centered_relative_ellipse]
  exact ellipse_weighted_support_sq _ _ _ (covMode_unit U) (covMode_unit V)
    (relMode_unit U V) k m

/-- The exact four-dimensional intercept mean norm square is four,
as forced by the two actual incident mean-plane norm gates. -/
theorem actual_intercept_mean_norm (U V : Incident) :
    (rawM U V).re^2+(mean (fun i => (relative U V i).imI))^2+
      (mean (fun i => (relative U V i).imJ))^2+(rawM U V).im^2=4 := by
  let a := mean U.x
  let b := mean U.y
  let c := mean V.x
  let e := mean V.y
  have ⟨htU,hsU⟩ := actual_mean_gates U
  have ⟨htV,hsV⟩ := actual_mean_gates V
  have hU : a^2+b^2+U.t^2+U.s^2=2 := by dsimp [a,b]; linarith
  have hV : c^2+e^2+V.t^2+V.s^2=2 := by dsimp [c,e]; linarith
  rw [relative_mean_imI,relative_mean_imJ]
  have hm : rawM U V=(⟨U.t,-U.s⟩ : ℂ)*(⟨V.t,V.s⟩ : ℂ)+
    (⟨a,-b⟩ : ℂ)*(⟨c,e⟩ : ℂ) := by
    rfl
  rw [hm]
  change ((⟨U.t,-U.s⟩ : ℂ)*(⟨V.t,V.s⟩ : ℂ)+
    (⟨a,-b⟩ : ℂ)*(⟨c,e⟩ : ℂ)).re^2+(-V.t*a+V.s*b+U.t*c-U.s*e)^2+
    (V.s*a+V.t*b-U.s*c-U.t*e)^2+
    ((⟨U.t,-U.s⟩ : ℂ)*(⟨V.t,V.s⟩ : ℂ)+(⟨a,-b⟩ : ℂ)*(⟨c,e⟩ : ℂ)).im^2=4
  simp [Complex.mul_re,Complex.mul_im]
  calc
    _ = (a^2+b^2+U.t^2+U.s^2)*(c^2+e^2+V.t^2+V.s^2) := by ring
    _ = _ := by rw [hU,hV]; norm_num

end D5.S3.Quantum.FourierCircuit.KramersRelativeMeanEllipse


open scoped ComplexConjugate
namespace D5.S3.Quantum.FourierCircuit.KramersRelativeMeanEllipse
open D5.S3.Quantum.FourierCircuit.KramersAffineYObstruction
open D5.S3.Quantum.FourierCircuit.KramersNearMaximalMean

private theorem plane_eq (U V : Incident) :
    relAF U V=rawM U V+centeredRelative U V := by
  exact actual_relative_mean_plane U V

/-- Universal weighted support restriction forced by both actual
relative mean gates, with no small-mean or equal-offset assumption. -/
theorem actual_mean_weighted_support (U V : Incident)
    (hA : (mean (fun i => (relative U V i).re))^2+
      (mean (fun i => (relative U V i).imI))^2=6)
    (hF : (mean (fun i => (relative U V i).imJ))^2+
      (mean (fun i => (relative U V i).imK))^2=6)
    (k m : ℝ) (hk : 0≤k) (hm : 0≤m) :
    Real.sqrt 6*(k+m)≤2*Real.sqrt (k^2+m^2)+
      Real.sqrt (k^2*axisL (covMode U) (covMode V)+
                 m^2*axisK (covMode U) (covMode V)) := by
  let A := mean (fun i => (relative U V i).re)
  let B := mean (fun i => (relative U V i).imI)
  let D := mean (fun i => (relative U V i).imJ)
  let F := mean (fun i => (relative U V i).imK)
  let M := rawM U V
  let R := centeredRelative U V
  let ma := ‖(⟨M.re,B⟩ : ℂ)‖
  let mf := ‖(⟨M.im,D⟩ : ℂ)‖
  have ha : ‖(⟨A,B⟩ : ℂ)‖=Real.sqrt 6 := by
    rw [Complex.norm_def]
    congr 1
    simpa [A,B,Complex.normSq_apply,pow_two] using hA
  have hf : ‖(⟨F,D⟩ : ℂ)‖=Real.sqrt 6 := by
    rw [Complex.norm_def]
    congr 1
    simpa [F,D,Complex.normSq_apply,pow_two,add_comm] using hF
  have he := plane_eq U V
  have hrA : A=M.re+R.re := by exact congrArg Complex.re he
  have hrF : F=M.im+R.im := by exact congrArg Complex.im he
  have hea : (⟨A,B⟩ : ℂ)=(⟨M.re,B⟩ : ℂ)+(R.re:ℂ) := by
    apply Complex.ext
    · exact hrA
    · simp
  have hef : (⟨F,D⟩ : ℂ)=(⟨M.im,D⟩ : ℂ)+(R.im:ℂ) := by
    apply Complex.ext
    · exact hrF
    · simp
  have hta := norm_add_le (⟨M.re,B⟩ : ℂ) (R.re:ℂ)
  rw [← hea,ha,Complex.norm_real,Real.norm_eq_abs] at hta
  change Real.sqrt 6≤ma+|R.re| at hta
  have htf := norm_add_le (⟨M.im,D⟩ : ℂ) (R.im:ℂ)
  rw [← hef,hf,Complex.norm_real,Real.norm_eq_abs] at htf
  change Real.sqrt 6≤mf+|R.im| at htf
  have hma : 0≤ma := norm_nonneg _
  have hmf : 0≤mf := norm_nonneg _
  have hsum : ma^2+mf^2=4 := by
    dsimp [ma,mf]
    rw [Complex.sq_norm,Complex.sq_norm]
    have ht := actual_intercept_mean_norm U V
    change M.re^2+B^2+D^2+M.im^2=4 at ht
    simp [Complex.normSq_apply,← pow_two]
    linarith
  have hM : k*ma+m*mf≤2*Real.sqrt (k^2+m^2) := by
    have hnon : 0≤k^2+m^2 := by positivity
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt hnon]
    have hca : (k*ma+m*mf)^2≤(k^2+m^2)*(ma^2+mf^2) := by
      nlinarith [sq_nonneg (k*mf-m*ma)]
    rw [hsum] at hca
    nlinarith
  have hL : 0≤axisL (covMode U) (covMode V) :=
    mul_nonneg (by norm_num) (Complex.normSq_nonneg _)
  have hK : 0≤axisK (covMode U) (covMode V) :=
    mul_nonneg (by norm_num) (Complex.normSq_nonneg _)
  have hR : k*|R.re| + m*|R.im|≤Real.sqrt (k^2*axisL (covMode U) (covMode V)+
       m^2*axisK (covMode U) (covMode V)) := by
    apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (by positivity)]
    exact actual_ellipse_support_sq U V k m
  have hwa := mul_le_mul_of_nonneg_left hta hk
  have hwf := mul_le_mul_of_nonneg_left htf hm
  linarith

end D5.S3.Quantum.FourierCircuit.KramersRelativeMeanEllipse


open scoped ComplexConjugate
namespace D5.S3.Quantum.FourierCircuit.KramersRelativeMeanEllipse
open D5.S3.Quantum.FourierCircuit.KramersAffineYObstruction
open D5.S3.Quantum.FourierCircuit.KramersNearMaximalMean

theorem axisL_le_sixteen (d f : ℂ) (hd : Complex.normSq d=1)
    (hf : Complex.normSq f=1) : axisL d f≤16 := by
  have h := norm_add_le (1:ℂ) (conj d*f)
  have dd : ‖d‖=1 := by rw [Complex.norm_def,hd]; norm_num
  have ff : ‖f‖=1 := by rw [Complex.norm_def,hf]; norm_num
  rw [Complex.norm_mul,Complex.norm_conj,dd,ff,mul_one] at h
  have h1 : ‖(1:ℂ)‖=1 := by rw [Complex.norm_def]; norm_num
  rw [h1] at h
  norm_num at h
  have h' : ‖ellipseX d f‖≤2 := by simpa [ellipseX] using h
  have hs : ‖ellipseX d f‖^2≤(2:ℝ)^2 :=
    (sq_le_sq₀ (norm_nonneg _) (by norm_num)).2 h'
  rw [Complex.sq_norm] at hs
  unfold axisL
  linarith

theorem axisK_le_sixteen (d f : ℂ) (hd : Complex.normSq d=1)
    (hf : Complex.normSq f=1) : axisK d f≤16 := by
  have h := norm_sub_le f (conj d)
  have dd : ‖d‖=1 := by rw [Complex.norm_def,hd]; norm_num
  have ff : ‖f‖=1 := by rw [Complex.norm_def,hf]; norm_num
  rw [Complex.norm_conj,dd,ff] at h
  norm_num at h
  have h' : ‖ellipseY d f‖≤2 := by simpa [ellipseY] using h
  have hs : ‖ellipseY d f‖^2≤(2:ℝ)^2 :=
    (sq_le_sq₀ (norm_nonneg _) (by norm_num)).2 h'
  rw [Complex.sq_norm] at hs
  unfold axisK
  linarith

/-- Fixed weight ratio 10:1 provides a strict lower bound on one
semiaxis, using only the universal upper bound on the other. -/
theorem weighted_axis_lower (L K : ℝ) (hL : 0≤L) (hK : 0≤K)
    (h16 : K≤16)
    (hs : 11*Real.sqrt 6≤2*Real.sqrt 101+Real.sqrt (100*L+K)) :
    3/10<L := by
  have hs6 : (Real.sqrt 6)^2=6 := Real.sq_sqrt (by norm_num)
  have hs101 : (Real.sqrt 101)^2=101 := Real.sq_sqrt (by norm_num)
  have hp : 0≤11*Real.sqrt 6-2*Real.sqrt 101 := by
    apply sub_nonneg.mpr
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,mul_pow,hs6,hs101]
    norm_num
  have hsq : (11*Real.sqrt 6-2*Real.sqrt 101)^2≤100*L+K := by
    have h := (sq_le_sq₀ hp (Real.sqrt_nonneg _)).mpr (by linarith :
      11*Real.sqrt 6-2*Real.sqrt 101≤Real.sqrt (100*L+K))
    rw [Real.sq_sqrt (by positivity)] at h
    exact h
  have hprod : Real.sqrt 6*Real.sqrt 101=Real.sqrt 606 := by
    rw [← Real.sqrt_mul (by norm_num : (0:ℝ)≤6)]
    norm_num
  have hs606 : (Real.sqrt 606)^2=606 := Real.sq_sqrt (by norm_num)
  have h606 : Real.sqrt 606<271/11 := by
    apply (sq_lt_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp
    rw [hs606]
    norm_num
  have he : (11*Real.sqrt 6-2*Real.sqrt 101)^2=1130-44*Real.sqrt 606 := by
    nlinarith [hs6,hs101,hprod]
  rw [he] at hsq
  linarith

/-- Both actual ellipse semiaxes squared are strictly larger than 3/10
if the two relative mean gates hold. All degenerate axes are excluded. -/
theorem actual_axes_strict_lower (U V : Incident)
    (hA : (mean (fun i => (relative U V i).re))^2+
      (mean (fun i => (relative U V i).imI))^2=6)
    (hF : (mean (fun i => (relative U V i).imJ))^2+
      (mean (fun i => (relative U V i).imK))^2=6) :
    3/10<axisL (covMode U) (covMode V) ∧
    3/10<axisK (covMode U) (covMode V) := by
  let L := axisL (covMode U) (covMode V)
  let K := axisK (covMode U) (covMode V)
  have hL : 0≤L := mul_nonneg (by norm_num) (Complex.normSq_nonneg _)
  have hK : 0≤K := mul_nonneg (by norm_num) (Complex.normSq_nonneg _)
  have h16L : L≤16 := axisL_le_sixteen _ _ (covMode_unit U) (covMode_unit V)
  have h16K : K≤16 := axisK_le_sixteen _ _ (covMode_unit U) (covMode_unit V)
  have hsL := actual_mean_weighted_support U V hA hF 10 1 (by norm_num) (by norm_num)
  have hsK := actual_mean_weighted_support U V hA hF 1 10 (by norm_num) (by norm_num)
  have heL : 11*Real.sqrt 6≤2*Real.sqrt 101+Real.sqrt (100*L+K) := by
    norm_num at hsL
    change Real.sqrt 6*11≤2*Real.sqrt 101+Real.sqrt (100*L+K) at hsL
    simpa [mul_comm] using hsL
  have heK : 11*Real.sqrt 6≤2*Real.sqrt 101+Real.sqrt (100*K+L) := by
    norm_num at hsK
    change Real.sqrt 6*11≤2*Real.sqrt 101+Real.sqrt (L+100*K) at hsK
    simpa [mul_comm,add_comm] using hsK
  exact ⟨weighted_axis_lower L K hL hK h16K heL,
    weighted_axis_lower K L hK hL h16L heK⟩

/-- No opposite-handed actual mean-gate solution lies in the explicit
positive-width band around equal absolute covariances. -/
theorem actual_opposite_handed_covariance_gap (U V : Incident)
    (hA : (mean (fun i => (relative U V i).re))^2+
      (mean (fun i => (relative U V i).imI))^2=6)
    (hF : (mean (fun i => (relative U V i).imJ))^2+
      (mean (fun i => (relative U V i).imK))^2=6)
    (hopp : (covMode U).im*(covMode V).im≤0) :
    3/40 < (|(covMode U).re| - |(covMode V).re|)^2+
      (|(covMode U).im| - |(covMode V).im|)^2 := by
  let C := (covMode U).re
  let S := (covMode U).im
  let E := (covMode V).re
  let T := (covMode V).im
  have hd : C^2+S^2=1 := by
    simpa [C,S,Complex.normSq_apply,pow_two] using covMode_unit U
  have hf : E^2+T^2=1 := by
    simpa [E,T,Complex.normSq_apply,pow_two] using covMode_unit V
  have ho : |S| * |T|=-(S*T) := by
    rw [← abs_mul,abs_of_nonpos]
    exact hopp
  have ⟨hl,hk⟩ := actual_axes_strict_lower U V hA hF
  rw [axisL_formula _ _ (covMode_unit U) (covMode_unit V)] at hl
  rw [axisK_formula _ _ (covMode_unit U) (covMode_unit V)] at hk
  change 3/10<8*(1+C*E+S*T) at hl
  change 3/10<8*(1-C*E+S*T) at hk
  change 3/40 < (|C| - |E|)^2+(|S| - |T|)^2
  have he : 4*((|C| - |E|)^2+(|S| - |T|)^2)=8*(1 - |C| * |E|+S*T) := by
    nlinarith [sq_abs C,sq_abs E,sq_abs S,sq_abs T,ho]
  rcases le_total 0 (C*E) with h|h
  · rw [← abs_mul,abs_of_nonneg h] at he
    linarith
  · rw [← abs_mul,abs_of_nonpos h] at he
    linarith

end D5.S3.Quantum.FourierCircuit.KramersRelativeMeanEllipse


open scoped ComplexConjugate
namespace D5.S3.Quantum.FourierCircuit.KramersRelativeMeanEllipse
open D5.S3.Quantum.FourierCircuit.KramersAffineYObstruction
open D5.S3.Quantum.FourierCircuit.KramersNearMaximalMean

/-- Orthogonal nonzero complex coefficient directions recover the
entire real two-dimensional phase, without a continuous parameter. -/
theorem orthogonal_phase_inverse (X Y h : ℂ)
    (ho : (X*conj Y).re=0)
    (hX : Complex.normSq X≠0) (hY : Complex.normSq Y≠0) :
    h=(((X*h).re/Complex.normSq X : ℝ):ℂ)*conj X+
      (((Y*h).re/Complex.normSq Y : ℝ):ℂ)*conj Y := by
  have hx : X.re^2+X.im^2≠0 := by simpa [Complex.normSq_apply,pow_two] using hX
  have hy : Y.re^2+Y.im^2≠0 := by simpa [Complex.normSq_apply,pow_two] using hY
  have he : X.re*Y.re+X.im*Y.im=0 := by
    simpa [Complex.mul_re,Complex.conj_re,Complex.conj_im] using ho
  apply Complex.ext
  · change h.re = ((X.re*h.re-X.im*h.im)/(X.re*X.re+X.im*X.im))*X.re -
      0 * (-X.im) + (((Y.re*h.re-Y.im*h.im)/(Y.re*Y.re+Y.im*Y.im))*Y.re-0*(-Y.im))
    simp only [zero_mul,sub_zero,← pow_two]
    field_simp [hx,hy]
    linear_combination ((X.im*Y.im-X.re*Y.re)*h.re+
      (X.im*Y.re+X.re*Y.im)*h.im)*he
  · change h.im = ((X.re*h.re-X.im*h.im)/(X.re*X.re+X.im*X.im))*(-X.im)+
      0*X.re+(((Y.re*h.re-Y.im*h.im)/(Y.re*Y.re+Y.im*Y.im))*(-Y.im)+0*Y.re)
    simp only [zero_mul,add_zero,← pow_two]
    field_simp [hx,hy]
    linear_combination ((X.re*Y.re-X.im*Y.im)*h.im+
      (X.im*Y.re+X.re*Y.im)*h.re)*he

/-- Orthogonal coefficient coordinates of a unit complex phase lie
on the exact axis-aligned ellipse. -/
theorem orthogonal_phase_conic (X Y h : ℂ)
    (ho : (X*conj Y).re=0)
    (hX : Complex.normSq X≠0) (hY : Complex.normSq Y≠0)
    (hh : Complex.normSq h=1) :
    (X*h).re^2/Complex.normSq X+(Y*h).re^2/Complex.normSq Y=1 := by
  have hx : X.re^2+X.im^2≠0 := by simpa [Complex.normSq_apply,pow_two] using hX
  have hy : Y.re^2+Y.im^2≠0 := by simpa [Complex.normSq_apply,pow_two] using hY
  have he : X.re*Y.re+X.im*Y.im=0 := by
    simpa [Complex.mul_re,Complex.conj_re,Complex.conj_im] using ho
  have hu : h.re^2+h.im^2=1 := by simpa [Complex.normSq_apply,pow_two] using hh
  simp [Complex.mul_re,Complex.normSq_apply,← pow_two]
  field_simp [hx,hy]
  linear_combination
    ((X.re*Y.re-X.im*Y.im)*(h.re^2-h.im^2)-
      2*(X.im*Y.re+X.re*Y.im)*h.re*h.im)*he+
    (X.re^2+X.im^2)*(Y.re^2+Y.im^2)*hu

/-- In particular actual mean-gate realizations lie on a strictly
nondegenerate ellipse with the exact semiaxes. -/
theorem actual_relative_ellipse_conic (U V : Incident)
    (hA : (mean (fun i => (relative U V i).re))^2+
      (mean (fun i => (relative U V i).imI))^2=6)
    (hF : (mean (fun i => (relative U V i).imJ))^2+
      (mean (fun i => (relative U V i).imK))^2=6) :
    (centeredRelative U V).re^2/axisL (covMode U) (covMode V)+
      (centeredRelative U V).im^2/axisK (covMode U) (covMode V)=1 := by
  have ⟨hl,hk⟩ := actual_axes_strict_lower U V hA hF
  have hX : Complex.normSq (ellipseX (covMode U) (covMode V))≠0 := by
    unfold axisL at hl
    linarith
  have hY : Complex.normSq (ellipseY (covMode U) (covMode V))≠0 := by
    unfold axisK at hk
    linarith
  have h := orthogonal_phase_conic (ellipseX (covMode U) (covMode V))
    (ellipseY (covMode U) (covMode V)) (relMode U V)
    (ellipse_orthogonal _ _ (covMode_unit U) (covMode_unit V)) hX hY (relMode_unit U V)
  rw [centered_relative_ellipse]
  change (2*(ellipseX (covMode U) (covMode V)*relMode U V).re)^2/
    (4*Complex.normSq (ellipseX (covMode U) (covMode V)))+
    (2*(ellipseY (covMode U) (covMode V)*relMode U V).re)^2/
    (4*Complex.normSq (ellipseY (covMode U) (covMode V)))=1
  convert h using 1
  field_simp [hX,hY]
  ring

/-- Exact actual phase recovery from the two centered relative mean
coordinates, without a freely chosen comparison phase. -/
theorem actual_relative_phase_inverse (U V : Incident)
    (hA : (mean (fun i => (relative U V i).re))^2+
      (mean (fun i => (relative U V i).imI))^2=6)
    (hF : (mean (fun i => (relative U V i).imJ))^2+
      (mean (fun i => (relative U V i).imK))^2=6) :
    relMode U V=
      (((centeredRelative U V).re/
        (2*Complex.normSq (ellipseX (covMode U) (covMode V))):ℝ):ℂ)*
        conj (ellipseX (covMode U) (covMode V))+
      (((centeredRelative U V).im/
        (2*Complex.normSq (ellipseY (covMode U) (covMode V))):ℝ):ℂ)*
        conj (ellipseY (covMode U) (covMode V)) := by
  have ⟨hl,hk⟩ := actual_axes_strict_lower U V hA hF
  have hX : Complex.normSq (ellipseX (covMode U) (covMode V))≠0 := by
    unfold axisL at hl
    linarith
  have hY : Complex.normSq (ellipseY (covMode U) (covMode V))≠0 := by
    unfold axisK at hk
    linarith
  have h := orthogonal_phase_inverse (ellipseX (covMode U) (covMode V))
    (ellipseY (covMode U) (covMode V)) (relMode U V)
    (ellipse_orthogonal _ _ (covMode_unit U) (covMode_unit V)) hX hY
  rw [centered_relative_ellipse]
  change _ = (((2*(ellipseX (covMode U) (covMode V)*relMode U V).re)/
    (2*Complex.normSq (ellipseX (covMode U) (covMode V))):ℝ):ℂ)*
        conj (ellipseX (covMode U) (covMode V))+
      (((2*(ellipseY (covMode U) (covMode V)*relMode U V).re)/
        (2*Complex.normSq (ellipseY (covMode U) (covMode V))):ℝ):ℂ)*
        conj (ellipseY (covMode U) (covMode V))
  rw [mul_div_mul_left _ _ (by norm_num : (2:ℝ)≠0),
      mul_div_mul_left _ _ (by norm_num : (2:ℝ)≠0)]
  exact h

end D5.S3.Quantum.FourierCircuit.KramersRelativeMeanEllipse


open scoped ComplexConjugate
namespace D5.S3.Quantum.FourierCircuit.KramersRelativeMeanEllipse
open D5.S3.Quantum.FourierCircuit.KramersAffineYObstruction
open D5.S3.Quantum.FourierCircuit.KramersNearMaximalMean

private theorem mode_const_local (a : ℝ) : mode (fun _ => a)=0 := by
  apply Complex.ext <;> simp [mode]
  ring
private theorem mode_add_local (x y : Fin 3→ℝ) :
    mode (fun i => x i+y i)=mode x+mode y := by
  apply Complex.ext <;> simp [mode] <;> ring
private theorem mode_square_local (x : Fin 3→ℝ) :
    mode (fun i => x i^2)=2*(mean x:ℂ)*mode x+conj ((mode x)^2) := by
  have hs : (Real.sqrt 3)^2=(3:ℝ) := Real.sq_sqrt (by norm_num)
  apply Complex.ext
  · simp [mode,mean,pow_two,Complex.mul_re,Complex.mul_im,
      Complex.conj_re,Complex.conj_im]
    linear_combination (x 1-x 2)^2/36*hs
  · simp [mode,mean,pow_two,Complex.mul_re,Complex.mul_im,
      Complex.conj_re,Complex.conj_im]
    ring

/-- The actual protected row-norm harmonic, restated as a public
supplier for the phase elimination. -/
theorem actual_incident_harmonic (U : Incident) :
    2*(mean U.x:ℂ)*mode U.x+2*(mean U.y:ℂ)*mode U.y+
      conj ((mode U.x)^2+(mode U.y)^2)=0 := by
  have hfun : (fun i => U.x i^2+U.y i^2)=(fun _ => 6-U.s^2-U.t^2) := by
    funext i
    have h := U.row_norm i
    simp [scaledRow,Quaternion.normSq_def'] at h
    nlinarith
  have h := congrArg mode hfun
  rw [mode_const_local,mode_add_local,mode_square_local,mode_square_local] at h
  simp only [map_add]
  linear_combination h

/-- Cubic phase forced by the actual incident harmonic, with no
division by covariance and no phase-choice convention. -/
theorem actual_incident_phase_cube (U : Incident) :
    ((mean U.x:ℂ)+(mean U.y:ℂ)*covMode U)*(mode U.x)^3 =
      -(covariance U:ℂ)*conj (covMode U) := by
  let p := mode U.x
  let q := mode U.y
  let d := covMode U
  let a := mean U.x
  let b := mean U.y
  let C := covariance U
  have hp : Complex.normSq p=1 := (actual_mode_gates U).1
  have hd : Complex.normSq d=1 := covMode_unit U
  have hpc : p*conj p=1 := by rw [Complex.mul_conj,hp]; norm_num
  have hdc : d*conj d=1 := by rw [Complex.mul_conj,hd]; norm_num
  have hq : q=p*d := by symm; exact unit_mul_cov p q hp
  have hH := actual_incident_harmonic U
  change 2*(a:ℂ)*p+2*(b:ℂ)*q+conj (p^2+q^2)=0 at hH
  rw [hq] at hH
  simp only [map_add,map_pow,map_mul] at hH
  have hH' : 2*((a:ℂ)+(b:ℂ)*d)*p^3+1+(conj d)^2=0 := by
    linear_combination p^2*hH-(p*conj p+1)*(1+(conj d)^2)*hpc
  have hs : (2*(C:ℂ))=d+conj d := by
    change (2*((d.re:ℝ):ℂ))=d+conj d
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
    ring
  have hsum : 1+(conj d)^2=2*(C:ℂ)*conj d := by
    rw [hs]
    linear_combination -hdc
  change ((a:ℂ)+(b:ℂ)*d)*p^3=-(C:ℂ)*conj d
  linear_combination hH'/2-hsum/2

/-- Division-free cubic constraint on the actual recovered relative
phase. It is necessary independently of the relative mean gates. -/
theorem actual_relative_phase_cube (U V : Incident) :
    (covariance U:ℂ)*((mean V.x:ℂ)+(mean V.y:ℂ)*covMode V)*(relMode U V)^3 =
    (covariance V:ℂ)*covMode U*conj (covMode V)*
      ((mean U.x:ℂ)+(mean U.y:ℂ)*covMode U) := by
  let p := mode U.x
  let r := mode V.x
  let d := covMode U
  let f := covMode V
  let a : ℂ := (mean U.x:ℂ)+(mean U.y:ℂ)*d
  let b : ℂ := (mean V.x:ℂ)+(mean V.y:ℂ)*f
  let C : ℂ := covariance U
  let E : ℂ := covariance V
  have hp := (actual_mode_gates U).1
  have hpc : p*conj p=1 := by rw [Complex.mul_conj,hp]; norm_num
  have hdc : d*conj d=1 := by rw [Complex.mul_conj,covMode_unit U]; norm_num
  have h1 := actual_incident_phase_cube U
  have h2 := actual_incident_phase_cube V
  change a*p^3= -C*conj d at h1
  change b*r^3= -E*conj f at h2
  have he : p^3*(conj p)^3=1 := by rw [← mul_pow,hpc]; norm_num
  have ha : a= -C*conj d*(conj p)^3 := by
    calc
      a = (a*p^3)*(conj p)^3 := by rw [mul_assoc,he,mul_one]
      _ = _ := by rw [h1]
  change C*b*(conj p*r)^3=E*d*conj f*a
  rw [mul_pow,ha]
  calc
    _ = C*(conj p)^3*(b*r^3) := by ring
    _ = C*(conj p)^3*(-E*conj f) := by rw [h2]
    _ = E*(d*conj d)*conj f*(-C)*(conj p)^3 := by rw [hdc]; ring
    _ = _ := by ring

end D5.S3.Quantum.FourierCircuit.KramersRelativeMeanEllipse


open scoped ComplexConjugate
namespace D5.S3.Quantum.FourierCircuit.KramersRelativeMeanEllipse
open D5.S3.Quantum.FourierCircuit.KramersAffineYObstruction
open D5.S3.Quantum.FourierCircuit.KramersNearMaximalMean

/-- Explicit mean-corner phase candidate, evaluated only from the
incident mean/intercept data, covariance shape and chosen relative
real and fourth-coordinate means. -/
def meanPhaseCandidate (U V : Incident) (A F : ℝ) : ℂ :=
    (((A-(rawM U V).re)/(2*Complex.normSq (ellipseX (covMode U) (covMode V))):ℝ):ℂ)*
        conj (ellipseX (covMode U) (covMode V))+
    (((F-(rawM U V).im)/(2*Complex.normSq (ellipseY (covMode U) (covMode V))):ℝ):ℂ)*
        conj (ellipseY (covMode U) (covMode V))

/-- Actual mean gates pin one literal candidate; this candidate obeys
the exact division-free incident phase cube equation. -/
theorem actual_mean_phase_candidate_cube (U V : Incident)
    (hA : (mean (fun i => (relative U V i).re))^2+
      (mean (fun i => (relative U V i).imI))^2=6)
    (hF : (mean (fun i => (relative U V i).imJ))^2+
      (mean (fun i => (relative U V i).imK))^2=6) :
    let H := meanPhaseCandidate U V (mean (fun i => (relative U V i).re))
      (mean (fun i => (relative U V i).imK))
    relMode U V=H ∧
      (covariance U:ℂ)*((mean V.x:ℂ)+(mean V.y:ℂ)*covMode V)*H^3 =
        (covariance V:ℂ)*covMode U*conj (covMode V)*
          ((mean U.x:ℂ)+(mean U.y:ℂ)*covMode U) := by
  let A := mean (fun i => (relative U V i).re)
  let F := mean (fun i => (relative U V i).imK)
  let M := rawM U V
  let R := centeredRelative U V
  have he := plane_eq U V
  have hrA : R.re=A-M.re := by
    have hh : A=M.re+R.re := congrArg Complex.re he
    linarith
  have hrF : R.im=F-M.im := by
    have hh : F=M.im+R.im := congrArg Complex.im he
    linarith
  have h := actual_relative_phase_inverse U V hA hF
  change relMode U V =
      ((R.re/(2*Complex.normSq (ellipseX (covMode U) (covMode V))):ℝ):ℂ)*
        conj (ellipseX (covMode U) (covMode V))+
      ((R.im/(2*Complex.normSq (ellipseY (covMode U) (covMode V))):ℝ):ℂ)*
        conj (ellipseY (covMode U) (covMode V)) at h
  rw [hrA,hrF] at h
  change relMode U V=meanPhaseCandidate U V A F at h
  exact ⟨h,by rw [← h]; exact actual_relative_phase_cube U V⟩

private theorem sign_of_square_gate (x y : ℝ) (h : x^2+y^2=6) :
    x=Real.sqrt (6-y^2) ∨ x= -Real.sqrt (6-y^2) := by
  have hn : 0≤6-y^2 := by nlinarith
  have hs := Real.sq_sqrt hn
  rcases le_total 0 x with hx|hx
  · left
    exact (sq_eq_sq₀ hx (Real.sqrt_nonneg _)).mp (by linarith)
  · right
    have hh : -x=Real.sqrt (6-y^2) :=
      (sq_eq_sq₀ (neg_nonneg.mpr hx) (Real.sqrt_nonneg _)).mp (by nlinarith)
    linarith

/-- At fixed normalized incident mean, intercept and covariance
parameters, the actual relative phase lies in the four explicit
signed-corner candidate values. Each surviving phase must additionally
satisfy the exact actual relative cubic. -/
theorem actual_mean_four_phase_candidates (U V : Incident)
    (hA : (mean (fun i => (relative U V i).re))^2+
      (mean (fun i => (relative U V i).imI))^2=6)
    (hF : (mean (fun i => (relative U V i).imJ))^2+
      (mean (fun i => (relative U V i).imK))^2=6) :
    let A0 := Real.sqrt (6-(mean (fun i => (relative U V i).imI))^2)
    let F0 := Real.sqrt (6-(mean (fun i => (relative U V i).imJ))^2)
    (relMode U V=meanPhaseCandidate U V A0 F0) ∨
    (relMode U V=meanPhaseCandidate U V A0 (-F0)) ∨
    (relMode U V=meanPhaseCandidate U V (-A0) F0) ∨
    (relMode U V=meanPhaseCandidate U V (-A0) (-F0)) := by
  have ha := sign_of_square_gate _ _ hA
  have hf := sign_of_square_gate
    (mean (fun i => (relative U V i).imK))
    (mean (fun i => (relative U V i).imJ)) (by linarith [hF])
  have h := (actual_mean_phase_candidate_cube U V hA hF).1
  dsimp only
  rcases ha with ha|ha <;> rcases hf with hf|hf <;> rw [ha,hf] at h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

end D5.S3.Quantum.FourierCircuit.KramersRelativeMeanEllipse
