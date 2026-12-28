/- GID: D5/S3/Quantum/FourierCircuit/KramersCapRadicalChart
   generality: I
   mirror-B: D5/B/S3/Quantum/FourierCircuit/KramersCapRadicalChart
   mirror-E: none(waiver:actual-cap-radical-coverage)
   anchors: []
   utility: none
   digest: Actual near-real covariance direct mean radical and cubic quadrant. -/
import D5.S3.Quantum.FourierCircuit.KramersNearMaximalMean
set_option autoImplicit false
noncomputable section
namespace D5.S3.Quantum.FourierCircuit.KramersCapRadicalChart
open D5.S3.Quantum.FourierCircuit.KramersAffineYObstruction
open D5.S3.Quantum.FourierCircuit.KramersNearMaximalMean
theorem cap_radical_positive (a b k σ : ℝ)
    (hk : (63:ℝ)/65≤k) (hk1 : k≤1)
    (ha : |a|≤1) (hσ : σ^2=1) (hmean : 0≤a+σ*b)
    (hcov : a^2+b^2+2*σ*k*a*b=k^2) :
    σ*b= -k*a+Real.sqrt (k^2-(1-k^2)*a^2) := by
  let u:=σ*b+k*a
  have ha2 : a^2≤1 := by
    obtain ⟨h1,h2⟩:=abs_le.mp ha
    nlinarith only [mul_nonneg (show 0≤1-a by linarith) (show 0≤1+a by linarith)]
  have hk2 : k^2≤1 := by nlinarith only [mul_nonneg (show 0≤1-k by linarith) (show 0≤1+k by linarith)]
  have hklo : ((63:ℝ)/65)^2≤k^2 := by nlinarith only [mul_nonneg (show 0≤k-63/65 by linarith) (show 0≤k+63/65 by linarith)]
  have hu : u^2=k^2-(1-k^2)*a^2 := by
    dsimp [u]
    linear_combination hcov+b^2*hσ
  have hrad : 2*k^2-1≤u^2 := by
    rw [hu]
    nlinarith only [mul_nonneg (show 0≤1-k^2 by linarith) (show 0≤1-a^2 by linarith)]
  have hlarge : (1-k)^2<2*k^2-1 := by
    nlinarith only [hk,hklo]
  have hu0 : 0≤u := by
    by_contra! hn
    have hmean' : -u≤(1-k)*a := by dsimp [u]; linarith
    have ha1 : a≤1 := (abs_le.mp ha).2
    have hbound : -u≤1-k := hmean'.trans (by
      simpa using mul_le_mul_of_nonneg_left ha1 (show 0≤1-k by linarith))
    have hsq : u^2≤(1-k)^2 := by
      nlinarith only [mul_nonneg (show 0≤1-k+u by linarith) (show 0≤1-k-u by linarith)]
    linarith
  have hs : Real.sqrt (k^2-(1-k^2)*a^2)=u := by rw [←hu,Real.sqrt_sq_eq_abs,abs_of_nonneg hu0]
  rw [hs]
  dsimp [u]
  ring

/-- Direct cap coverage for the actual physical Incident mean equation. -/
theorem actual_cap_radical (U : Incident) (k σ : ℝ)
    (hk : (63:ℝ)/65≤k) (hk1 : k≤1) (hσ : σ^2=1)
    (hC : covariance U=σ*k) (hmean : 0≤mean U.x+σ*mean U.y) :
    σ*mean U.y= -k*mean U.x+Real.sqrt (k^2-(1-k^2)*(mean U.x)^2) := by
  have hm:=(actual_mean_gates U).1
  have ha : |mean U.x|≤1 := by
    apply abs_le.mpr
    constructor <;> nlinarith only [hm,sq_nonneg U.t]
  have hh:=actual_mean_covariance U
  rw [hC] at hh
  apply cap_radical_positive _ _ _ _ hk hk1 ha hσ hmean
  linear_combination hh+k^2*hσ

open Complex
theorem cap_lambda_components (a k r S σ δ : ℝ)
    (hk : k≠0) (hσ : σ^2=1) (hS : k^2+S^2=1) :
    let b:=σ*(-k*a+δ*r)
    let d : ℂ := ⟨σ*k,S⟩
    let lam:=-(d*((a:ℂ)+(b:ℂ)*d))/((σ*k:ℝ):ℂ)
    lam.re= -2*(1-k^2)*a-δ*(2*k^2-1)*r/k ∧
    lam.im= -σ*S/k*((1-2*k^2)*a+2*δ*k*r) := by
  let b:=σ*(-k*a+δ*r)
  have hs0 : σ≠0 := by intro hh; rw [hh] at hσ; norm_num at hσ
  have hσb : σ*b= -k*a+δ*r := by dsimp [b]; linear_combination (-k*a+δ*r)*hσ
  have hC : (σ*k)^2-S^2=2*k^2-1 := by linear_combination k^2*hσ-hS
  have hbdiv : b/(σ*k)=(-k*a+δ*r)/k := by dsimp [b]; field_simp
  constructor
  · change (-((⟨σ*k,S⟩ : ℂ)*((a:ℂ)+(b:ℂ)*(⟨σ*k,S⟩ : ℂ)))/((σ*k:ℝ):ℂ)).re=_
    rw [Complex.div_ofReal_re]
    simp only [Complex.neg_re,Complex.mul_re,Complex.add_re,Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
    have hrew : -(σ*k*(a+(b*(σ*k)-0*S))-S*(0+(b*S+0*(σ*k)))) =
        -(σ*k*a+b*((σ*k)^2-S^2)) := by ring
    rw [hrew,hC]
    calc
      _= -a-b/(σ*k)*(2*k^2-1) := by field_simp; ring
      _=_ := by rw [hbdiv]; field_simp; ring
  · change (-((⟨σ*k,S⟩ : ℂ)*((a:ℂ)+(b:ℂ)*(⟨σ*k,S⟩ : ℂ)))/((σ*k:ℝ):ℂ)).im=_
    rw [Complex.div_ofReal_im]
    simp only [Complex.neg_im,Complex.mul_re,Complex.add_re,Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
    have hh : -(σ*k*(0+(b*S+0*(σ*k)))+S*(a+(b*(σ*k)-0*S))) =
        -S*(a+2*k*(σ*b)) := by ring
    rw [hh,hσb]
    have hdiv (x : ℝ) : x/(σ*k)=σ*x/k := by
      apply (div_eq_div_iff (mul_ne_zero hs0 hk) hk).2
      linear_combination -(x*k)*hσ
    rw [hdiv]
    ring

end D5.S3.Quantum.FourierCircuit.KramersCapRadicalChart
#print axioms D5.S3.Quantum.FourierCircuit.KramersCapRadicalChart.actual_cap_radical

#print axioms D5.S3.Quantum.FourierCircuit.KramersCapRadicalChart.cap_lambda_components
