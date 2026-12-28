/- GID: D5/S3/Quantum/FourierCircuit/KramersFullPhaseUniqueness
   generality: I
   mirror-B: D5/B/S3/Quantum/FourierCircuit/KramersFullPhaseUniqueness
   mirror-E: none(waiver:physical-two-phase-full-mode-core)
   anchors: []
   utility: none
   digest: Exact surviving-axis quadratic and actual matching relative Fourier-mode obstruction. -/
import D5.S3.Quantum.FourierCircuit.KramersTwoPhysicalPhaseRigidity
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace D5.S3.Quantum.FourierCircuit.KramersFullPhaseUniqueness
open Complex
open scoped ComplexConjugate
open D5.S3.Quantum.FourierCircuit.KramersAffineYObstruction
open D5.S3.Quantum.FourierCircuit.KramersRelativeMeanEllipse
open D5.S3.Quantum.FourierCircuit.KramersFullRelativeModes

/-- The zero-flipped-mean branch collapses to one quadratic root. -/
theorem surviving_axis_quadratic (Z g : ℝ)
    (hgate : -8*g=2-4*Z)
    (hharm : g*(Z-1/2)=Z*(3/2-Z)) :
    12*Z^2-16*Z+1=0 := by
  have h : g=(2*Z-1)/4 := by linarith
  rw [h] at hharm
  nlinarith only [hharm]

theorem surviving_axis_unique (Z : ℝ) (hZ : 0<Z) (hZ1 : Z<1)
    (hq : 12*Z^2-16*Z+1=0) :
    Z=(4-Real.sqrt 13)/6 := by
  have hs : (Real.sqrt 13)^2=13 := Real.sq_sqrt (by norm_num)
  have hp : 0≤Real.sqrt 13 := Real.sqrt_nonneg _
  have h1 : 3<Real.sqrt 13 := by
    by_contra! hn
    nlinarith only [hs,hp,hn,mul_nonneg hp (show 0≤3-Real.sqrt 13 by linarith)]
  have hfactor : (6*Z-4+Real.sqrt 13)*(6*Z-4-Real.sqrt 13)=0 := by
    nlinarith only [hq,hs]
  rcases mul_eq_zero.mp hfactor with h | h
  · linarith
  · linarith

/-- Matching covariance and opposite offsets specialize the literal beta modes. -/
theorem actual_matching_beta_profiles (U V : Incident) (h : ℂ)
    (hd : covMode V=covMode U)
    (ha : mean V.x=mean U.x) (hb : mean V.y=mean U.y)
    (ht : V.t= -U.t) (hs : V.s= -U.s) :
    ampD U V h= -(1+h)*((U.s:ℂ)+(U.t:ℂ)*covMode U) ∧
    ampF U V h=(1-h)*((mean U.y:ℂ)-(mean U.x:ℂ)*covMode U) := by
  constructor
  · simp only [ampD, hd, ht, hs, Complex.ofReal_neg]
    ring
  · simp only [ampF, hd, ha, hb, sub_self, mul_zero, add_zero]
    ring

/-- Native scalar obstruction once matching area and amplitude are specialized. -/
theorem matching_beta_scalar_obstruction (m k D2 Q2 : ℝ)
    (hk : 0<k)
    (hm : m=(1+3*k)/2)
    (hD : D2=6-12*k)
    (harea : Q2*(4*k)=k*D2/4)
    (hamp : Q2+12*k=6)
    (hzero : Q2=0 → m=2) : False := by
  have hfac : k*(16*Q2-D2)=0 := by nlinarith only [harea]
  have hq : 16*Q2=D2 := by
    rcases mul_eq_zero.mp hfac with h | h
    · exact (hk.ne' h).elim
    · linarith
  have hz : Q2=0 := by linarith
  have h := hzero hz
  linarith

/-- This attaches the area/amplitude obstruction to the full complex mode
profiles. The real assumptions are exactly the matching-branch gate identities. -/
theorem matching_beta_complex_obstruction (a b t s : ℝ) (d h : ℂ) (D2 : ℝ)
    (hd : d.im≠0) (hhunit : normSq h=1)
    (hhre : h.re= -1/2)
    (hm : a^2+b^2=(1+3*d.im^2)/2)
    (hD : D2=6-12*d.im^2)
    (hDactual : D2=4*(s*a+t*b)^2)
    (hoff : t^2+a^2=1) (hoff' : s^2+b^2=1)
    (hF : normSq ((b:ℂ)-(a:ℂ)*d)=4*d.im^2)
    (harea : ((-(1+h)*((s:ℂ)+(t:ℂ)*d)) *
      conj ((1-h)*((b:ℂ)-(a:ℂ)*d))).im=0)
    (hamp : normSq (-(1+h)*((s:ℂ)+(t:ℂ)*d))+
      normSq ((1-h)*((b:ℂ)-(a:ℂ)*d))=6) : False := by
  let Q : ℂ := ((s:ℂ)+(t:ℂ)*d)*conj ((b:ℂ)-(a:ℂ)*d)
  have hi : h.im≠0 := by
    intro hz
    rw [Complex.normSq_apply,hhre,hz] at hhunit
    norm_num at hhunit
  have hhc : h*conj h=1 := by
    rw [Complex.mul_conj]
    exact_mod_cast hhunit
  have hcross : -(1+h)*conj (1-h)= -(h-conj h) := by
    rw [map_sub, map_one]
    calc
      _ = -(1+h-conj h-h*conj h) := by ring
      _ = _ := by rw [hhc]; ring
  have harea0 : ((-(h-conj h))*Q).im=0 := by
    rw [← harea, map_mul, ← hcross]
    dsimp [Q]
    congr 1
    ring
  have hQr : Q.re=0 := by
    simp [Complex.mul_im, Complex.sub_re, Complex.sub_im] at harea0
    exact harea0.resolve_left (by intro hz; apply hi; linarith)
  have hQi : Q.im=d.im*(t*b+s*a) := by
    simp [Q, Complex.mul_im, Complex.mul_re]
    ring
  have hQnorm : normSq Q=normSq ((s:ℂ)+(t:ℂ)*d)*4*d.im^2 := by
    change normSq (((s:ℂ)+(t:ℂ)*d)*conj ((b:ℂ)-(a:ℂ)*d))=_
    rw [Complex.normSq_mul,Complex.normSq_conj,hF]
    ring
  have hsq : normSq Q=d.im^2*D2/4 := by
    rw [Complex.normSq_apply,hQr,hQi,hDactual]
    ring
  have hplus : normSq (1+h)=1 := by
    rw [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.one_re,
      Complex.one_im, hhre] 
    rw [Complex.normSq_apply,hhre] at hhunit
    linarith
  have hminus : normSq (1-h)=3 := by
    rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, hhre]
    rw [Complex.normSq_apply,hhre] at hhunit
    nlinarith
  have hAmp : normSq ((s:ℂ)+(t:ℂ)*d)+12*d.im^2=6 := by
    rw [Complex.normSq_mul,Complex.normSq_neg,hplus,Complex.normSq_mul,hminus,hF] at hamp
    linarith
  refine matching_beta_scalar_obstruction (a^2+b^2) (d.im^2) D2
    (normSq ((s:ℂ)+(t:ℂ)*d)) (sq_pos_of_ne_zero hd) hm hD ?_ hAmp ?_
  · nlinarith only [hQnorm,hsq]
  · intro hz
    have hzero : (s:ℂ)+(t:ℂ)*d=0 := Complex.normSq_eq_zero.mp hz
    have ht0 : t=0 := by
      have h := congrArg Complex.im hzero
      simp [Complex.add_im, Complex.mul_im] at h
      exact h.resolve_right hd
    have hs0 : s=0 := by
      simpa [ht0] using congrArg Complex.re hzero
    nlinarith only [hoff,hoff',ht0,hs0]

/-- Actual literal beta profiles cannot satisfy both nonconstant gates in
the matching opposite-offset branch of the physical two-mean-phase chart. -/
theorem actual_matching_relative_beta_obstruction (U V : Incident) (h : ℂ)
    (hd : covMode V=covMode U)
    (ha : mean V.x=mean U.x) (hb : mean V.y=mean U.y)
    (ht : V.t= -U.t) (hs : V.s= -U.s)
    (hS : (covMode U).im≠0)
    (hh : normSq h=1) (hhr : h.re= -1/2)
    (hm : (mean U.x)^2+(mean U.y)^2=(1+3*(covMode U).im^2)/2)
    (hD : (mean (relD U V))^2=6-12*(covMode U).im^2)
    (harea : (ampD U V h*conj (ampF U V h)).im=0)
    (hamp : normSq (ampD U V h)+normSq (ampF U V h)=6) : False := by
  have hF : normSq ((mean U.y:ℂ)-(mean U.x:ℂ)*covMode U)=4*(covMode U).im^2 := by
    have hcov := actual_mean_covariance U
    change (mean U.x)^2+(mean U.y)^2+
      2*(covMode U).re*mean U.x*mean U.y=(covMode U).re^2 at hcov
    have hunit := covMode_unit U
    rw [Complex.normSq_apply] at hunit
    simp [Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
    linear_combination ((mean U.x)^2-1)*hunit - hcov + 2*hm
  have hDactual : (mean (relD U V))^2=4*(U.s*mean U.x+U.t*mean U.y)^2 := by
    change (mean (fun i => (relative U V i).imJ))^2=_
    rw [D5.S3.Quantum.FourierCircuit.KramersNearMaximalMean.relative_mean_imJ,
      ht,hs,ha,hb]
    ring
  have ⟨ho,ho'⟩ :=
    D5.S3.Quantum.FourierCircuit.KramersNearMaximalMean.actual_mean_gates U
  have ⟨hpD,hpF⟩ := actual_matching_beta_profiles U V h hd ha hb ht hs
  rw [hpD,hpF] at harea hamp
  exact matching_beta_complex_obstruction _ _ _ _ _ _ _ hS hh hhr hm hD hDactual
    (by linarith) (by linarith) hF harea hamp

/-- The explicit univariate Bézout certificate for the diagonal
opposite-offset orientation. -/
theorem diagonal_minus_polynomial_exclusion (z : ℝ)
    (ha : z^6-4*z^5-9*z^4-4*z^3+11*z^2-3=0)
    (hb : z^4-6*z^3-8*z^2+6*z+3=0) : False := by
  have h : (144:ℝ)=0 := by
    linear_combination (-8*z^3+55*z^2+22*z-101)*ha+
      (8*z^5-39*z^4-44*z^3+28*z^2+128*z-53)*hb
  norm_num at h

/-- The entire symmetric polynomial system of the diagonal minus branch
reduces to the native univariate certificate. -/
theorem diagonal_minus_symmetric_exclusion (q z : ℝ)
    (hAm : 4*q^2*z^2+6*q^2*z+3*q^2+4*q*z^4+12*q*z^3-
      6*q*z^2-36*q*z-18*q-2*z^5-49*z^4-84*z^3-
      42*z^2-18*z-9=0)
    (hBm : -2*q*z^2-3*q*z+7*z^3+6*z^2-9*z-6=0)
    (hCm : q-z^2+4*z-1=0) : False := by
  have hq : q=z^2-4*z+1 := by linarith
  rw [hq] at hAm hBm
  apply diagonal_minus_polynomial_exclusion z
  · linear_combination hAm/8
  · linear_combination -hBm/2

/-- The second fixed integer Bézout certificate, for the normalized
resultant polynomials in the diagonal same-offset orientation. -/
theorem diagonal_plus_resultant_exclusion (z : ℝ)
    (hA : 2*z^8-23*z^7-25*z^6-267*z^5-3*z^4-153*z^3+45*z^2+27*z-27=0)
    (hB : 2*z^8-11*z^7-49*z^6-135*z^5-165*z^4-81*z^3-75*z^2-45*z-9=0) :
    False := by
  have h : (97370727416820432:ℝ)=0 := by
    linear_combination
      (-360034380817708*z^7+2208907863498694*z^6+7455463628568032*z^5+
        19352931842801058*z^4+16520023725368643*z^3+1567615941501957*z^2+
        9462538852349721*z+439636087989855)*hA+
      (360034380817708*z^7-4369114148404942*z^6-1762738444747736*z^5-
        46504379036537370*z^4+29407590832645269*z^3-41071475644602993*z^2+
        33620681591668467*z-12137877976949613)*hB
  norm_num at h

/-- Eliminate the diagonal same-offset polynomial system by a monic
quadratic remainder and explicit resultant norm identities. -/
theorem diagonal_plus_polynomial_exclusion (q z : ℝ)
    (hH : 1+z≠0)
    (hP : q^2*z^2+3*q^2*z+3*q^2+q*z^4+12*q*z-9*q+z^5-16*z^4-
      42*z^3+48*z^2-27*z=0)
    (hQ : -q^2*z-q^2+q*z^3-2*q*z^2+q*z+6*q+z^4-4*z^3-10*z^2+
      12*z-3=0)
    (hR : q^2-12*q*z^2-4*q*z-12*q+3*z^4-36*z^3+22*z^2-36*z+3=0) :
    False := by
  let c := -12*z^2-4*z-12
  let d := 3*z^4-36*z^3+22*z^2-36*z+3
  let aP := (1+z)*(13*z^3+27*z^2+33*z+27)
  let bP := -(1+z)*(3*z^5-31*z^4-30*z^3-6*z^2-81*z+9)
  let aQ := -11*z^3-18*z^2-15*z-6
  let bQ := 3*z^5-32*z^4-18*z^3-24*z^2-21*z
  have hrP : aP*q+bP=0 := by
    dsimp [aP,bP]
    linear_combination hP-(z^2+3*z+3)*hR
  have hrQ : aQ*q+bQ=0 := by
    dsimp [aQ,bQ]
    linear_combination hQ+(z+1)*hR
  have hAP : 24*(1+z)^4*(2*z^8-23*z^7-25*z^6-267*z^5-3*z^4-
      153*z^3+45*z^2+27*z-27)=0 := by
    dsimp [c,d,aP,bP] at *
    linear_combination (bP-aP*c-aP*q)*hrP+aP^2*hR
  have hBQ : -12*(1+z)^2*(2*z^8-11*z^7-49*z^6-135*z^5-165*z^4-
      81*z^3-75*z^2-45*z-9)=0 := by
    dsimp [c,d,aQ,bQ] at *
    linear_combination (bQ-aQ*c-aQ*q)*hrQ+aQ^2*hR
  apply diagonal_plus_resultant_exclusion z
  · exact (mul_eq_zero.mp hAP).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hH))
  · exact (mul_eq_zero.mp hBQ).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hH))

/-- At a real covariance endpoint the repeated mean gate is incompatible
with the nonzero flipped constant mean in the off-diagonal incident branch. -/
theorem real_covariance_endpoint_obstruction (p q E g dot : ℝ)
    (hpq : p^2+q^2=1) (hq : q≠0) (hE : E≠0)
    (hpg : p*E=g) (hdot : 2*p^2*dot=1-2*p^2)
    (hgate : -8*p*g*dot=4*E) : False := by
  rw [← hpg] at hgate
  have hh : E*(p^2-1)=0 := by
    linear_combination hgate/8+E*hdot/2
  have hp : p^2=1 := by
    have h := (mul_eq_zero.mp hh).resolve_left hE
    linarith
  nlinarith only [hpq,hp,sq_pos_of_ne_zero hq]

end D5.S3.Quantum.FourierCircuit.KramersFullPhaseUniqueness
#print axioms D5.S3.Quantum.FourierCircuit.KramersFullPhaseUniqueness.surviving_axis_unique
#print axioms D5.S3.Quantum.FourierCircuit.KramersFullPhaseUniqueness.actual_matching_beta_profiles
#print axioms D5.S3.Quantum.FourierCircuit.KramersFullPhaseUniqueness.matching_beta_scalar_obstruction
#print axioms D5.S3.Quantum.FourierCircuit.KramersFullPhaseUniqueness.matching_beta_complex_obstruction
#print axioms D5.S3.Quantum.FourierCircuit.KramersFullPhaseUniqueness.actual_matching_relative_beta_obstruction
#print axioms D5.S3.Quantum.FourierCircuit.KramersFullPhaseUniqueness.diagonal_minus_polynomial_exclusion
#print axioms D5.S3.Quantum.FourierCircuit.KramersFullPhaseUniqueness.diagonal_plus_polynomial_exclusion
#print axioms D5.S3.Quantum.FourierCircuit.KramersFullPhaseUniqueness.diagonal_minus_symmetric_exclusion
#print axioms D5.S3.Quantum.FourierCircuit.KramersFullPhaseUniqueness.real_covariance_endpoint_obstruction
