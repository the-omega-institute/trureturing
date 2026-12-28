/- GID: D5/S3/Quantum/FourierCircuit/KramersSignedCrossSpectrum
   generality: I
   mirror-B: D5/B/S3/Quantum/FourierCircuit/KramersSignedCrossSpectrum
   mirror-E: none(waiver:oriented-cross-spectrum)
   anchors: []
   utility: none
   digest: Gauge-free signed third-edge covariance from perpendicular offsets and Fourier products. -/
import D5.S3.Quantum.FourierCircuit.KramersArbitraryTwistIncidentBridge
set_option autoImplicit false
noncomputable section
open Complex
open scoped ComplexConjugate
namespace D5.S3.Quantum.FourierCircuit.KramersSignedCrossSpectrum
theorem perpendicular_offset_factor (A : ℂ) (a t : ℝ) (hA : normSq A=1) :
    let z:=A*((a:ℂ)-Complex.I*(t:ℂ))
    6*z-6*A^2*conj z=(-12*Complex.I*(t:ℂ))*A := by
  dsimp
  have h : A*conj A=1 := by rw [Complex.mul_conj,hA]; norm_num
  simp only [map_mul,map_sub,Complex.conj_ofReal,Complex.conj_I]
  linear_combination (-6*A*((a:ℂ)+Complex.I*(t:ℂ)))*h

theorem signed_cross_spectrum (A B p q : ℂ) (a b t s : ℝ)
    (hA : normSq A=1) (hB : normSq B=1) (hp : normSq p=1) (hq : normSq q=1) :
    let za:=A*((a:ℂ)-Complex.I*(t:ℂ))
    let zb:=B*((b:ℂ)-Complex.I*(s:ℂ))
    let BA:=6*za-6*(A*p)*(A*conj p)*conj za
    let BB:=6*zb-6*(B*q)*(B*conj q)*conj zb
    let L:=6*((A*p)*conj (B*q)+(A*conj p)*conj (B*conj q))
    (L*conj BA*BB).re=1728*t*s*(q*conj p).re := by
  dsimp
  have hpp : p*conj p=1 := by rw [Complex.mul_conj,hp]; norm_num
  have hqq : q*conj q=1 := by rw [Complex.mul_conj,hq]; norm_num
  have hAA : A*conj A=1 := by rw [Complex.mul_conj,hA]; norm_num
  have hBB : B*conj B=1 := by rw [Complex.mul_conj,hB]; norm_num
  have h1 : 6*(A*p)*(A*conj p)=6*A^2 := by
    calc _=6*A^2*(p*conj p) := by ring
         _=_ := by rw [hpp,mul_one]
  have h2 : 6*(B*q)*(B*conj q)=6*B^2 := by
    calc _=6*B^2*(q*conj q) := by ring
         _=_ := by rw [hqq,mul_one]
  rw [h1,h2,perpendicular_offset_factor A a t hA,perpendicular_offset_factor B b s hB]
  have hz : p*conj q+q*conj p=((2*(q*conj p).re : ℝ):ℂ) := by
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] <;> ring
  have hL : 6*((A*p)*conj (B*q)+(A*conj p)*conj (B*conj q)) =
      12*(A*conj B)*((q*conj p).re:ℂ) := by
    simp only [map_mul,Complex.conj_conj]
    calc _=6*(A*conj B)*(p*conj q+q*conj p) := by ring
         _=_ := by rw [hz]; push_cast; ring
  rw [hL]
  have hI : Complex.I*Complex.I=(-1:ℂ) := Complex.I_mul_I
  have hproduct : 12*(A*conj B)*((q*conj p).re:ℂ)*
      conj (-12*Complex.I*(t:ℂ)*A)*(-12*Complex.I*(s:ℂ)*B)=
      (1728:ℂ)*(t:ℂ)*(s:ℂ)*((q*conj p).re:ℂ) := by
    simp only [map_mul,map_neg,Complex.conj_ofNat,Complex.conj_I,Complex.conj_ofReal]
    calc
      _= -1728*(A*conj A)*(B*conj B)*(Complex.I*Complex.I)*(t:ℂ)*(s:ℂ)*((q*conj p).re:ℂ) := by ring
      _=_ := by rw [hAA,hBB,hI]; ring
  rw [hproduct]
  simp [Complex.mul_re]
end D5.S3.Quantum.FourierCircuit.KramersSignedCrossSpectrum
#print axioms D5.S3.Quantum.FourierCircuit.KramersSignedCrossSpectrum.signed_cross_spectrum
