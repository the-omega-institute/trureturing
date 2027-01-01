/- GID: D5/S3/Quantum/FourierCircuit/Axial/KramersLeftCriticalTangent
   generality: I
   mirror-B: D5/B/S3/Quantum/FourierCircuit/Axial/KramersLeftCriticalTangent
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Literal common-left quaternion component tangent, exact relative cancellation, axial and transverse norm readout for critical affine elimination. -/
import D5.S3.Quantum.FourierCircuit.Axial.KramersExtensionCriticalJacobian
import D5.S3.Quantum.FourierCircuit.Axial.KramersCriticalAffineClosure
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
open scoped ComplexConjugate
namespace D5.S3.Quantum.FourierCircuit.Axial.KramersLeftCriticalTangent
open KramersCommonPhaseAutocorrelation KramersExtensionCriticalJacobian KramersCriticalAffineClosure

def leftFirst (a b : Fin 3 → ℂ) (t : Fin 3 → ℝ) (w : Fin 3 → ℂ) (i : Fin 3) : ℂ :=
  Complex.I*(t i : ℂ)*a i-w i*conj (b i)

def leftSecond (a b : Fin 3 → ℂ) (t : Fin 3 → ℝ) (w : Fin 3 → ℂ) (i : Fin 3) : ℂ :=
  Complex.I*(t i : ℂ)*b i+w i*conj (a i)

def leftZeta (a b w : Fin 3 → ℂ) (i : Fin 3) : ℂ :=
  -(w i*conj (a i*b i))

/-- Literal multiplication by the same imaginary quaternion on the left
cancels in the first relative component to first order. -/
theorem relative_first_common_left_linear_zero (a b c d : Fin 3 → ℂ)
    (t : Fin 3 → ℝ) (w : Fin 3 → ℂ) (i : Fin 3) :
    conj (leftFirst a b t w i)*c i+conj (a i)*leftFirst c d t w i+
      leftSecond a b t w i*conj (d i)+b i*conj (leftSecond c d t w i)=0 := by
  simp only [leftFirst,leftSecond,map_sub,map_add,map_mul,Complex.conj_I,Complex.conj_ofReal,
    Complex.conj_conj]
  ring

theorem relative_second_common_left_linear_zero (a b c d : Fin 3 → ℂ)
    (t : Fin 3 → ℝ) (w : Fin 3 → ℂ) (i : Fin 3) :
    conj (leftFirst a b t w i)*d i+conj (a i)*leftSecond c d t w i-
      leftSecond a b t w i*conj (c i)-b i*conj (leftFirst c d t w i)=0 := by
  simp only [leftFirst,leftSecond,map_sub,map_mul,Complex.conj_I,Complex.conj_ofReal,
    Complex.conj_conj]
  ring

/-- The shared left tangent yields the actual four complex own-flatness
linear coefficients after the relative component derivatives cancel. -/
def commonLeftLinear (a b c d : Fin 3 → ℂ) (t : Fin 3 → ℝ)
    (w : Fin 3 → ℂ) : ℂ × ℂ × ℂ × ℂ :=
  (crossLinear a (leftFirst a b t w),crossLinear b (leftSecond a b t w),
    crossLinear c (leftFirst c d t w),crossLinear d (leftSecond c d t w))

private theorem crossLinear_common_shift (a da : Fin 3 → ℂ) (z : ℝ) :
    crossLinear a (fun i => da i+Complex.I*(z : ℂ)*a i)=crossLinear a da := by
  simp only [crossLinear,cross,map_add,map_mul,Complex.conj_I,Complex.conj_ofReal]
  ring

theorem commonLeftLinear_gauge_shift (a b c d : Fin 3 → ℂ) (t : Fin 3 → ℝ)
    (w : Fin 3 → ℂ) (z : ℝ) :
    commonLeftLinear a b c d (fun i=>t i+z) w=commonLeftLinear a b c d t w := by
  have h₁ (p q : Fin 3 → ℂ) :
      leftFirst p q (fun i=>t i+z) w=fun i=>leftFirst p q t w i+Complex.I*(z : ℂ)*p i := by
    funext i
    simp [leftFirst,Complex.ofReal_add]
    ring
  have h₂ (p q : Fin 3 → ℂ) :
      leftSecond p q (fun i=>t i+z) w=fun i=>leftSecond p q t w i+Complex.I*(z : ℂ)*q i := by
    funext i
    simp [leftSecond,Complex.ofReal_add]
    ring
  simp [commonLeftLinear,h₁,h₂,crossLinear_common_shift]

theorem commonLeftLinear_nongauge_slice (a b c d : Fin 3 → ℂ) :
    (∃ (t : Fin 3 → ℝ) (w : Fin 3 → ℂ),
      commonLeftLinear a b c d t w=(0,0,0,0) ∧ ∃ i,t i≠t 0 ∨ w i≠0) ↔
    (∃ (t : Fin 3 → ℝ) (w : Fin 3 → ℂ),
      t 0=0 ∧ commonLeftLinear a b c d t w=(0,0,0,0) ∧ ∃ i,t i≠0 ∨ w i≠0) := by
  constructor
  · rintro ⟨t,w,ht,i,hi⟩
    refine ⟨fun j=>t j-t 0,w,by simp,?_,i,?_⟩
    · simpa [sub_eq_add_neg] using
        (commonLeftLinear_gauge_shift a b c d t w (-t 0)).trans ht
    · rcases hi with h|h
      · exact Or.inl (sub_ne_zero.mpr h)
      · exact Or.inr h
  · rintro ⟨t,w,ht0,ht,i,hi⟩
    refine ⟨t,w,ht,i,?_⟩
    simpa [ht0] using hi

/-- Exact complex product identities encoding the left quaternion generator.
These establish the sign of zeta independently of phase reconstruction. -/
theorem left_first_generator (a b : Fin 3 → ℂ) (t : Fin 3 → ℝ)
    (w : Fin 3 → ℂ) (i : Fin 3) :
    conj (a i)*leftFirst a b t w i =
      Complex.I*(t i : ℂ)*(Complex.normSq (a i) : ℂ)+leftZeta a b w i := by
  unfold leftFirst leftZeta
  rw [map_mul]
  calc
    _ = Complex.I*(t i : ℂ)*(a i*conj (a i))-(w i*(conj (a i)*conj (b i))) := by ring
    _ = _ := by rw [Complex.mul_conj]; ring

theorem left_second_generator (a b : Fin 3 → ℂ) (t : Fin 3 → ℝ)
    (w : Fin 3 → ℂ) (i : Fin 3) :
    conj (b i)*leftSecond a b t w i =
      Complex.I*(t i : ℂ)*(Complex.normSq (b i) : ℂ)-leftZeta a b w i := by
  unfold leftSecond leftZeta
  rw [map_mul]
  calc
    _ = Complex.I*(t i : ℂ)*(b i*conj (b i))+(w i*(conj (a i)*conj (b i))) := by ring
    _ = _ := by rw [Complex.mul_conj]; ring

theorem left_zeta_mass (a b : Fin 3 → ℂ) (t : Fin 3 → ℝ)
    (w : Fin 3 → ℂ) (i : Fin 3) :
    2*(conj (a i)*leftFirst a b t w i).re=2*(leftZeta a b w i).re := by
  rw [left_first_generator]
  simp [Complex.mul_re,Complex.mul_im]

theorem left_zeta_axial_phase (a b : Fin 3 → ℂ) (t : Fin 3 → ℝ)
    (w : Fin 3 → ℂ) (i : Fin 3) (φ ψ : ℝ)
    (hu : Complex.normSq (a i)+Complex.normSq (b i)=1)
    (hφ : (conj (a i)*leftFirst a b t w i).im=Complex.normSq (a i)*φ)
    (hψ : (conj (b i)*leftSecond a b t w i).im=Complex.normSq (b i)*ψ) :
    t i=Complex.normSq (a i)*φ+Complex.normSq (b i)*ψ ∧
      (leftZeta a b w i).im=Complex.normSq (a i)*Complex.normSq (b i)*(φ-ψ) := by
  rw [left_first_generator] at hφ
  rw [left_second_generator] at hψ
  simp [Complex.mul_re,Complex.mul_im] at hφ hψ
  constructor
  · linear_combination hφ+hψ-(t i)*hu
  · linear_combination Complex.normSq (b i)*hφ-Complex.normSq (a i)*hψ-
      (leftZeta a b w i).im*hu

theorem left_zeta_norm (a b w : Fin 3 → ℂ) (i : Fin 3) :
    Complex.normSq (leftZeta a b w i)=
      Complex.normSq (w i)*Complex.normSq (a i)*Complex.normSq (b i) := by
  simp [leftZeta,Complex.normSq_mul,Complex.normSq_conj,mul_assoc]

/-- The proved polynomial norm identity applied to the literal common-left
quaternion generator under the stated critical affine phase formulas. -/
theorem actual_left_tangent_norm_polynomial
    (a b w : Fin 3 → ℂ) (i : Fin 3) (s u p da db t r : ℝ)
    (hu : Complex.normSq (a i)+Complex.normSq (b i)=1)
    (hx : 0<Complex.normSq (a i)) (hx' : Complex.normSq (a i)<1)
    (hp:p≠0) (hp':1-s+u-p≠0)
    (hroot:(Complex.normSq (a i))^3-s*(Complex.normSq (a i))^2+
      u*Complex.normSq (a i)-p=0)
    (hda:da^2=(4*p*s-u^2)/3)
    (hdb:db^2=(4*(1-s+u-p)*(3-s)-(3-2*s+u)^2)/3)
    (hre:(leftZeta a b w i).re=Real.sqrt 3*r*(da+(db-da)*Complex.normSq (a i))/2)
    (him:(leftZeta a b w i).im=t*Complex.normSq (a i)*(1-Complex.normSq (a i))+
      r*criticalJ s u (Complex.normSq (a i))/2) :
    Complex.normSq (w i)=criticalNormPoly s t r
      (-t*r*u+3*r^2*(-s/3+2*u/3-(db-da)^2/4+1/4)) (Complex.normSq (a i)) := by
  let x := Complex.normSq (a i)
  have hxb : Complex.normSq (b i)=1-x := by dsimp [x]; linarith
  have h := left_zeta_norm a b w i
  rw [Complex.normSq_apply,hre,him,hxb] at h
  have h' : (Real.sqrt 3*r*(da+(db-da)*x)/2)^2+
    (t*x*(1-x)+r*criticalJ s u x/2)^2 =
    Complex.normSq (w i)*x*(1-x) := by simpa [x,pow_two] using h
  have hsq : (Real.sqrt 3)^2=3 := Real.sq_sqrt (by norm_num)
  have hpoly := critical_norm_polynomial s u p da db t r x hx hx' hp hp' hroot hda hdb
  have he : 3*r^2*(da+(db-da)*x)^2/4+
      (t*x*(1-x)+r*criticalJ s u x/2)^2 =
      Complex.normSq (w i)*x*(1-x) := by
    linear_combination h'-(r^2*(da+(db-da)*x)^2/4)*hsq
  have hpos : 0<x*(1-x) := mul_pos hx (by change 0<1-Complex.normSq (a i); linarith)
  rw [he] at hpoly
  have hcancel : Complex.normSq (w i)*x*(1-x)/(x*(1-x))=Complex.normSq (w i) := by
    rw [mul_assoc,mul_div_cancel_right₀ _ (ne_of_gt hpos)]
  exact hcancel.symm.trans hpoly

end KramersLeftCriticalTangent
