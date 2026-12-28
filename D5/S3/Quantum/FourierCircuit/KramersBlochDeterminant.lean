/- GID: D5/S3/Quantum/FourierCircuit/KramersBlochDeterminant
   generality: I
   mirror-B: D5/B/S3/Quantum/FourierCircuit/KramersBlochDeterminant
   mirror-E: none(waiver:actual-bloch-orientation-determinant)
   anchors: []
   utility: none
   digest: Quaternion axial component and cubic-rotation harmonic determinant compression for variable physical Bloch orientations. -/
import D5.S3.Quantum.FourierCircuit.KramersSharedNormalIncidentBridge
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Complex
open scoped Quaternion ComplexConjugate
namespace D5.S3.Quantum.FourierCircuit.KramersBlochDeterminant
open D5.S3.Quantum.FourierCircuit.KramersSharedNormalIncidentBridge

/-- The cubic rotation of the actual transverse (J,K) plane. -/
def omega : ℂ := ⟨-1/2,Real.sqrt 3/2⟩

theorem omega_norm : normSq omega=1 := by
  have hs : (Real.sqrt 3)^2=(3:ℝ) := Real.sq_sqrt (by norm_num)
  simp [omega,Complex.normSq_apply]
  nlinarith

theorem omega_square : omega*omega=conj omega := by
  have hs : (Real.sqrt 3)^2=(3:ℝ) := Real.sq_sqrt (by norm_num)
  apply Complex.ext
  · simp [omega,Complex.mul_re,Complex.conj_re]
    nlinarith
  · simp [omega,Complex.mul_im,Complex.conj_im]
    ring

private theorem omega_conj_square : conj omega*conj omega=omega := by
  have h:= congrArg conj omega_square
  simpa only [map_mul,Complex.conj_conj] using h

/-- Actual quaternion transverse rotation, preserving the first component. -/
def transverseRotate (z : ℂ) (q : H) : H := qOf (alpha q) (z*beta q)

theorem transverseRotate_axial (z : ℂ) (q : H) :
    (transverseRotate z q).imI=q.imI := by
  rfl

theorem transverseRotate_beta (z : ℂ) (q : H) :
    beta (transverseRotate z q)=z*beta q := by
  simp [transverseRotate,beta_qOf]

theorem transverseRotate_phase_attachment (w : ℂ) (q : H) (hw : normSq w=1) :
    phaseQuat w*q*phaseQuat (conj w)=transverseRotate (w*w) q := by
  rw [←rephaseRow_quaternion]
  have hh : w*conj w=1 := by rw [Complex.mul_conj,hw]; norm_num
  unfold rephaseRow transverseRotate
  have h1 : w*alpha q*conj w=alpha q := by
    calc
      _=(w*conj w)*alpha q := by ring
      _=_ := by rw [hh,one_mul]
  rw [h1,Complex.conj_conj]
  ring_nf

/-- Actual axial and transverse coordinate of the conjugated complex
axis under a quaternion, with no unit assumption. -/
theorem bloch_axial (q : H) :
    (star q*phaseQuat Complex.I*q).imI=
      normSq (alpha q)-normSq (beta q) := by
  simp [phaseQuat,qOf,alpha,beta,Complex.normSq_apply]
  ring

theorem bloch_transverse (q : H) :
    beta (star q*phaseQuat Complex.I*q)=
      2*Complex.I*conj (alpha q)*beta q := by
  rw [←qOf_components q]
  simp only [qOf_star,phaseQuat,qOf_mul,alpha_qOf,beta_qOf,map_zero,
    mul_zero,zero_add,sub_zero,Complex.conj_I,neg_mul,mul_neg,sub_neg_eq_add]
  ring

/-- The actual oriented determinant of the three quaternion imaginary
coordinate vectors, written in axial/transverse components. -/
def axialDet (a b c : H) : ℝ :=
  a.imI*(b.imJ*c.imK-b.imK*c.imJ)+
  b.imI*(c.imJ*a.imK-c.imK*a.imJ)+
  c.imI*(a.imJ*b.imK-a.imK*b.imJ)

/-- The complex cubic harmonic comprising the three cyclic terms. -/
def axialHarmonic (a b c : H) : ℂ :=
  (a.imI:ℂ)*conj (beta b)*beta c+
  (b.imI:ℂ)*conj (beta c)*beta a+
  (c.imI:ℂ)*conj (beta a)*beta b

theorem axialDet_im (a b c : H) : axialDet a b c=(axialHarmonic a b c).im := by
  simp [axialDet,axialHarmonic,beta,Complex.mul_im,Complex.mul_re]
  ring

theorem harmonic_rotate (a b c : H) :
    axialHarmonic a (transverseRotate omega b) (transverseRotate (conj omega) c)=
      omega*axialHarmonic a b c := by
  simp only [axialHarmonic,transverseRotate_axial,transverseRotate_beta,map_mul,Complex.conj_conj]
  calc
    _= (conj omega*conj omega)*((a.imI:ℂ)*conj (beta b)*beta c)+
      omega*((b.imI:ℂ)*conj (beta c)*beta a)+
      omega*((c.imI:ℂ)*conj (beta a)*beta b) := by ring
    _=_ := by rw [omega_conj_square]; ring

theorem harmonic_rotate_inverse (a b c : H) :
    axialHarmonic a (transverseRotate (conj omega) b) (transverseRotate omega c)=
      conj omega*axialHarmonic a b c := by
  simp only [axialHarmonic,transverseRotate_axial,transverseRotate_beta,map_mul,Complex.conj_conj]
  calc
    _= (omega*omega)*((a.imI:ℂ)*conj (beta b)*beta c)+
      conj omega*((b.imI:ℂ)*conj (beta c)*beta a)+
      conj omega*((c.imI:ℂ)*conj (beta a)*beta b) := by ring
    _=_ := by rw [omega_square]; ring

/-- Three actual rotated imaginary-coordinate determinants vanish iff
the one complex cyclic trilinear harmonic vanishes. -/
theorem three_axial_determinants_iff (a b c : H) :
    (axialDet a b c=0 ∧
     axialDet a (transverseRotate omega b) (transverseRotate (conj omega) c)=0 ∧
     axialDet a (transverseRotate (conj omega) b) (transverseRotate omega c)=0) ↔
    axialHarmonic a b c=0 := by
  rw [axialDet_im,axialDet_im,axialDet_im,harmonic_rotate,harmonic_rotate_inverse]
  constructor
  · rintro ⟨h0,h1,h2⟩
    apply Complex.ext
    · simp [omega,Complex.mul_im,h0] at h1
      simpa using h1
    · simpa using h0
  · intro h
    simp [h]

def imaginaryOrientation (t : ℝ) (z : ℂ) : H := qOf ⟨0,t⟩ z

/-- At a rank-one seed the other cyclic rotations cannot be coplanar
unless that nonzero seed is purely axial or purely transverse. -/
theorem axial_orbit_det (t : ℝ) (z : ℂ) :
    axialDet (imaginaryOrientation t z)
      (transverseRotate omega (imaginaryOrientation t z))
      (transverseRotate (conj omega) (imaginaryOrientation t z))=
      3*Real.sqrt 3/2*t*normSq z := by
  rw [axialDet_im,harmonic_rotate]
  simp [axialHarmonic,imaginaryOrientation,qOf,beta,omega,
    Complex.mul_im,Complex.mul_re,Complex.normSq_apply]
  ring

theorem axial_orbit_zero_iff (t : ℝ) (z : ℂ) :
    axialDet (imaginaryOrientation t z)
      (transverseRotate omega (imaginaryOrientation t z))
      (transverseRotate (conj omega) (imaginaryOrientation t z))=0 ↔ t=0 ∨ z=0 := by
  rw [axial_orbit_det]
  constructor
  · intro h
    have hp : (3*Real.sqrt 3/2:ℝ)≠0 := by positivity
    rcases mul_eq_zero.mp h with hz | hz
    · exact Or.inl ((mul_eq_zero.mp hz).resolve_left hp)
    · exact Or.inr (Complex.normSq_eq_zero.mp hz)
  · rintro (h|h) <;> simp [h]

/-- Dot of the three actual imaginary quaternion coordinates. -/
def orientationDot (a b : H) : ℝ :=
  a.imI*b.imI+a.imJ*b.imJ+a.imK*b.imK

private theorem quaternion_re_comm (a b : H) : (a*b).re=(b*a).re := by
  simp
  ring

private theorem bloch_orientation_real_zero (q : H) :
    (q*phaseQuat Complex.I*star q).re=0 := by
  simp [phaseQuat,qOf]
  ring

private theorem bloch_axial_forward (q : H) :
    (q*phaseQuat Complex.I*star q).imI=
      normSq (alpha q)-normSq (beta q) := by
  have h := bloch_axial (star q)
  rw [star_star] at h
  simpa [alpha,beta,Complex.normSq_apply] using h

/-- Exact physical row/column pair orientation gate on actual imported
quaternion components: arbitrary quaternion pair representatives r,s
are tracked, rather than discarded as physical ray gauges. -/
theorem actual_bloch_orientation_dot (u r s : H) :
    orientationDot (r*phaseQuat Complex.I*star r)
      (u*s*phaseQuat Complex.I*star s*star u)=
      normSq (alpha (star r*u*s))-normSq (beta (star r*u*s)) := by
  let x := star r*u*s
  have h0 := bloch_orientation_real_zero r
  have htrace :
      ((r*phaseQuat Complex.I*star r)*(u*s*phaseQuat Complex.I*star s*star u)).re=
      (phaseQuat Complex.I*(x*phaseQuat Complex.I*star x)).re := by
    calc
      _=(r*(phaseQuat Complex.I*star r*(u*s*phaseQuat Complex.I*star s*star u))).re := by
        simp only [mul_assoc]
      _=((phaseQuat Complex.I*star r*(u*s*phaseQuat Complex.I*star s*star u))*r).re :=
        quaternion_re_comm _ _
      _=_ := by simp only [x,star_mul,star_star,mul_assoc]
  calc
    _= -((r*phaseQuat Complex.I*star r)*(u*s*phaseQuat Complex.I*star s*star u)).re := by
      simp only [orientationDot,Quaternion.re_mul,h0,zero_mul,zero_sub]
      ring
    _= -(phaseQuat Complex.I*(x*phaseQuat Complex.I*star x)).re := by rw [htrace]
    _=(x*phaseQuat Complex.I*star x).imI := by simp [phaseQuat,qOf]
    _=_ := bloch_axial_forward x

theorem actual_bloch_balance_iff (u r s : H) :
    normSq (alpha (star r*u*s))=normSq (beta (star r*u*s)) ↔
    orientationDot (r*phaseQuat Complex.I*star r)
      (u*s*phaseQuat Complex.I*star s*star u)=0 := by
  rw [actual_bloch_orientation_dot,sub_eq_zero]

/-- The determinant compression for the literal quaternion conjugation
rotations, not merely an abstract transverse coordinate action. -/
theorem actual_three_bloch_determinants_iff (a b c : H) :
    (axialDet a b c=0 ∧
     axialDet a (phaseQuat (conj omega)*b*phaseQuat omega)
       (phaseQuat omega*c*phaseQuat (conj omega))=0 ∧
     axialDet a (phaseQuat omega*b*phaseQuat (conj omega))
       (phaseQuat (conj omega)*c*phaseQuat omega)=0) ↔
    axialHarmonic a b c=0 := by
  have hplus (q : H) : phaseQuat (conj omega)*q*phaseQuat omega=
      transverseRotate omega q := by
    have h := transverseRotate_phase_attachment (conj omega) q (by
      rw [Complex.normSq_conj,omega_norm])
    rw [Complex.conj_conj,omega_conj_square] at h
    exact h
  have hminus (q : H) : phaseQuat omega*q*phaseQuat (conj omega)=
      transverseRotate (conj omega) q := by
    rw [transverseRotate_phase_attachment _ _ omega_norm,omega_square]
  rw [hplus,hminus,hminus,hplus,three_axial_determinants_iff]

end D5.S3.Quantum.FourierCircuit.KramersBlochDeterminant
#print axioms D5.S3.Quantum.FourierCircuit.KramersBlochDeterminant.transverseRotate_phase_attachment
#print axioms D5.S3.Quantum.FourierCircuit.KramersBlochDeterminant.bloch_axial
#print axioms D5.S3.Quantum.FourierCircuit.KramersBlochDeterminant.bloch_transverse
#print axioms D5.S3.Quantum.FourierCircuit.KramersBlochDeterminant.three_axial_determinants_iff
#print axioms D5.S3.Quantum.FourierCircuit.KramersBlochDeterminant.axial_orbit_zero_iff

#print axioms D5.S3.Quantum.FourierCircuit.KramersBlochDeterminant.actual_bloch_orientation_dot
#print axioms D5.S3.Quantum.FourierCircuit.KramersBlochDeterminant.actual_bloch_balance_iff

#print axioms D5.S3.Quantum.FourierCircuit.KramersBlochDeterminant.actual_three_bloch_determinants_iff
