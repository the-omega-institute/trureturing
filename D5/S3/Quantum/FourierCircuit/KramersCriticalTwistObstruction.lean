/- GID: D5/S3/Quantum/FourierCircuit/KramersCriticalTwistObstruction
   generality: I
   mirror-B: D5/B/S3/Quantum/FourierCircuit/KramersCriticalTwistObstruction
   mirror-E: none(waiver:critical-arbitrary-twist-determinant-core)
   anchors: []
   utility: none
   digest: Exact critical mean quadratic and two handedness augmented determinant obstructions. -/
import D5.S3.Quantum.FourierCircuit.KramersIntervalChartNormalization
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace D5.S3.Quantum.FourierCircuit.KramersCriticalTwistObstruction

/-- The two critical mean gates force the same real quadratic for either
handedness, and exact squared complementary phase coordinates. -/
theorem critical_mean_constraints (u v w z μ : ℝ)
    (hh : u^2+v^2=1) (he : z^2+w^2=1)
    (hA : μ*(1+2*v)^2=3) (hB : μ*(4*u^2-1)=1)
    (hμ : μ=1+z ∨ μ=1-z) :
    4*v^2+v-2=0 ∧ 4*u^2=v+2 ∧ w^2=20*v-11 := by
  have hμ0 : μ≠0 := by intro hz; rw [hz] at hB; norm_num at hB
  have hprod : μ*((1+2*v)^2-3*(4*u^2-1))=0 := by
    linear_combination hA-3*hB
  have hp := (mul_eq_zero.mp hprod).resolve_left hμ0
  have hq : 4*v^2+v-2=0 := by nlinarith only [hp,hh]
  have hu : 4*u^2=v+2 := by linarith only [hq,hh]
  have hmu : μ*(1+v)=1 := by
    have hh' : 4*u^2-1=1+v := by linarith only [hu]
    rwa [hh'] at hB
  have hv : 1+v≠0 := by intro hz; rw [hz,mul_zero] at hmu; norm_num at hmu
  have hvp : (4*v-2)*(1+v)=v := by nlinarith only [hq]
  have hw : w^2=20*v-11 := by
    rcases hμ with hμ|hμ
    · rw [hμ] at hmu
      have hzz : (z+4*v-2)*(1+v)=0 := by linear_combination hmu+hvp
      have hz : z=2-4*v := by
        have h := (mul_eq_zero.mp hzz).resolve_right hv
        linarith
      rw [hz] at he
      nlinarith only [he,hq]
    · rw [hμ] at hmu
      have hzz : (z-4*v+2)*(1+v)=0 := by linear_combination -hmu-hvp
      have hz : z=4*v-2 := by
        have h := (mul_eq_zero.mp hzz).resolve_right hv
        linarith
      rw [hz] at he
      nlinarith only [he,hq]
  exact ⟨hq,hu,hw⟩

def criticalBracket (v w : ℝ) : ℝ :=
  4*v^2*w^2-16*v^2-15*v*w^2+44*v+2*w^2-28

/-- The exact nonzero scalar factor in the reduced augmented determinant. -/
theorem critical_scalar_nonzero (u v w : ℝ)
    (hq : 4*v^2+v-2=0) (hu : 4*u^2=v+2)
    (hw : w^2=20*v-11) : u*(v-1)*criticalBracket v w≠0 := by
  have hu0 : u≠0 := by
    intro hz
    rw [hz] at hu
    have hv : v= -2 := by nlinarith only [hu]
    rw [hv] at hq
    norm_num at hq
  have hv : v-1≠0 := by
    intro hz
    have he : v=1 := by linarith
    rw [he] at hq
    norm_num at hq
  have hbr : criticalBracket v w=384*v-240 := by
    unfold criticalBracket
    rw [hw]
    linear_combination (20*v-95)*hq
  have hb : criticalBracket v w≠0 := by
    rw [hbr]
    intro hz
    have he : v=5/8 := by linarith
    rw [he] at hq
    norm_num at hq
  exact mul_ne_zero (mul_ne_zero hu0 hv) hb

def det3 (a b c d e f g h i : ℝ) : ℝ :=
  a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)

/-- Exact determinant factor for same-handed critical Fourier masses. -/
theorem critical_same_det_factor (u v w : ℝ) :
    det3
      (u*((4*v-2)*w+16*v-10)) (-3*v*w-6*v+6) (4*(v-1)*(w+1))
      (u*((2-4*v)*w+6)) (3*v*w-2*v+2) (4*(1-v))
      (u*((4*v-2)*w-16*v+10)) (-3*v*w+6*v-6) (4*(v-1)*(1-w))
      =16*u*(v-1)*criticalBracket v w := by
  unfold det3 criticalBracket
  ring

/-- Exact determinant factor for opposite-handed critical Fourier masses. -/
theorem critical_opposite_det_factor (u v w : ℝ) :
    det3
      (u*((2-4*v)*w-6)) (-3*v*w-2*v+2) (4*(1-v))
      (u*((4*v-2)*w-16*v+10)) (3*v*w-6*v+6) (4*(v-1)*(1-w))
      (u*((2-4*v)*w+6)) (-3*v*w+2*v-2) (4*(1-v))
      = -16*u*(v-1)*criticalBracket v w := by
  unfold det3 criticalBracket
  ring

theorem critical_same_polynomial_obstruction (u v w : ℝ)
    (hq : 4*v^2+v-2=0) (hu : 4*u^2=v+2) (hw : w^2=20*v-11)
    (hdet : det3
      (u*((4*v-2)*w+16*v-10)) (-3*v*w-6*v+6) (4*(v-1)*(w+1))
      (u*((2-4*v)*w+6)) (3*v*w-2*v+2) (4*(1-v))
      (u*((4*v-2)*w-16*v+10)) (-3*v*w+6*v-6) (4*(v-1)*(1-w))=0) :
    False := by
  rw [critical_same_det_factor] at hdet
  apply critical_scalar_nonzero u v w hq hu hw
  linarith

theorem critical_opposite_polynomial_obstruction (u v w : ℝ)
    (hq : 4*v^2+v-2=0) (hu : 4*u^2=v+2) (hw : w^2=20*v-11)
    (hdet : det3
      (u*((2-4*v)*w-6)) (-3*v*w-2*v+2) (4*(1-v))
      (u*((4*v-2)*w-16*v+10)) (3*v*w-6*v+6) (4*(v-1)*(1-w))
      (u*((2-4*v)*w+6)) (-3*v*w+2*v-2) (4*(1-v))=0) :
    False := by
  rw [critical_opposite_det_factor] at hdet
  apply critical_scalar_nonzero u v w hq hu hw
  linarith

end D5.S3.Quantum.FourierCircuit.KramersCriticalTwistObstruction
#print axioms D5.S3.Quantum.FourierCircuit.KramersCriticalTwistObstruction.critical_mean_constraints
#print axioms D5.S3.Quantum.FourierCircuit.KramersCriticalTwistObstruction.critical_same_polynomial_obstruction
#print axioms D5.S3.Quantum.FourierCircuit.KramersCriticalTwistObstruction.critical_opposite_polynomial_obstruction
