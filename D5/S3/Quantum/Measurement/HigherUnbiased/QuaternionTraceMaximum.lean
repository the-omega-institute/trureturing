/- GID: D5/S3/Quantum/Measurement/HigherUnbiased/QuaternionTraceMaximum
   generality: I
   mirror-B: D5/B/S3/Quantum/Measurement/HigherUnbiased/QuaternionTraceMaximum
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Literal quaternion products and rotation orthogonality, finite plane perturbation of a trace maximizer. -/
import D5.S3.Quantum.Measurement.HigherUnbiased.WeightedDavenportCore

set_option autoImplicit false
open scoped BigOperators
open Matrix
noncomputable section

namespace D5.S3.Quantum.Measurement.HigherUnbiased.QuaternionTraceMaximum
open D5.S3.Quantum.Measurement.HigherUnbiased.WeightedDavenportCore

def qProduct (q r : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![q 0*r 0-q 1*r 1-q 2*r 2-q 3*r 3,
    q 0*r 1+q 1*r 0+q 2*r 3-q 3*r 2,
    q 0*r 2-q 1*r 3+q 2*r 0+q 3*r 1,
    q 0*r 3+q 1*r 2-q 2*r 1+q 3*r 0]

theorem qProduct_norm (q r : Fin 4 → ℝ) :
    qProduct q r⬝ᵥqProduct q r=(q⬝ᵥq)*(r⬝ᵥr) := by
  simp [qProduct,dotProduct,Fin.sum_univ_succ]
  ring

theorem qRotation_mul (q r : Fin 4 → ℝ) :
    qRotation (qProduct q r)=qRotation q*qRotation r := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [qRotation,qProduct,Matrix.mul_apply,Fin.sum_univ_succ] <;> ring

theorem qRotation_scale (x : ℝ) (q : Fin 4 → ℝ) :
    qRotation (x • q)=x^2 • qRotation q := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [qRotation] <;> ring

theorem qRotation_right_orthogonal (q : Fin 4 → ℝ) (hq : q⬝ᵥq=1) :
    qRotation q*(qRotation q)ᵀ=1 := by
  have hh : q 0^2+q 1^2+q 2^2+q 3^2=1 := by
    simp [dotProduct,Fin.sum_univ_succ,pow_two] at hq ⊢
    linarith
  ext i j
  fin_cases i <;> fin_cases j <;> simp [qRotation,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_succ]
  all_goals try (solve | ring)
  all_goals linear_combination (q 0^2+q 1^2+q 2^2+q 3^2+1)*hh

theorem qRotation_det_one (q : Fin 4 → ℝ) (hq : q⬝ᵥq=1) :
    (qRotation q).det=1 := by
  have hh : q 0^2+q 1^2+q 2^2+q 3^2=1 := by
    simp [dotProduct,Fin.sum_univ_succ,pow_two] at hq ⊢
    linarith
  simp [qRotation,Matrix.det_fin_three]
  linear_combination ((q 0^2+q 1^2+q 2^2+q 3^2)^2+(q 0^2+q 1^2+q 2^2+q 3^2)+1)*hh

theorem positive_plane_test (d B : ℝ) (hd : d≠0) :
    ∃ t : ℝ, 0<2*t*d-2*t^2*B := by
  let D := 1+d^2+B^2
  have hD : 0<D := by dsimp [D]; positivity
  refine ⟨d/D, ?_⟩
  have hp : 0<D-B := by
    dsimp [D]
    nlinarith [sq_nonneg (B-1/2),sq_nonneg d]
  have h : 0<2*d^2*(D-B)/D^2 := by positivity
  convert h using 1
  field_simp [ne_of_gt hD]

/-- A proper-rotation trace maximum has symmetric rotated matrix; proven by finite quaternion plane perturbations. -/
theorem trace_max_symmetric (M : Matrix (Fin 3) (Fin 3) ℝ)
    (q : Fin 4 → ℝ) (hq : q⬝ᵥq=1)
    (hmax : ∀ r : Fin 4 → ℝ, r⬝ᵥr=1 →
      Matrix.trace (M*qRotation r)≤Matrix.trace (M*qRotation q)) :
    (M*qRotation q)ᵀ=M*qRotation q := by
  let N := M*qRotation q
  have hp (r : Fin 4 → ℝ) (hr : 0<r⬝ᵥr) :
      Matrix.trace (N*qRotation r)≤(r⬝ᵥr)*Matrix.trace N := by
    let t := Real.sqrt (r⬝ᵥr)
    have ht : 0<t := Real.sqrt_pos.2 hr
    have ht2 : t^2=r⬝ᵥr := Real.sq_sqrt hr.le
    let r0 := (1/t) • qProduct q r
    have he : r0⬝ᵥr0=1 := by
      dsimp [r0]
      rw [smul_dotProduct,dotProduct_smul,qProduct_norm,hq,one_mul,←ht2]
      simp only [smul_eq_mul]
      field_simp [ht.ne']
    have hm := hmax r0 he
    dsimp [r0] at hm
    rw [qRotation_scale,qRotation_mul] at hm
    have htrace : Matrix.trace (M*((1/t)^2 • (qRotation q*qRotation r))) =
        (1/t)^2 * Matrix.trace (N*qRotation r) := by
      rw [Matrix.mul_smul,←mul_assoc,Matrix.trace_smul]
      rfl
    rw [htrace] at hm
    have hh := mul_le_mul_of_nonneg_left hm (sq_nonneg t)
    have hs : t^2*(1/t)^2=1 := by field_simp [ht.ne']
    rw [←mul_assoc,hs,one_mul,ht2] at hh
    exact hh
  have h01 : N 0 1=N 1 0 := by
    by_contra h
    obtain ⟨t,ht⟩ := positive_plane_test (N 0 1-N 1 0) (N 0 0+N 1 1) (sub_ne_zero.mpr h)
    let r : Fin 4 → ℝ := ![1,0,0,t]
    have hr : 0<r⬝ᵥr := by
      simp [r,dotProduct,Fin.sum_univ_succ]
      nlinarith [sq_nonneg t]
    have hh := hp r hr
    simp [r,qRotation,Matrix.trace,Matrix.diag,Matrix.mul_apply,dotProduct,Fin.sum_univ_succ] at hh
    nlinarith only [hh,ht]
  have h12 : N 1 2=N 2 1 := by
    by_contra h
    obtain ⟨t,ht⟩ := positive_plane_test (N 1 2-N 2 1) (N 1 1+N 2 2) (sub_ne_zero.mpr h)
    let r : Fin 4 → ℝ := ![1,t,0,0]
    have hr : 0<r⬝ᵥr := by
      simp [r,dotProduct,Fin.sum_univ_succ]
      nlinarith [sq_nonneg t]
    have hh := hp r hr
    simp [r,qRotation,Matrix.trace,Matrix.diag,Matrix.mul_apply,dotProduct,Fin.sum_univ_succ] at hh
    nlinarith only [hh,ht]
  have h20 : N 2 0=N 0 2 := by
    by_contra h
    obtain ⟨t,ht⟩ := positive_plane_test (N 2 0-N 0 2) (N 2 2+N 0 0) (sub_ne_zero.mpr h)
    let r : Fin 4 → ℝ := ![1,0,t,0]
    have hr : 0<r⬝ᵥr := by
      simp [r,dotProduct,Fin.sum_univ_succ]
      nlinarith [sq_nonneg t]
    have hh := hp r hr
    simp [r,qRotation,Matrix.trace,Matrix.diag,Matrix.mul_apply,dotProduct,Fin.sum_univ_succ] at hh
    nlinarith only [hh,ht]
  change Nᵀ=N
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.transpose_apply,h01,h12,h20]

end D5.S3.Quantum.Measurement.HigherUnbiased.QuaternionTraceMaximum
